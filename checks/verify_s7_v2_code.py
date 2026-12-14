"""Small exact-circuit simulations for Lemma 3. Requires NumPy only.
All local indices (including wrong answers) and the residual are kept.
No asymptotic conclusion is inferred from the small-block fidelity.
"""
from itertools import product, permutations
from math import sqrt, log
from functools import reduce
import numpy as np


def kron(*items):
    return reduce(np.kron, items)


def op(y, k, j):
    return np.moveaxis(np.tensordot(k, y, axes=(1, j)), 0, j)


def rho(y, j):
    z = np.moveaxis(y, j, 0).reshape(y.shape[j], -1)
    return z @ z.conj().T


def positive(h, inverse=False):
    w, u = np.linalg.eigh((h+h.conj().T)/2)
    assert w.min() >= -2e-9
    m = w > 2e-11
    return (u[:, m] * w[m] ** (-0.5 if inverse else 0.5)) @ u[:, m].conj().T


def li_test(a, b, theta):
    """Spectral test, computed by a single SVD of all truncated columns."""
    p, u = np.linalg.eigh(a)
    q, v = np.linalg.eigh(b)
    select = (p[None, :] > 1e-12) & (q[:, None] <= p[None, :]*np.exp(-theta))
    columns = v @ (select*(v.conj().T @ u))
    w, s, _ = np.linalg.svd(columns)
    span = w[:, s > 2e-10]
    Q = span @ span.conj().T
    tail = ((~select) * p[None, :] * abs(v.conj().T @ u)**2).sum()
    assert np.trace(Q @ b).real <= np.exp(-theta)+3e-10
    assert 1-np.trace(Q @ a).real <= tail+3e-10
    return Q, tail


def decoder(tests):
    h = sum(tests)
    inv = positive(h, inverse=True)
    effects = [inv @ q @ inv for q in tests]
    ker = np.eye(len(h)) - inv @ h @ inv
    assert np.linalg.norm(h @ ker) < 1e-8
    effects[0] += ker
    assert np.linalg.norm(sum(effects)-np.eye(len(h))) < 2e-9
    roots = [positive(e) for e in effects]
    assert np.linalg.norm(sum(w.conj().T @ w for w in roots)-np.eye(len(h))) < 2e-8
    return effects, roots, round(np.trace(ker).real)


def alphabet(q, u, a):
    # For zero initial vacuum the binary flag may also be replaced by q phases.
    # A local phase on the sender is crucial even when all marginals agree.
    psi = np.zeros((2, 2, 2), complex)
    psi[1, 0, 0], psi[0, 1, 0], psi[0, 0, 1] = np.sqrt(a)
    rem = psi.copy()
    rem[1, 0, 0] *= np.sqrt(1-u)
    rem[0, 0, 0] = np.sqrt(a[0]*u)
    labels = []
    effect = np.zeros((2, 2), complex)
    for t in range(q):
        phase = 1j*np.exp(2j*np.pi*t/q)
        k = np.array([[1, phase*sqrt(u)], [0, sqrt(1-u)]])/sqrt(q)
        effect += k.conj().T @ k
        y = sqrt(q)*op(psi, k, 0)
        v = np.diag([1, phase])
        U = [v/phase, v, v]
        z = y.copy()
        for i in range(3):
            z = op(z, U[i], i)
        assert np.linalg.norm(z-rem) < 1e-12
        labels.append((y, U))
    assert np.linalg.norm(effect-np.eye(2)) < 1e-13
    return labels, rem


def prepare(example, threshold):
    x = [alphabet(*t) for t in example]
    words = list(product(*(z[0] for z in x)))
    raw = [kron(*(v[0] for v in w)) for w in words]
    controls = [[kron(*(v[1][j] for v in w)) for j in range(3)] for w in words]
    target = kron(*(z[1] for z in x))
    marg = [[rho(y, j) for y in raw] for j in [1, 2]]
    tests = []
    misses = []
    for marginal in marg:
        avg = sum(marginal)/len(raw)
        q, p = zip(*(li_test(t, avg, threshold) for t in marginal))
        tests.append(q)
        misses.append(sum(p)/len(raw))
    return raw, controls, target, marg, tests, misses


def decode_bin(bin_words, data):
    raw, controls, rem, marg, tests, _ = data
    M = len(bin_words)
    err = 0.
    decoders = []
    kernel_rank = 0
    for i in [0, 1]:
        eff, roots, rank = decoder([tests[i][j] for j in bin_words])
        kernel_rank += rank
        err += sum(1-np.trace(E @ marg[i][j]).real for E, j in zip(eff, bin_words))/M
        decoders.append(roots)
    # Full output state after all outcomes have been corrected coherently.
    actual = np.zeros((M, M, M, *rem.shape), complex)
    goal = np.zeros_like(actual)
    for k, w in enumerate(bin_words):
        goal[k, k, k] = rem/sqrt(M)
        for b, c in product(range(M), repeat=2):
            post = op(op(raw[w], decoders[0][b], 1), decoders[1][c], 2)
            for j, index in enumerate([k, b, c]):
                post = op(post, controls[bin_words[index]][j], j)
            actual[k, b, c] = post/sqrt(M)
    assert abs(np.vdot(actual, actual)-1) < 1e-8
    A = np.vdot(goal, actual)
    assert abs(A.imag) < 3e-10 and A.real >= 1-err-3e-9 and A.real >= -3e-10
    assert 1-abs(A)**2 <= 2*err+1e-8
    return actual.ravel(), goal.ravel(), err, kernel_rank


def exact_distance(states, probs, goal):
    # For a mixture minus a pure projector, QR reduces the nonzero spectrum.
    R = np.linalg.qr(np.column_stack([*states, goal]), mode="r")
    diff = (R*np.array([*probs, -1.])) @ R.conj().T
    return abs(np.linalg.eigvalsh(diff)).sum()/2


def experiment(example, M, theta, rng):
    data = prepare(example, theta)
    L = len(data[0])
    nb = L//M
    rem = L % M
    # Select the best of a reproducible set of randomly drawn partitions.
    # The proof averages over all partitions, independently of this sample.
    cache = {}
    all_partitions = list(permutations(range(L))) if L <= 5 else [rng.permutation(L) for _ in range(20)]
    errs = []
    best = None
    for perm in all_partitions:
        bins = [tuple(perm[k*M:(k+1)*M]) for k in range(nb)]
        for w in bins:
            if w not in cache:
                cache[w] = decode_bin(w, data)
        e = sum(cache[w][2] for w in bins)/nb
        errs.append(e)
        if best is None or e < best[0]:
            best = e, bins
    e, bins = best
    states = [cache[w][0] for w in bins]
    goal = cache[bins[0]][1]
    probs = [M/L]*nb
    if rem:
        blank = np.zeros_like(goal)
        blank[0] = 1.
        states.append(blank)
        probs.append(rem/L)
    assert abs(sum(probs)-1) < 1e-12
    td = exact_distance(states, probs, goal)
    spec = sum(2*m+4*(M-1)*np.exp(-theta)/(1-1/L) for m in data[5])
    if L <= 5:
        assert sum(errs)/len(errs) <= spec+1e-8
    assert e <= spec + 1e-8 and td <= rem/L+sqrt(2*max(e, 0))+2e-7
    max_ker = max(z[3] for z in cache.values())
    print("L=%d M=%d tail=%d tested_bins=%d largest_sum_kernel_rank=%d TD=%.8f" %
          (L, M, rem, len(cache), max_ker, td))
    return len(cache), max_ker


def orthogonal_test():
    # A q-level GHZ flag has orthogonal receiver states. Arbitrary bin sizes
    # give perfect recovery on full bins, so the tail bound is nonvacuous.
    for q, M in [(3, 2), (5, 4), (9, 4), (16, 8), (257, 256)]:
        assert q//M >= 1
        # All full bins are relabelled by local permutations to the same GHZ.
        # The tail is the product |0,1,0>, orthogonal to the ideal label.
        delta = (q % M)/q
        eig = np.linalg.eigvalsh(np.diag([-delta, delta]))
        assert abs(abs(eig).sum()/2 - delta) < 1e-14
        if q <= 16:
            arr = np.eye(q)
            qs = [li_test(np.outer(row,row), arr/q, log(q)-0.01)[0] for row in arr]
            effects, roots, rank = decoder(qs[:M])
            assert rank == q-M
            for i in range(M):
                assert abs(effects[i][i,i]-1) < 1e-10
                assert np.linalg.norm(roots[i]@arr[i]-arr[i]) < 1e-10
    print("Orthogonal codes and nonzero remainders: 5 passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("tests require assertions")
    rng = np.random.default_rng(7103)
    X = (3, 0.78, [.38, .35, .27])
    Y = (2, 0.53, [.42, .21, .37])
    Z = (3, 1., [1/3]*3)
    rows = [([X], 2, .15), ([Y, Y], 2, .2), ([X,Y], 4, .54),
            ([Z,X], 2, .9), ([Y, Z], 2, 15.), ([X, Z], 3, .22)]
    numbers = [experiment(E, M, theta, rng) for E, M, theta in rows]
    assert max(r for _, r in numbers) > 0
    orthogonal_test()
    print("Fully controlled code checks passed. Bins:", sum(n for n, _ in numbers))
