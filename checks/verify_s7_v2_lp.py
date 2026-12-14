"""Full Salek--Winter linear programs for single and paired input factors.
All quantum probabilities and entropies are computed from unrounded vectors.
Recover the potential from subsystem purities, independently of any QR scheme.
"""
from itertools import product, combinations
from math import log, sqrt
import numpy as np
from scipy.integrate import quad
from scipy.optimize import linprog
from scipy.special import entr


def ket(a):
    v = np.zeros((2,)*len(a), complex)
    v.flat[0] = sqrt(max(0, 1-sum(a)))
    for i, x in enumerate(a):
        v.flat[2**(len(a)-i-1)] = sqrt(x)
    return v


def act(v, k, i):
    return np.moveaxis(np.tensordot(k, v, axes=(1, i)), 0, i)


def marginal(v, *positions):
    dim = int(np.prod([v.shape[i] for i in positions]))
    m = np.moveaxis(v, positions, range(len(positions))).reshape(dim, -1)
    return m @ m.conj().T


def entropy(x):
    return np.sum(entr(np.maximum(np.linalg.eigvalsh(x), 0)))/log(2)


def shannon(probs):
    return np.sum(entr(probs))/log(2)


def f(D):
    if D <= 0:
        return 0.
    p = 2*D/(1+sqrt(max(0., 1-4*D)))
    return shannon([p, 1-p])


def J(a):
    # On an interval with m active weights and inactive sum h, integrate
    # half of m*f'((m-1)t^2+h*t)*(2(m-1)t+h) by its endpoints.
    nodes = sorted(set([0., *a]))
    ans = 0.
    for lo, hi in zip(nodes, nodes[1:]):
        m = sum(x >= hi for x in a)
        h = sum(x for x in a if x < hi)
        def det(t):
            return t*((m-1)*t+h)
        def fp(t):
            D = det(t)
            v = sqrt(max(0., 1-4*D))
            return (log((1+v)**2/(4*D))/v if v > 1e-7 else 2*(1+v*v/3))/log(2)
        df = f(det(hi))-f(det(lo))
        if m == 1:
            ans += df
        else:
            ans += m/2*(df + (h*quad(fp, lo, hi, epsabs=1e-12)[0] if h else 0))
    return ans


def potential(v):
    r = v.ndim
    def purity(*T):
        p = marginal(v, *T)
        return (1 - np.vdot(p, p).real)/2
    D = np.array([purity(i) for i in range(r)])
    nonzero = [i for i in range(r) if D[i] > 2e-12]
    if len(nonzero) < 2:
        return 0.
    if len(nonzero) == 2:
        assert abs(D[nonzero[0]]-D[nonzero[1]]) < 1e-10
        return f(D[nonzero[0]])/(r-1)
    products = np.zeros((r,r))
    for i, j in combinations(nonzero, 2):
        products[i,j] = products[j,i] = (D[i]+D[j]-purity(i,j))/2
    a = np.zeros(r)
    for i in nonzero:
        j, k = sorted((q for q in nonzero if q != i), key=lambda j:-D[j])[:2]
        a[i] = sqrt(max(0., products[i,j]*products[i,k]/products[j,k]))
    assert abs(a*(sum(a)-a)-D).max() < 1e-8 and sum(a) < 1+2e-7
    return (sum(f(x) for x in D)-J(a))/(r-1)


def random_inst(rng, count=2, dim=2):
    k = rng.normal(size=(count*dim, 2)) + 1j*rng.normal(size=(count*dim, 2))
    mats = np.linalg.qr(k)[0].reshape(count, dim, 2)
    assert np.linalg.norm(sum(t.conj().T @ t for t in mats)-np.eye(2)) < 1e-12
    return mats


def cq(outcomes, coords, party):
    """Entropy of the classical sublist at coords together with B_party."""
    groups = {}
    for label, (p, states) in outcomes.items():
        key = tuple(label[i] for i in coords)
        block = np.ones((1,1)) if party is None else states[party]
        groups[key] = groups.get(key, 0)+p*block
    return sum(entropy(block) for block in groups.values())


def constraints(outs, r):
    def C(mask, j=None):
        return cq(outs, [i for i in range(r) if (mask>>i)&1], j)
    full = (1<<r)-1
    rhs = {}
    contribution = -C(full)
    for j in range(r):
        contribution += C(1<<j, j) - (C(full, j)-C(full))
        for L in range(1, full):
            if L & (1<<j) == 0:
                rhs[j, L] = C(full, j)-C(full^L, j)
    return C(full), rhs, contribution


def solve(outs, r):
    H, rhs, contribution = constraints(outs, r)
    A = [[(L>>i)&1 for i in range(r)] for _, L in rhs]
    res = linprog(np.ones(r), -np.array(A), -np.array(list(rhs.values())),
                  bounds=(0,None), method="highs")
    assert res.success
    assert max(np.array(list(rhs.values()))-np.dot(A, res.x)) < 3e-7
    g = H - res.fun
    assert (r-1)*g <= contribution + 1e-6
    return g, contribution, rhs


def simulate(a, ops):
    r = len(a)
    start = ket(a)
    init = potential(start)
    level = {(): (1., start)}
    losses = 0.
    dpi = 0.
    for sender in range(r):
        new = {}
        before = [j for j in range(r) if j != sender]
        # I(Y:A) from earlier outcomes and full local input marginals.
        mix = sum(p*marginal(v, sender) for p, v in level.values())
        input_information = entropy(mix)-sum(p*entropy(marginal(v,sender)) for p,v in level.values())
        for y,(p,v) in level.items():
            losses += p*sum(entropy(marginal(v,j)) for j in before)
            for b, k in enumerate(ops[sender]):
                t = act(v,k,sender)
                q = np.vdot(t,t).real
                if q < 1e-17:
                    continue
                new[y+(b,)] = (p*q, t/sqrt(q))
        level = new
        assert abs(sum(p for p,_ in new.values())-1) < 1e-11
        losses -= sum(p*sum(entropy(marginal(v,j)) for j in before) for p,v in new.values())
        post = {x:(p, [marginal(v,sender)]) for x,(p,v) in new.items()}
        info = cq(post,range(sender),None) + cq(post,[sender],0) - cq(post,range(sender+1),0)
        assert input_information >= info-1e-9
        dpi += input_information-info
    outs = {x:(p, [marginal(v,j) for j in range(r)]) for x,(p,v) in level.items()}
    ev = sum(p*potential(v) for p,v in level.values())
    g, cap, rhs = solve(outs, r)
    assert abs(losses-cap-dpi) < 3e-9
    assert losses <= (r-1)*(init-ev)+3e-7
    assert g+ev <= init+3e-7
    return outs, (g, cap, rhs), init-ev


def paired(one, two):
    # Compute all cq constraints anew in dimension 4 or larger rather than
    # feeding the LP a sum of constraints obtained from separate runs.
    X,(g1,c1,b1),cost1 = one
    Y,(g2,c2,b2),cost2 = two
    Z = {tuple(zip(x,y)):(p*q, [np.kron(a,b) for a,b in zip(v,w)])
         for x,(p,v) in X.items() for y,(q,w) in Y.items()}
    r = len(next(iter(X)))
    g, cap, rhs = solve(Z,r)
    assert max(abs(rhs[key]-b1[key]-b2[key]) for key in rhs) < 1e-9
    assert abs(cap-c1-c2) < 1e-9
    assert g+5e-7 >= g1+g2 and g <= cost1+cost2+5e-7
    return g-g1-g2


def run():
    rng = np.random.default_rng(937104)
    identity = [np.eye(2)]
    obs = [np.diag([1.,0.]), np.diag([0.,1.])]
    p = simulate([.5,.5,0], [obs,identity,identity])
    q = simulate([.5,0,.5], [obs,identity,identity])
    improvement = paired(p,q)
    assert abs(p[1][0])+abs(q[1][0]) < 1e-12 and abs(improvement-1) < 1e-12
    print("Complementary Bell factors: separate 0 + 0, joint 1")
    z = np.array([[[1, 1j/sqrt(2)],[0, 1/sqrt(2)]],
                  [[1,-1j/sqrt(2)],[0, 1/sqrt(2)]]])/sqrt(2)
    x,_,_ = simulate([.25,.25,.25], [z,z,identity])
    assert np.allclose([p for p,_ in x.values()], np.array([5,3,3,5])/16, atol=1e-13, rtol=0)
    print("Complex-branch regression checked against all four physical outcomes")
    a1 = simulate([.5,.4,.1],[z,identity,identity])
    a2 = simulate([.5,.1,.4],[z,identity,identity])
    gain = paired(a1,a2)
    assert gain > 0.1
    print("Nondegenerate complementary factors: joint gain %.9f" % gain)
    for r, trials in [(3,36),(4,6)]:
        records = []
        for j in range(trials):
            a = rng.dirichlet(np.full(r+1,2))[:-1]
            inst = [random_inst(rng, 2, 2+(j%8 == 0 and i==1)) for i in range(r)]
            if j%4 == 0:
                inst[1:] = [identity]*(r-1)
            records.append(simulate(a, inst))
        n = 0
        improvements = []
        for j in range(0, trials, 2):
            improvements.append(paired(records[j],records[j+1]))
            n += 1
        print("r=%d individual LPs %d, product LPs %d, max random pooling gain %.8f" %
              (r,trials,n,max(improvements)))
    print("LP, data-processing identity and residual potential checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("tests require assertions")
    run()
