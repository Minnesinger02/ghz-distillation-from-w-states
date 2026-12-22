"""Fifth manuscript. Direct qubit checks and a stress test of strict refinement.

The simulation constructs conditional pure vectors in the full 2**r basis,
traces out all but one site, and pools by public position and sender.
It does not assume the determinant formula or the chord identity.
The large-r test uses a separate high-precision evaluation of averaged
receiver losses. Neither test is a proof of a universal inequality.
"""
from itertools import permutations
from math import factorial, sqrt
import random
import mpmath as mp
import numpy as np


def state(a):
    r = len(a)
    u = np.zeros((2,)*r, complex)
    u[(0,)*r] = sqrt(max(0., 1-sum(a)))
    for i, val in enumerate(a):
        u[tuple(int(j == i) for j in range(r))] = sqrt(val)
    return u


def marginal(v, i):
    u = np.moveaxis(v, i, 0).reshape(2, -1)
    return u @ u.conj().T


def entropy(rho):
    z = np.linalg.eigvalsh(rho)
    assert min(z) > -1.e-12 and abs(sum(z)-1) < 1.e-12
    z = z[z > 1.e-14]
    return -float(z @ np.log2(z))


def instrument(a, i, y):
    x = a[i]
    v = state(a)
    u = (x-y)/x
    out = []
    for sign in [-1, 1]:
        K = np.array([[1., sign*1j*sqrt(u)], [0., sqrt(1-u)]])/sqrt(2)
        z = np.moveaxis(np.tensordot(K, v, axes=([1], [i])), 0, i)
        assert abs(np.vdot(z, z)-.5) < 1.e-13
        z *= sqrt(2)
        out.append(z.copy())
        phase = np.exp(1j*np.angle(z[(0,)*len(a)]))
        vphase = np.array([1+0j, phase])
        z /= phase
        for j in range(len(a)):
            z *= vphase.reshape(tuple(2 if k == j else 1 for k in range(len(a))))
        new = list(a)
        new[i] = y
        assert np.linalg.norm(z-state(new)) < 2.e-12
    loss = np.zeros(len(a))
    for j in range(len(a)):
        if j != i:
            q, t = [marginal(z, j) for z in out]
            mean = (q+t)/2
            assert np.linalg.norm(mean-marginal(v, j)) < 1.e-12
            loss[j] = entropy(mean)-(entropy(q)+entropy(t))/2
    return loss


def direct(r, x, y):
    totals = np.zeros((r, r, r))
    separate = 0.
    for order in permutations(range(r)):
        a = [x]*r
        for k, i in enumerate(order):
            v = instrument(a, i, y)
            if r == 3 and order == (0, 1, 2) and k == 1 and x == 1/3 and y == 1/6:
                print("ABC, B sends. A and C", *(f"{w:.12f}" for w in v[[0, 2]]))
            totals[k, i] += v
            separate += min(np.delete(v, i))
            a[i] = y
    rates = []
    for k in range(r):
        step = 0.
        for i in range(r):
            receiver = np.delete(totals[k, i], i)
            assert np.ptp(receiver) < 1.e-11
            step += min(receiver)
        rates.append(step/factorial(r))
    return np.array(rates), separate/factorial(r)


def ent(d):
    if d == 0:
        return mp.mpf(0)
    p = 2*d/(1+mp.sqrt(max(0, 1-4*d)))
    return -(p*mp.log(p)+(1-p)*mp.log1p(-p))/mp.log(2)


def credit(r, x, y):
    """Add changes of receiver entropies. Ignore an absent role entirely."""
    b = r-1
    def earlier(k):
        return (r-k)*x + k*y
    def diff(k, w):
        return ent(w*(earlier(k)-w))-ent(w*(earlier(k+1)-w))
    return mp.fsum((k*diff(k, y) if k else 0) +
                   ((b-k)*diff(k, x) if b-k else 0) for k in range(r))/b


def main():
    mp.mp.dps = 100
    for r in (3, 4, 5):
        x = 1/mp.mpf(r)
        y = x/2
        a, sa = direct(r, float(x), float(y))
        b, sb = direct(r, float(y), 0.)
        if r == 3:
            print("Two sweeps, by position", *(f"{v:.12f}" for v in np.r_[a, b]))
        rate = credit(r, x, y)+credit(r, y, 0)
        assert abs(sum(a)+sum(b)-rate) < 1.e-12
        assert sa+sb < rate and rate > credit(r, x, 0)
        print(f"r={r}  two sweeps {float(rate):.12f}  separate {sa+sb:.12f}")
    old = ent(mp.mpf(2)/9)-ent(mp.mpf(1)/9)/2
    lim = mp.mpf(3)/4*ent(mp.mpf(2)/9)
    assert abs(credit(3, mp.mpf(1)/3, 0)-old) < mp.mpf("1.e-85")
    for T in [1, 2, 4, 8, 16, 32, 64, 128, 256]:
        d = 1/mp.mpf(3*T)
        rate = mp.fsum(credit(3, t*d, (t-1)*d) for t in range(1, T+1))
        if T > 1:
            assert prev < rate
        if T == 2:
            assert mp.mpf("0.67378772185234") < rate < mp.mpf("0.67378772185235")
        assert rate < lim
        print(f"T={T:3}  {mp.nstr(rate, 17)}")
        prev = rate
    print("Limit", mp.nstr(lim, 20))
    rng = random.Random(73701)
    gains = []
    for r in (2, 3, 5, 17, 41):
        for k in range(24):
            x = mp.mpf(rng.randint(1, 1000))/(r*1000)
            y = (0, x/2, x*(1-mp.mpf("1e-12")))[k % 3]
            f = (mp.mpf("1e-12"), mp.mpf(1)/3, 1-mp.mpf("1e-12"),
                 mp.mpf(rng.randint(1, 9999))/10000)[k % 4]
            c = y+f*(x-y)
            delta = credit(r, x, c)+credit(r, c, y)-credit(r, x, y)
            if r == 2:
                assert abs(delta) < mp.mpf("1e-85")
            else:
                assert delta > 0
                gains.append(delta)
    print("Strict improvements", len(gains), "smallest", mp.nstr(min(gains), 7))
    print("For r=2 the 24 controls have zero gain within 1e-85.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    main()
