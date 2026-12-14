"""Independent tests of balanced sweeps and the permutation corollary.
Requires NumPy, SciPy, mpmath. The order design is checked over the rationals.
"""
from fractions import Fraction as Q
from itertools import permutations
from math import log, sqrt
import numpy as np
import mpmath as mp
from scipy.optimize import linprog
from scipy.integrate import quad
from scipy.special import entr

mp.mp.dps = 55


def f(d):
    if not d:
        return mp.mpf(0)
    p = 2*d/(1+mp.sqrt(1-4*d))
    return -(p*mp.log(p)+(1-p)*mp.log1p(-p))/mp.log(2)


def sweep(r, x, y):
    b = r-1
    def phi(z):
        return f(x*z)-f(y*z)
    hi, lo = phi(b*x), phi(b*y)
    z = [(b-k)*x+k*y for k in range(r)]
    own = [phi(t) for t in z]
    G = (r*(f(b*x*x)-f(b*y*y))-sum(own))/b
    loss = mp.mpf(r)/(2*b)*(f(b*x*x)-f(b*y*y))-G
    chord = sum(own[k]-((b-k)*hi+k*lo)/b for k in range(r))/b
    assert abs(loss-chord) < mp.mpf('1e-48')
    ratio = loss*x/(r*(x-y)**3)
    assert mp.mpf("0.01") < ratio < 3
    return float(ratio)


def curvature():
    out = []
    for r in [3,4,5,8,29,103]:
        for k in [1,7,10**5]:
            x = 1/mp.mpf(r*k)
            for c in [0,mp.mpf("0.01"),mp.mpf("0.5"),mp.mpf("0.999999"),1-mp.mpf("1e-10")]:
                out.append(sweep(r,x,x*c))
    print("Chord and cubic sweep-loss ratios on",len(out),"samples: %.8f .. %.8f" %
          (min(out), max(out)))


def design(r):
    """Find a basic solution, rationalize, and recheck without LP tolerances."""
    perms = list(permutations(range(r)))
    rows, rhs = [], []
    for k in range(r):
        for i in range(r):
            rows.append([int(p[k] == i) for p in perms])
            rhs.append(Q(1,r))
            for j in range(r):
                if i != j:
                    rows.append([int(p[k] == i and j in p[:k]) for p in perms])
                    rhs.append(Q(k,r*(r-1)))
    assert len(rows) == r**3
    # For r=6 use a symmetric objective to favour a low-denominator design.
    res = linprog(np.zeros(len(perms)), A_eq=np.asarray(rows,dtype=float),
                  b_eq=np.array(list(map(float, rhs))), method="highs-ds")
    assert res.success
    kept = [t for t in range(len(perms)) if res.x[t] > 1e-9]
    assert len(kept) <= r**3+1
    # Rational Gaussian elimination on the selected columns. Numerical
    # weights, and hence all LP feasibility tolerances, are discarded.
    pivots = {}
    for row, y in zip(rows, rhs):
        v = [Q(row[t]) for t in kept]+[y]
        for i in sorted(pivots):
            if v[i]:
                d = v[i]
                v = [a-d*b for a,b in zip(v,pivots[i])]
        i = next((i for i in range(len(kept)) if v[i]),None)
        if i is None:
            assert not v[-1]
            continue
        pivots[i] = [a/v[i] for a in v]
        if len(pivots) == len(kept):
            break
    assert len(pivots) == len(kept)
    q = [Q(0)]*len(kept)
    for i in reversed(range(len(kept))):
        v = pivots[i]
        q[i] = v[-1] - sum(a*b for a,b in zip(v,q))
    assert min(q) > 0 and sum(q) == 1
    for row,y in zip(rows,rhs):
        assert sum(q[j] for j,t in enumerate(kept) if row[t]) == y
    print("r=%d order support=%d of %d, exact indicator constraints=%d" %
          (r,len(q),len(perms),len(rows)))
    return [(perms[t],q[i]) for i,t in enumerate(kept)]


def fd(D):
    p = 2*D/(1+sqrt(max(0,1-4*D)))
    return (entr(p)+entr(1-p))/log(2)


def S(a):
    return np.array([fd(x*(sum(a)-x)) for x in a])


def integer_test(r, weights, T=9):
    for n in [3, 2*r+1, 11003, 10**10+19]:
        net_gap, budget = 0., 0.
        for l in range(1,T+1):
            x,y = (l/T)**2/r, ((l-1)/T)**2/r
            for k in range(r):
                exact, rounded = np.zeros((r,r)), np.zeros((r,r))
                for pi,w in weights:
                    old = np.full(r,x)
                    old[list(pi[:k])] = y
                    new = old.copy()
                    i = pi[k]
                    new[i] = y
                    gain = S(old)-S(new)
                    gain[i] = 0
                    exact[i] += float(n*w)*gain
                    rounded[i] += int(n*w)*gain
                    budget += float(n*w-int(n*w))*max(gain)
                for i in range(r):
                    assert np.ptp(np.delete(exact[i],i)) < 1e-13*n
                    diff = np.min(np.delete(exact[i],i))-np.min(np.delete(rounded[i],i))
                    assert diff >= -1e-15*n
                    net_gap += diff
        assert net_gap <= budget + n*1e-14
    print("  verified rounded counts and total rate-loss bound at four block lengths")


def last_sweep():
    # Only positive eigenvalues enter the distribution. The final
    # conditional determinant may vanish although the initial one did not.
    n, singular = 0,0
    for r in [3,4,7,11,25,65]:
        for T in [2,4,17,91]:
            x = 1/(r*T*T)
            L = 1+log(1/x)
            for k in range(r):
                for y in ([0.] if k else [])+([x] if k+1<r else []):
                    v = 1-(r-k)*x
                    sig = np.array([[1-y,sqrt(y*v)],[sqrt(y*v),y]],complex)
                    D = y*((r-k)*x-y)
                    Dp = max(0,y*((r-k-1)*x-y))
                    cond = sig.copy()
                    cond[0,1] += 1j*sqrt(y*x)
                    cond[1,0] = cond[0,1].conj()
                    P,U = np.linalg.eigh(cond)
                    Qv,V = np.linalg.eigh(sig)
                    if y == 0 or k == r-2:
                        assert abs(P[0]) < 1e-13
                        P[0] = 0
                        singular += 1
                    if y == 0:
                        Qv[0] = 0.
                    norm=mu=sq=em=0.
                    for i,j in [(i,j) for i in range(2) for j in range(2) if P[i]>0 and Qv[j]>0]:
                        prob = P[i]*abs(np.vdot(U[:,i],V[:,j]))**2
                        z = np.log(P[i]/Qv[j])
                        assert abs(z) <= 4*L
                        norm+=prob
                        mu+=prob*z
                        sq+=prob*z*z
                        em+=prob*np.exp(-z)
                    assert abs(norm-1)<1e-10 and em<=1+2e-9
                    assert abs(mu-log(2)*(fd(D)-fd(Dp))) < 2e-13
                    assert sq <= 12*x*x*L*L+2e-15
                    n+=1
    print("Final sweep spectral tests:",n,"including",singular,"singular conditional states")


def orbit(a):
    """Integrate along the truncated path, compare to explicit role pooling."""
    a = np.array(a,dtype=float)
    r = len(a)
    intervals = sorted(set([0,*a]))
    J = 0.
    for lo,hi in zip(intervals,intervals[1:]):
        n = sum(a>=hi)
        h = sum(a[a<hi])
        if n == 1 and h == 0:
            continue
        def fun(t):
            b = h+(n-1)*t
            D = t*b
            w = sqrt(max(0,1-4*D))
            fp = (log((1+w)**2/(4*D))/w if w>1e-7 else 2.)
            return n*b*fp/log(2)
        J+=quad(fun,lo,hi,epsabs=1e-12)[0]
    V = (sum(S(a))-J)/(r-1)
    perms = list(permutations(range(r)))
    errors=[]
    for T in [1,4,16,128]:
        current = a.copy()
        total = 0.
        for lo,hi in reversed(list(zip(intervals,intervals[1:]))):
            for x in np.linspace(hi,lo,T+1)[1:]:
                for role in np.where(a>=hi)[0]:
                    old = S(current)
                    current[role] = x
                    delta = old-S(current)
                    pool = np.zeros((r,r))
                    for pi in perms:
                        pool[pi[role],list(pi)] += delta
                    for i in range(r):
                        row = np.delete(pool[i],i)
                        assert np.ptp(row)<1e-11
                        total += row.min()/len(perms)
        errors.append(V-total)
        assert total <= V+1e-10
    assert abs(errors[-1]) < 3e-5
    print("All permutations",list(map(float,a)),"V=%.10f final credit=%.10f"%(V,total))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("tests require assertions")
    curvature()
    for r in [3,4,5,6]:
        integer_test(r,design(r))
    last_sweep()
    for a in [[.4,.2,.15],[.5,.5,0],[.34,.24,.11,.05],[.3,.18,.16,0]]:
        orbit(a)
    print("Sweep, order design, and permutation tests passed.")
