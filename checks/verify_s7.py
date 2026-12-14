"""Numerical and integer checks for the W-state distillation protocol.

No project imports. The rate certification part uses Fractions and integer
square roots. Other tests use floating point and do not establish a coding
theorem. Run with python3 -B verify_s7.py (NumPy required).
"""
from fractions import Fraction as Q
from math import isqrt, log2, sqrt
from itertools import permutations, product
from functools import lru_cache
import numpy as np

def ln_bounds(x,N=20):
    """Range reduction followed by atanh expansion with a geometric tail."""
    x=Q(x)
    assert x>0
    def box(y):
        assert 1<=y<=2
        t=(y-1)/(1+y)
        s=2*sum(t**(2*k+1)/(2*k+1) for k in range(N))
        return s,s+2*t**(2*N+1)/((2*N+1)*(1-t*t))
    k=0
    while x>2:
        k+=1
        x/=2
    while x<1:
        k-=1
        x*=2
    a,b=box(x)
    c,d=box(Q(2))
    return a+min(k*c,k*d), b+max(k*c,k*d)

@lru_cache(None)
def ent_box(det):
    if not det:return Q(0),Q(0)
    assert 0<det<=Q(1,4)
    r=1-4*det
    C=10**22
    b=isqrt((r.numerator*C*C)//r.denominator)
    assert b*b<=r*C*C<(b+1)**2
    p=(1-Q(b+1,C))/2
    t=(1-Q(b,C))/2
    assert 0<p<t<=Q(1,2)
    def nat(z):
        l,h=ln_bounds(z)
        u,v=ln_bounds(1-z)
        return -z*h-(1-z)*v,-z*l-(1-z)*u
    x,y=ln_bounds(2)
    return nat(p)[0]/y,nat(t)[1]/x

def cert():
    def pooled3(xs):
        lo,hi=Q(0),Q(0)
        for x,y in zip(xs,xs[1:]):
            # per round f(2x^2)-f(2y^2)+(f(y(x+y))-f(x(x+y)))/2
            for arg,w in [(2*x*x,1),(2*y*y,-1),(y*(x+y),Q(1,2)),(x*(x+y),-Q(1,2))]:
                a,b=ent_box(arg)
                lo+=min(w*a,w*b)
                hi+=max(w*a,w*b)
        return lo,hi
    prob3=Q(1,3)
    val=[]
    for steps in [1,2,4]:
        lo,hi=pooled3([prob3*j/steps for j in reversed(range(steps+1))])
        val.append((lo,hi))
        assert hi-lo<Q(1,10**15)
        print("Certified pooled lower/upper (outward decimals), m =",steps,
              (lo*10**14)//1,"to",-((-hi*10**14)//1),"times 10^-14")
    lo,hi=ent_box(Q(2,9))
    val.append((3*lo/4,3*hi/4))
    for x,y in zip(val,val[1:]):assert x[1]<y[0]
    assert val[0][1]<Q(644,1000)<Q(673,1000)<val[1][0]
    assert Q(6887218755,10**10)<val[3][0]<val[3][1]<Q(6887218756,10**10)
    print("Certified W3 supremum of sequential credits between .6887218755 and .6887218756")

def entropy(D):
    assert -1e-13<=D<=.25+1e-12
    p=2*D/(1+sqrt(max(0,1-4*D)))
    return -p*log2(p)-(1-p)*log2(1-p) if p>0 else 0.

def S(a):
    t=sum(a)
    return np.array([entropy(x*(t-x)) for x in a])

def state(a):
    vec=np.zeros((2,)*len(a),complex)
    vec.flat[0]=sqrt(max(0.,1-sum(a)))
    for j,w in enumerate(a):
        vec.flat[1<<(len(a)-j-1)]=sqrt(w)
    return vec

def apply(v,M,i):
    return np.moveaxis(np.tensordot(M,v,axes=(1,i)),0,i)

def red(v,j):
    A=np.moveaxis(v,j,0).reshape(v.shape[j],-1)
    return A@A.conj().T

def kernel(u,sigma):
    return np.array([[1,sigma*1j*sqrt(u)],[0,sqrt(max(0.,1-u))]])/sqrt(2)

def filt(a,i,delta):
    u=delta/a[i]
    new=list(a)
    new[i]-=delta
    v=state(a)
    ops=[kernel(u,1),kernel(u,-1)]
    assert np.linalg.norm(sum(K.conj().T@K for K in ops)-np.eye(2))<1e-12
    states=[]
    for K in ops:
        out=sqrt(2)*apply(v,K,i)
        assert abs(np.vdot(out,out)-1)<1e-12
        phase=np.exp(1j*np.angle(out.flat[0]))
        corrected=out/phase
        for j in range(len(a)):
            corrected=apply(corrected,np.diag([1,phase]),j)
        assert np.linalg.norm(corrected-state(new))<2e-12
        states.append(out)
    for j in range(len(a)):
        if i==j:continue
        rho=sum(red(vv,j) for vv in states)/2
        assert np.linalg.norm(rho-red(v,j))<1e-12
        l=np.linalg.eigvalsh(red(states[0],j))
        assert abs(entropy(l.prod())-S(new)[j])<1e-12
    return states

def instruments():
    rng=np.random.default_rng(864220)
    count=0
    for r in [3,4,5,6,8]:
        for _ in range(80):
            a=rng.dirichlet(np.ones(r+1))[:-1].tolist()
            i=rng.integers(r)
            filt(a,i,rng.uniform(.0001,.9999)*a[i])
            count+=1
        a=[1/r]*r
        for j in range(r):filt(a,j,a[j])
    print("Kraus completeness, probabilities, phases and average receivers:",count,"random + boundary cases")

def kronall(items):
    result=np.array(1.+0j)
    for x in items:
        result=np.kron(result,x)
    return result

def root(A,inv=False):
    p,U=np.linalg.eigh((A+A.conj().T)/2)
    assert min(p)>-1e-8
    p=np.maximum(p,0)
    if inv:
        mask=p>1e-12
        p[mask]=1/np.sqrt(p[mask])
        p[~mask]=0.
    else:
        p=np.sqrt(p)
    return (U*p[None,:])@U.conj().T

def coherent_instrument():
    # Small untrimmed PGM. This is a physical coherence test, not the
    # asymptotic typical-projector PGM from the theorem.
    rng=np.random.default_rng(94618)
    n=4
    code_len=4
    a=[.33,.27,.25]
    sigma=filt(a,0,.235)
    rem=state([a[0]-.235,a[1],a[2]])
    strings=np.asarray(list(product([0,1],repeat=n)))
    blocks=strings[rng.permutation(2**n)].reshape(-1,code_len,n)
    overlaps=[]
    for block in blocks:
        raw=[kronall([sigma[c] for c in x]) for x in block]
        dec=[]
        err=0.
        for j in [1,2]:
            rho=[red(v,j) for v in raw]
            inv=root(sum(rho),True)
            effects=[inv@R@inv for R in rho]
            effects[0] += np.eye(2**n)-sum(effects)
            sq=[root(e) for e in effects]
            assert np.linalg.norm(sum(t.conj().T@t for t in sq)-np.eye(2**n))<1e-9
            err+=sum(1-np.trace(E@R).real for E,R in zip(effects,rho))/code_len
            dec.append(sq)
        # All outcomes are retained coherently. Only correct branches can
        # overlap the ideal GHZ. Apply their controlled phase corrections.
        amp=0j
        test=kronall([rem]*n)
        for k,x in enumerate(block):
            y=apply(apply(raw[k],dec[0][k],1),dec[1][k],2)
            phases=[np.exp(1j*np.angle(sigma[c].flat[0])) for c in x]
            corr=kronall([np.diag([1,p]) for p in phases])
            for j in range(3):
                y=apply(y,corr,j)
            y/=np.prod(phases)
            amp+=np.vdot(test,y)/code_len
        assert abs(amp.imag)<1e-12 and amp.real>=1-err-1e-12
        assert 0<=amp.real<=1+1e-12
        overlaps.append(abs(amp)**2)
    # Perfect classical distinguishability limit. Here erasing an entire
    # one-excitation amplitude in a Bell pair gives orthogonal signs.
    pair=filt([.5,.5],0,.5)
    assert abs(np.trace(red(pair[0],1)@red(pair[1],1)))<1e-12
    print("Small coherent 2-receiver decoder, joint squared overlaps",np.round(overlaps,6))

def credit(a):
    k=len(a)
    s=S(a)
    return s.min()-(k-2)/(2*(k-1))*entropy((k-1)*min(a)**2)

def schedule(r,m,power=1):
    val=avg=0.
    a=np.ones(r)/r
    for j in reversed(range(1,m+1)):
        for i in range(r):
            x=S(a)
            a[i]=((j-1)/m)**power/r
            gains=np.delete(x-S(a),i)
            val+=gains.min()
            avg+=gains.mean()
    return val,avg

def credits():
    rng=np.random.default_rng(5793)
    for _ in range(10000):
        r=rng.integers(3,12)
        a=rng.dirichlet(np.ones(r+1))[:-1]
        i=rng.integers(r)
        b=a.copy()
        b[i]*=rng.uniform()
        gains=np.delete(S(a)-S(b),i)
        assert credit(a)-credit(b)>=gains.min()-2e-13
    for r in [3,4,5,8,12]:
        upper=credit([1/r]*r)
        print("r =",r,"theorem %.10f"%upper)
        for m in ([1,2,4,7,16,64,128,512] if r==3 else [1,4,64]):
            g,p=schedule(r,m)
            h=schedule(r,m,1.5)[1]
            assert 0<=g<=p+1e-12 and max(h,p)<=upper+1e-12
            print("rounds %3d separate %.10f pooled %.10f graded %.10f" %(m,g,p,h))
    for r in [3,4,5]:
        # Pool every sender's steps over all permutations at fixed stage.
        all_steps=list(permutations(range(r)))
        a=np.full((len(all_steps),r),1/r)
        pool=0.
        for v in [.5/r,0]:
            for j in range(r):
                table=np.zeros((r,r))
                for t,p in enumerate(all_steps):
                    i=p[j]
                    old=S(a[t])
                    a[t,i]=v
                    table[i]+=old-S(a[t])
                for i in range(r):
                    rec=np.delete(table[i],i)
                    assert np.ptp(rec)<1e-12
                    pool+=rec.min()/len(all_steps)
        assert abs(pool-schedule(r,2)[1])<1e-12
    print("10000 unequal-weight potential checks plus sender-wise pooling passed")

def optimal_grid():
    for r,m in [(3,14),(4,7),(5,4),(6,3)]:
        @lru_cache(None)
        def dp(level):
            if not any(level):return 0.,0.
            a=np.array(level)/(m*r)
            s=S(a)
            values=[]
            for i,z in enumerate(level):
                if z==0:continue
                dest=list(level)
                dest[i]-=1
                gains=np.delete(s-S(np.array(dest)/(m*r)),i)
                full,sep=dp(tuple(dest))
                values.append((full+gains.mean(),sep+gains.min()))
            return tuple(map(max,zip(*values)))
        full,sep=dp((m,)*r)
        assert abs(full-schedule(r,m)[1])<4e-13
        assert sep<=full+1e-12
        print("exhaustive grid DP",r,m,dp.cache_info().currsize,"states, pooled optimum %.10f"%full)

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("tests require assertions")
    cert()
    instruments()
    coherent_instrument()
    credits()
    optimal_grid()
    print("All S7 checks passed.")
