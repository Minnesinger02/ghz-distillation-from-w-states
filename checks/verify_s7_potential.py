"""Potential checks for the W-state manuscript, independent of verify_s7.py. Requires NumPy + SciPy.
Both the continuous claims and the operational scope require the paper proof.
"""
from fractions import Fraction as Q
from itertools import product
from math import log, sqrt
import numpy as np
from scipy.special import entr
from scipy.integrate import quad
from numpy.polynomial.legendre import leggauss

def coefficient_test(N=60):
    # Compare the full convolutions of the two divided differences directly.
    c=[Q(4*(n+1),(2*n+1)*(2*n+3)) for n in range(N+3)]
    b=[Q(4*(n+1),(2*n+3)*(2*n+5)) for n in range(N+3)]
    for n in range(N+2):
        assert (2*n+1)*c[n]-2*(n+1)*c[n+1]==b[n]
        assert (n+1)*c[n+1]==(n+2)*b[n]
    pairs=0
    for total in range(N+1):
        for t in range(total//2+1):
            s=total-t
            lhs=sum(2*(total+1-2*j)*b[total+1-j]*b[j] for j in range(t+1))
            rhs=sum(c[m]*b[total+2-m]*min(m,total+2-m,t+1) for m in range(1,total+2))
            assert lhs>=rhs
            # Direct bivariate coefficient convolution for comparison.
            conv=sum(c[j+k+1]*b[s-j+t-k+1] for j in range(s+1) for k in range(t+1))
            assert conv==rhs
            assert (lhs==rhs)==(total==0)
            pairs+=1
    print(pairs,"nonnegative exact rational coefficients through total degree",N)

def ent(D):
    p=2*D/(1+sqrt(max(0,1-4*D)))
    return float((entr(p)+entr(1-p))/log(2))

def fp(D):
    k=sqrt(max(0,1-4*D))
    if k<1e-7:
        return 2*(1+k*k/3)/log(2)
    return log((1+k)**2/(4*D))/(k*log(2))

def w(D):
    return D*fp(D) if D else 0.

def S(a):
    return np.array([ent(x*(sum(a)-x)) for x in a])

def energy(a):
    # Independent adaptive quadrature for the original path integral.
    z=sorted(set(a)|{0.})
    tot=0.
    for l,u in zip(z,z[1:]):
        n=sum(x>=u for x in a)
        c=sum(x for x in a if x<u)
        if n==1 and c==0:continue
        def fun(t):
            r=(n-1)*t+c
            return n*r*fp(t*r)
        tot+=quad(fun,l,u,epsabs=3e-12)[0]
    return tot

def V(a):
    return (sum(S(a))-energy(a))/(len(a)-1)

def kernel(A,x,z):
    p=min(A,x)
    return w(x*(p+z*x))-w((1+z)*p*x)/(1+z)

def via_kernel(a,i):
    b=np.delete(a,i)
    z=sorted(set(b)|{0.,a[i]})
    val=0.
    for lo,hi in zip(z,z[1:]):
        m=sum(b>=hi)
        if not m: continue
        small=sum(b[b<hi])
        val+=quad(lambda x:m*kernel(a[i],x,m-1+small/x)/x,
                  lo,hi,epsabs=2e-12)[0]
    return val

def test_kernel():
    rng=np.random.default_rng(717)
    for r in range(2,9):
        for x in range(20):
            a=rng.dirichlet(np.ones(r+1))[:-1]
            J=energy(a)
            for i in range(r):
                assert abs(via_kernel(a,i)-(J-S(a)[i]))<2e-10
            if x==0:
                d=np.ones(r)/r
                assert abs(V(d)-r/(2*(r-1))*ent((r-1)/r**2))<1e-11
    for _ in range(50000):
        z=10**rng.uniform(-2.5,1.6)
        a,x,_=rng.dirichlet([.8,.8,.8])
        b,y,_=rng.dirichlet([.8,.8,.8])
        x/=1+z
        y/=1+z
        t=rng.uniform()
        p=t*a+(1-t)*b
        q=t*x+(1-t)*y
        assert kernel(p,q,z)<=t*kernel(a,x,z)+(1-t)*kernel(b,y,z)+3e-12
        assert kernel(a,x,z)<=kernel(a/2,x,z)+3e-12
    print("Truncated-weight integral vs kernel:",700,"equalities; 50000 convexity and monotonicity trials")

def random_inst(rng):
    A=np.linalg.qr(rng.normal(size=(4,2))+1j*rng.normal(size=(4,2)))[0].reshape(2,2,2)
    assert np.linalg.norm(sum(t.conj().T@t for t in A)-np.eye(2))<1e-13
    return A

def vec(a):
    v=np.zeros((2,)*len(a),complex)
    v.flat[0]=sqrt(max(0.,1-sum(a)))
    for j,x in enumerate(a):
        v.flat[1<<(len(a)-j-1)]=sqrt(x)
    return v

def act(v,M,j):
    return np.moveaxis(np.tensordot(M,v,axes=(1,j)),0,j)

def spectrum(v):
    def one(j):
        t=np.moveaxis(v,j,0).reshape(2,-1)
        d=np.linalg.eigvalsh(t@t.conj().T)
        return np.sum(entr(np.maximum(d,0)))/log(2)
    return np.array([one(j) for j in range(v.ndim)])

def tree(a,ops):
    r=len(a)
    prob={}
    credit_final=0.
    sum_ent=np.zeros(r)
    loss=0.
    for branches in product([0,1],repeat=r):
        y=vec(a)
        wts=a.copy()
        loss_path=0.
        for j,b in enumerate(branches):
            K=ops[j][b]
            sp=S(wts)
            q=abs(np.vdot(y,y))
            y=act(y,K,j)
            step_p=np.vdot(y,y).real/q
            R=np.linalg.qr(K)[1]
            wts=wts*abs(R[0,0])**2/step_p
            wts[j]*=abs(R[1,1]/R[0,0])**2
            assert min(wts)>-1e-10 and sum(wts)<=1+1e-10
            loss_path+=np.delete(sp-S(wts),j).sum()
        p=np.vdot(y,y).real
        prob[branches]=p
        assert np.max(abs(spectrum(y/sqrt(p))-S(wts)))<4e-10
        credit_final+=p*V(wts)
        sum_ent+=p*S(wts)
        loss+=p*loss_path
    assert abs(1-sum(prob.values()))<1e-12
    H_joint=sum(entr(p) for p in prob.values())/log(2)
    Hi=0.
    Si=0.
    for j in range(r):
        for b in [0,1]:
            v=act(vec(a),ops[j][b],j)
            p=np.vdot(v,v).real
            Hi+=entr(p)/log(2)
            Si+=p*spectrum(v/sqrt(p))[j]
    jointcap=Hi-H_joint+Si-sum_ent.sum()
    assert jointcap<=loss+3e-11
    assert loss<=(r-1)*(V(a)-credit_final)+2e-9
    return jointcap,loss,credit_final

def instruments():
    rng=np.random.default_rng(100721)
    count=0
    for r,reps in [(3,100),(4,50),(5,20)]:
        for trial in range(reps):
            a=np.ones(r)/r if trial%5==0 else rng.dirichlet(np.ones(r+1))[:-1]
            ops=[random_inst(rng) for _ in a]
            if trial%4==0:
                ops[1:]=[np.array([np.eye(2)/sqrt(2)]*2)]*(r-1)
            tree(a,ops)
            count+=2**r
    print("Single-site and simultaneous instrument checks: 170 instruments,",count,
          "outcome strings, with direct quantum marginal entropies")

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("tests require assertions")
    coefficient_test()
    test_kernel()
    instruments()
    print("All S7 potential checks passed.")
