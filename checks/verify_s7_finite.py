"""Finite spectral tests for the W manuscript. NumPy, no project imports."""
from math import log,sqrt
import numpy as np

def sample_states(rng,d):
    states=[]
    for _ in range(4):
        X=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
        rho=X@X.conj().T
        states.append(rho/np.trace(rho))
    return states

def spectral_test(rho,sigma,a):
    p,U=np.linalg.eigh(rho)
    q,V=np.linalg.eigh(sigma)
    good=q[None,:]<=p[:,None]*np.exp(-a)
    p_dist=p[:,None]*abs(U.conj().T@V)**2
    # Process p in increasing order, compare explicitly to the projection
    # on the span of the truncated vectors constructed independently by SVD.
    basis=[]
    cols=[]
    for i in range(len(p)):
        W=V[:,good[i]]
        z=W@(W.conj().T@U[:,i])
        cols.append(z.copy())
        for _ in range(2):
            for b in basis:z-=np.vdot(b,z)*b
        if np.linalg.norm(z)>1e-10:
            z=z/np.linalg.norm(z)
            assert abs(np.vdot(z,sigma@z))<=p[i]*np.exp(-a)+1e-10
            basis.append(z)
    proj=sum([np.outer(z,z.conj()) for z in basis],start=np.zeros_like(sigma))
    mat=np.array(cols).T
    L,s,_=np.linalg.svd(mat)
    alt=L[:,s>1e-10]
    assert np.max(abs(proj-alt@alt.conj().T))<2e-8
    assert np.trace(sigma@proj).real<=np.exp(-a)+1e-10
    assert np.trace(rho@proj).real+1e-10>=p_dist[good].sum()
    return proj

def pgm_check(rng):
    count=0
    for d in [2,4,8,12]:
        for _ in range(100):
            states=sample_states(rng,d)
            sigma=sum(states)/len(states)
            a=rng.uniform(-2,2)
            Q=[spectral_test(rho,sigma,a) for rho in states]
            H=sum(Q)
            p,U=np.linalg.eigh(H)
            t=np.zeros_like(p)
            t[p>1e-11]=1/np.sqrt(p[p>1e-11])
            inv=(U*t)@U.conj().T
            for effect in Q:
                dec=inv@effect@inv
                A=2*(np.eye(d)-effect)+4*(H-effect)-(np.eye(d)-dec)
                assert np.linalg.eigvalsh(A).min()>=-1e-8
                count+=1
    print("Gram-Schmidt threshold projections, HN operator checks:",count)

def f(D):
    p=2*D/(1+np.sqrt(np.maximum(1-4*D,0)))
    return (-p*np.log(p)-(1-p)*np.log1p(-p))/np.log(2)

def graded_test():
    for r in [3,4,5,8,10]:
        c=r-1
        goal=r*f(c/r**2)/(2*c)
        for T in [4,16,64,256,1024,4096]:
            l=np.arange(2,T+1)
            x=(l/T)**2/r
            y=((l-1)/T)**2/r
            assert np.all(y>=x/4-1e-16)
            total=r*(f(c*x*x)-f(c*y*y))
            sent=0.
            for k in range(c+1):
                z=(c-k)*x+k*y
                sent+=f(x*z)-f(y*z)
            gap=goal-((total-sent)/c).sum()
            assert gap>=-1e-11
            assert gap*T*T<3
            if T==4096:print("r",r,"T",T,"gap times T^2 %.8f"%(gap*T*T))

def moment_test():
    rows=0
    for r in [3,4,7]:
        for T in [3,8,32,128]:
            v_max=0.
            for l in range(2,T+1):
                x=(l/T)**2/r
                y=((l-1)/T)**2/r
                delta=x-y
                for k in range(r):
                    # Before this step k senders already have coefficient y.
                    total=(r-k)*x+k*y
                    choices=([y] if k else [])+([x] if k+1<r else [])
                    for b in choices:
                        off=sqrt(b*max(0,1-total))
                        sig=np.array([[1-b,off],[off,b]],complex)
                        rho=sig.copy()
                        rho[0,1]+=1j*sqrt(b*delta)
                        rho[1,0]=np.conj(rho[0,1])
                        p,U=np.linalg.eigh(rho)
                        q,V=np.linalg.eigh(sig)
                        assert min(p)>=((r-1)*x*x/16)*(1-1e-7)
                        P=p[:,None]*abs(U.conj().T@V)**2
                        Z=np.log(p[:,None]/q[None,:])
                        mu=(P*Z).sum()
                        var=(P*(Z-mu)**2).sum()
                        holevo=(f(b*(total-b))-f(b*(total-b-delta)))*log(2)
                        assert abs(mu-holevo)<2e-13
                        assert abs((P*np.exp(-Z)).sum()-1)<1e-10
                        assert var<=5*(1+np.max(abs(Z)))*mu+1e-12
                        v_max=max(v_max,var)
                        rows+=1
            assert T*v_max<=4
            if T==128:print("r",r,"largest observed T Var(Z) in nats",T*v_max)
    print("Conditional qubit variance checks:",rows)

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("tests require assertions")
    pgm_check(np.random.default_rng(20261214))
    graded_test()
    moment_test()
    print("All finite S7 checks passed.")
