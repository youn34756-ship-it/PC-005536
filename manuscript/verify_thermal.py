"""Reproduce the finite-dimensional QBP and canonical-purification checks."""
import numpy as np
from scipy.linalg import eigh, expm_frechet
from scipy.special import xlogy
import csv
I = np.eye(2); X = np.array([[0,1],[1,0.]]); Z = np.diag([1.,-1.])
def kron_all(ops):
    a=np.array([[1.]])
    for b in ops: a=np.kron(a,b)
    return a
def canonical(H,beta,da,db):
    e,U=eigh(H); f=np.exp(-beta*(e-e[0])/2); f/=np.linalg.norm(f)
    A=(U*f)@U.conj().T
    p=np.linalg.svd(A.reshape(da,db,da,db).transpose(0,2,1,3).reshape(da*da,db*db),compute_uv=False)**2
    return p,-np.sum(xlogy(p,p))
def model(m,beta,J=1.):
    d=2**m
    V=sum(np.kron(kron_all([Z]*j+[X]+[I]*(m-j-1)),kron_all([I]*j+[Z]+[I]*(m-j-1))) for j in range(m))*J/np.sqrt(m)
    assert np.max(np.abs(V@V-J**2*np.eye(d*d)))<1e-12
    p,S=canonical(V,beta,d,d)
    t=(1-1/np.cosh(beta*J))/2
    target=np.array([1-t]+[t/m]*m)
    assert np.allclose(p[:m+1],target,atol=2e-12) and np.sum(p[m+1:])<1e-12
    Sex=-xlogy(t,t)-xlogy(1-t,1-t)+t*np.log(m)
    assert abs(S-Sex)<1e-10
    return m,beta,S,Sex
def qbp_check(rng,n,beta):
    M=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)); H=(M+M.conj().T)/(2*np.sqrt(n))
    M=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)); V=(M+M.conj().T)/(2*np.sqrt(n))
    e,U=eigh(H); b=beta/2
    d=b*(e[:,None]-e[None,:])/2
    k=np.ones_like(d); z=abs(d)>1e-14; k[z]=np.tanh(d[z])/d[z]
    Q=U@(k*(U.conj().T@V@U))@U.conj().T
    P,dP=expm_frechet(-b*H,-b*V)
    return np.linalg.norm(dP+b/2*(P@Q+Q@P))/max(np.linalg.norm(dP),1e-15)
if __name__=='__main__':
    rng=np.random.default_rng(5536)
    errs=[qbp_check(rng,8,beta) for beta in [0.1,1,4,10] for _ in range(8)]
    assert max(errs)<1e-11
    print('QBP derivative: 32 cases, maximum relative residual:',max(errs))
    rows=[model(m,beta) for m in range(1,5) for beta in [0.5,1,2,4]]
    with open('thermal_check.csv','w',newline='') as f:
        w=csv.writer(f); w.writerow(['m','beta_J','entropy_ED','entropy_exact']); w.writerows(rows)
    print('Clifford model: 16 cases, max entropy error:',max(abs(r[2]-r[3]) for r in rows))
