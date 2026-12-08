"""Full-Fock-space exact diagonalization and analytic plot for the spin-dressed star."""
import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

def fermion_annihilation(n, j):
    cols = np.array([b for b in range(1 << n) if (b >> j) & 1])
    rows = cols ^ (1 << j)
    signs = np.array([(-1)**int(int(b & ((1 << j)-1)).bit_count()) for b in cols])
    return sp.csr_matrix((signs, (rows, cols)), shape=(1 << n, 1 << n), dtype=float)

def model(m, J=.5, D0=1.):
    fa, fb = 1 << (m+1), 1 << m
    A = sp.diags([D0*(1-(b&1)+(b>>1).bit_count()) for b in range(fa)])
    B = sp.csr_matrix((fb,fb))
    IA, IB = sp.eye(fa,format='csr'), sp.eye(fb,format='csr')
    V = sp.csr_matrix((fa*fb,fa*fb))
    c0 = fermion_annihilation(m+1, 0)
    for j in range(m):
        cj = fermion_annihilation(m+1,j+1)
        hop = cj.T @ c0 + c0.T @ cj
        Z = sp.diags([float((-1)**((b>>j)&1)) for b in range(fb)])
        X = sp.csr_matrix((np.ones(fb),(np.arange(fb) ^ (1<<j),np.arange(fb))),shape=(fb,fb))
        B += D0/2*(IB-X)
        V += J/np.sqrt(m)*sp.kron(hop,Z,format='csr')
    H0 = sp.kron(A,IB,format='csr')+sp.kron(IA,B,format='csr')
    return H0,V,fa,fb

def spectrum(m,J=.5,D0=1.):
    H0,V,fa,fb=model(m,J,D0)
    e, u = eigsh(H0+V,k=2,which='SA',tol=1e-12,v0=np.random.default_rng(123+m).normal(size=fa*fb))
    order=np.argsort(e); e=e[order]; u=u[:,order]
    p=np.linalg.svd(u[:,0].reshape(fa,fb),compute_uv=False)**2
    p=p[p>1e-14]
    target=.5*(1-3*D0/np.sqrt(9*D0**2+4*J**2))
    expected=np.array([1-target]+[target/m]*m)
    assert len(p)==len(expected) and np.allclose(p,expected,atol=1e-10)
    norm=abs(eigsh(V,k=1,which='LM',return_eigenvectors=False,tol=1e-11)[0])
    assert abs(norm-J)<1e-9
    assert e[1]-e[0]>=D0-J-1e-9
    S=-np.dot(p,np.log(p))
    Sex=-(1-target)*np.log(1-target)-target*np.log(target)+target*np.log(m)
    assert abs(S-Sex)<1e-10
    return m,norm,e[0],e[1]-e[0],S,Sex

if __name__=='__main__':
    data=np.array([spectrum(m) for m in range(1,6)])
    print('m, norm_V, E0, gap, entropy_ED, entropy_formula')
    for r in data: print(', '.join(f'{x:.12f}' for x in r))
    np.savetxt('ground_check.csv',data,delimiter=',',header='m,norm_V,E0,gap,entropy_ED,entropy_formula',comments='')
    m=np.geomspace(1,1e8,300); J=.5; D0=1.
    p=.5*(1-3*D0/np.sqrt(9*D0**2+4*J**2))
    h=-(1-p)*np.log(1-p)-p*np.log(p)
    plt.rcParams.update({'font.size':10,'axes.spines.top':False,'axes.spines.right':False,'pdf.fonttype':42})
    fig,ax=plt.subplots(figsize=(6.0,3.2),layout='constrained')
    ax.plot(m,h+p*np.log(m),label=r'$h_2(p)+p\ln m$',lw=2)
    ax.scatter(data[:,0],data[:,4],label='Full Fock-space ED',s=25,zorder=3)
    ax.set(xscale='log',xlabel='Number of hopping channels $m$',ylabel='Ground-state entanglement $S$ (nats)')
    ax.legend(frameon=False); ax.grid(alpha=.18)
    fig.savefig('ground_entropy.pdf')
