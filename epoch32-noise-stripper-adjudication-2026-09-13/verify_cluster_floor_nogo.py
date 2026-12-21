import numpy as np

def trap_vectors(a, x, u, weights):
    c=np.cosh(a*u)*np.exp(1j*x*u)
    s=np.sinh(a*u)*np.exp(1j*x*u)
    return c*np.sqrt(weights), s*np.sqrt(weights)

def lmin_grid(A,X,W,L,Ngrid=4001):
    u=np.linspace(-L,L,Ngrid)
    du=u[1]-u[0]
    qw=np.full(Ngrid,du); qw[[0,-1]]*=0.5
    cols=[]; signs=[]
    for a,x,w in zip(A,X,W):
        c,s=trap_vectors(a,x,u,qw)
        cols.append(np.sqrt(2*w)*c); signs.append(1.0)
    for a,x,w in zip(A,X,W):
        c,s=trap_vectors(a,x,u,qw)
        cols.append(np.sqrt(2*w)*s); signs.append(-1.0)
    B=np.column_stack(cols)
    # B = U R; Q's nonzero spectrum is R J R^* on coefficient-image dimension.
    U,R=np.linalg.qr(B,mode='reduced')
    H=R@np.diag(signs)@R.conj().T
    return np.linalg.eigvalsh((H+H.conj().T)/2).min()

L=40.0; a=0.1; r=0.05; n=32; b=1e-6
iso=lmin_grid([a],[0.0],[1.0],L)
print(f'isolated lambda_min = {iso:.12e}')
print('32 near-line partner locations in [-0.05,0.05], displacement 1e-6')
for mult in [1,10,100,1000,10000]:
    xs=np.linspace(-r,r,n)
    A=[a]+[b]*n; X=[0.0]+list(xs); W=[1.0]+[float(mult)]*n
    lm=lmin_grid(A,X,W,L)
    print(f'multiplicity_per_partner={mult:5d} total_partner_quartets={mult*n:7d} lambda_min={lm:.12e} relative={abs(lm/iso):.12e}')
