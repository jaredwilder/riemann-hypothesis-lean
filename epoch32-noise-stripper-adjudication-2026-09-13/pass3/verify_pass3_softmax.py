import numpy as np

def S(a,L):
    return np.sinh(2*a*L)/(2*a)-L

def P(a,b,L):
    first=(np.cosh((a+b)*L)-1)/(a+b)
    second=0.0 if abs(a-b)<1e-14 else (np.cosh((a-b)*L)-1)/(a-b)
    return first+second

def theta(a,L,bs):
    sa=S(a,L)
    return sum((P(a,b,L)/sa)**2 for b in bs)

def lmin_cluster(a,L,bs,xis,n=2001):
    u=np.linspace(-L,L,n)
    h=u[1]-u[0]
    w=np.full(n,h); w[[0,-1]]*=0.5
    pars=[(a,0.0)]+list(zip(bs,xis))
    cols=[]; signs=[]
    for b,xi in pars:
        c=np.cosh(b*u)*np.exp(1j*xi*u)*np.sqrt(w)
        cols.append(np.sqrt(2)*c); signs.append(1.0)
    for b,xi in pars:
        s=np.sinh(b*u)*np.exp(1j*xi*u)*np.sqrt(w)
        cols.append(np.sqrt(2)*s); signs.append(-1.0)
    B=np.column_stack(cols)
    _,R=np.linalg.qr(B,mode='reduced')
    H=R@np.diag(signs)@R.conj().T
    return np.linalg.eigvalsh((H+H.conj().T)/2)[0]

rng=np.random.default_rng(20260913)
a=.2; L=15.0
print('random-cluster checks: actual relative negative floor >= Rayleigh softmax lower bound')
for k in range(5):
    bs=rng.uniform(.01,.12,5)
    xis=rng.uniform(-.1,.1,5)
    lm=lmin_cluster(a,L,bs,xis)
    actual=abs(lm)/(2*S(a,L))
    th=theta(a,L,bs)
    lower=max(0.0,1-th)
    print(f'case={k+1} theta={th:.12e} bound={lower:.12e} actual={actual:.12e} pass={actual+1e-8>=lower}')

print('\nfixed-gap asymptotic: theta -> 0')
a=.2
bs=[.05,.08,.10,.12]
for L in [10,15,20,25,30,40]:
    th=theta(a,L,bs)
    print(f'L={L:2d} theta={th:.12e} retained_floor_bound={max(0,1-th):.12e}')

print('\nco-maximal warning: b=a does not decay in the absolute-overlap bound')
for L in [10,20,30,40]:
    ratio=P(.2,.2,L)/S(.2,L)
    print(f'L={L:2d} P/S={ratio:.12e}')
