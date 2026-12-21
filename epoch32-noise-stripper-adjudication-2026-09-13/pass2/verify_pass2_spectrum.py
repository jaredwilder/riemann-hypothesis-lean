import numpy as np

def closed(a,L):
    A=L+np.sinh(2*a*L)/(2*a)
    B=2*L
    C=2*np.sinh(a*L)/a
    S=np.sinh(2*a*L)/(2*a)-L
    d=np.sqrt((A+B)**2-4*C*C)
    return np.sort(np.array([(A-B)-d, -2*S, (A-B)+d]))

def nystrom(a,L,n=1800):
    u=np.linspace(-L,L,n)
    h=u[1]-u[0]
    w=np.full(n,h); w[[0,-1]]*=0.5
    U=u[:,None]; V=u[None,:]
    K=2*(np.cosh(a*(U-V))-1)
    H=np.sqrt(w)[:,None]*K*np.sqrt(w)[None,:]
    ev=np.linalg.eigvalsh(H)
    return np.array([ev[0],ev[1],ev[-1]])

for a,L in [(0.3,4.25),(0.1,8.0),(0.1,40.0),(0.45,4.25)]:
    c=closed(a,L); q=nystrom(a,L)
    rel=np.max(np.abs(q-c)/np.maximum(1,np.abs(c)))
    print(f'a={a} L={L} closed={c} nystrom={q} max_scaled_error={rel:.3e}')
