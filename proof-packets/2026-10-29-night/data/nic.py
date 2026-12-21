import sys,numpy as np
N=int(float(sys.argv[1])) if len(sys.argv)>1 else 10**5
s=np.ones(N+1,bool);s[:2]=0
for p in range(2,int(N**.5)+1):
    if s[p]:s[p*p::p]=0
P=np.nonzero(s)[0].astype(float);th=np.cumsum(np.log(P));lp=np.cumsum(-np.log1p(-1/P));m=P>=3
f=np.exp(lp[m]-0.5772156649015329)/np.log(th[m]);x=P[m]
print(f"N={N} f>1 {int((f>1).sum())}/{len(f)} min(f-1)sqrtx {((f-1)*np.sqrt(x)).min():.4f} end {(f[-1]-1)*np.sqrt(x[-1]):.4f}")
