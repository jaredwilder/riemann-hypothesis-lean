import sys,math,numpy as np
N=int(float(sys.argv[1])) if len(sys.argv)>1 else 10**6
s=np.ones(N+1,bool);s[:2]=0
for p in range(2,int(N**.5)+1):
    if s[p]:s[p*p::p]=0
a=np.zeros(N+1)
for p in np.nonzero(s)[0]:
    q=int(p);k=1
    while q<=N: a[q]=1.0/(k*q); q*=int(p); k+=1   # Lambda(n)/(n log n) = 1/(k p^k)
A=np.cumsum(a)
print(f"N={N} A(N)-loglogN={A[N]-math.log(math.log(N)):.6f} gamma=0.577216")
