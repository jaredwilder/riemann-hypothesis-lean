"""K867's discharge condition: a quotient whose spread NARROWS as the margin falls.

The spread is 14-17 orders because |D| multiplies n(n-1)/2 pair factors, each varying. The
natural fix is to take the GEOMETRIC MEAN -- the 1/(pair count) power -- which turns a product of
varying factors into an average and must compress the spread by that exponent.

For n=8 there are 28 pairs, so the 28th root should compress 14-17 orders down to ~0.5-0.6.
TEST IT, and test whether the compressed quantity still separates complex from real.
CONTROL FIRST (the law): all-real configurations must sit ABOVE the complex ones.
"""
from mpmath import mp, mpf, mpc, nstr
import random
mp.dps=50
def disc(r):
    p=mpf(1)
    for i in range(len(r)):
        for j in range(i+1,len(r)):
            p*=(r[i]-r[j])**2
    return mp.re(p)
n=8; NP=n*(n-1)//2
print("   geometric mean witness: |D|^(1/%d)  (compresses a product of %d pair factors)"%(NP,NP))
print("      im         min G(complex)       max G(complex)       spread(orders)   min G(all-real)")
random.seed(2)
reals=[]
for t in range(150):
    base=sorted(mpf(random.uniform(0,10)) for _ in range(n))
    reals.append(abs(disc([mpc(x,0) for x in base]))**(mpf(1)/NP))
rmin=min(reals)
for ims in ('0.3','0.1','0.03','0.01','0.003'):
    im=mpf(ims); lo=hi=None
    random.seed(2)
    for t in range(150):
        base=sorted(mpf(random.uniform(0,10)) for _ in range(n-2))
        c=mpf(random.uniform(2,8))
        r=[mpc(x,0) for x in base]+[mpc(c,im),mpc(c,-im)]
        v=abs(disc(r))**(mpf(1)/NP)
        if lo is None or v<lo: lo=v
        if hi is None or v>hi: hi=v
    print("      %-10s %-20s %-20s %-16s %s"%(ims,nstr(lo,8),nstr(hi,8),nstr(mp.log(hi/lo,10),5),nstr(rmin,8)),flush=True)
print()
print("   READING: spread in ORDERS should drop by a factor of %d. Separation holds only if"%NP)
print("   max G(complex) < min G(all-real).")
print()
print("DONE",flush=True)
