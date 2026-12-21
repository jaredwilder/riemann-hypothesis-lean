"""BN122: is the small-margin separation STRUCTURAL (the pair's own factor) or deep?

Decompose |D| = |own factor| * |cross factors|.
  own(complex) = (2*im)^2 = 4 im^2      own(real) = (2e)^2 = 4 e^2
  ratio_own = (im/e)^2
If ratio_total == ratio_own to high accuracy, the separation is ENTIRELY the pair's own factor --
structural and trivial, carrying no information about the rest of the configuration.
If ratio_total differs, the cross terms contribute and the effect is not trivial.
K811: margin the only variable; both factors printed.
"""
from mpmath import mp, mpf, mpc, nstr
import random
mp.dps=60
def prod_pairs(r, skip):
    p=mpf(1)
    for i in range(len(r)):
        for j in range(i+1,len(r)):
            if (i,j)==skip: continue
            p*=(r[i]-r[j])**2
    return mp.re(p)
n=8
print("   decompose the ratio into OWN factor and CROSS factors (K811: margin only)")
print("      im          ratio_total          ratio_own=(im/e)^2   ratio_cross         cross!=1?")
random.seed(2)
base=sorted(mpf(random.uniform(0,10)) for _ in range(n-2))
c=mpf(random.uniform(2,8))
d0=min(abs(c-x) for x in base); e=d0/4
print("      (one fixed configuration; e = %s)"%nstr(e,8),flush=True)
for ims in ('0.003','0.0003','0.00003','0.000003'):
    im=mpf(ims)
    rc=[mpc(x,0) for x in base]+[mpc(c,im),mpc(c,-im)]
    rr=[mpc(x,0) for x in base]+[mpc(c-e,0),mpc(c+e,0)]
    k=(n-2,n-1)
    own_c=mp.re((rc[k[0]]-rc[k[1]])**2); own_r=mp.re((rr[k[0]]-rr[k[1]])**2)
    cro_c=prod_pairs(rc,k);             cro_r=prod_pairs(rr,k)
    tot=abs(own_c*cro_c)/abs(own_r*cro_r)
    ro=abs(own_c)/abs(own_r)
    rc_=abs(cro_c)/abs(cro_r)
    print("      %-11s %-20s %-20s %-19s %s"%(ims,nstr(tot,8),nstr(ro,8),nstr(rc_,8),"yes" if abs(rc_-1)>mpf('0.01') else "no (structural)"),flush=True)
print()
print("   READING: ratio_cross == 1 means the WHOLE separation is the pair's own factor --")
print("   structural, trivial, and carrying nothing about the configuration.")
print()
print("DONE",flush=True)
