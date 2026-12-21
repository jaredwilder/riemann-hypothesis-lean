"""K903: does the ORDERING the object supplies retain the first-order response?

The object's ordering is by HEIGHT (imaginary part), available from N(T) without locating zeros.
A violating pair sits at 1/2 +- d + i*gamma -- SAME height, different real parts. So ordering by
HEIGHT cannot separate the pair either: both members share gamma.

SYMBOLIC SCREEN FIRST (SA15). Weight the k-th zero by height order, g(z) = real part:
  on the line:   two zeros at heights g1 < g2, real parts 1/2, 1/2
  violated:      a pair at the SAME height gamma with real parts 1/2+d, 1/2-d
  F = sum w_k * Re(z_k)
  on the line:   (w_j + w_{j+1}) * 1/2
  violated:      w_j(1/2+d) + w_{j+1}(1/2-d) = (w_j+w_{j+1})/2 + (w_j - w_{j+1}) d
  difference = (w_j - w_{j+1}) d          -- FIRST ORDER in d, if the two get DIFFERENT weights.

But they share a height, so the height order gives them the SAME weight unless the tie is broken.
Tie broken by real part => presupposes what we are detecting.
VERIFY both branches numerically.
"""
from mpmath import mp, mpf, mpc, nstr
mp.dps=40
half=mpf(1)/2
print("   SYMBOLIC SCREEN: height-ordered weights on a same-height violating pair")
print("      case                         d=1e-2        d=1e-4        d=1e-6       order")
for tag,(wj,wk) in (("distinct weights w=1,w'=2",(mpf(1),mpf(2))),("SAME weight (height tie)",(mpf(1),mpf(1)))):
    row=[]
    for ds in ('0.01','0.0001','0.000001'):
        d=mpf(ds)
        on  = (wj+wk)*half
        vio = wj*(half+d) + wk*(half-d)
        row.append(abs(vio-on))
    o="-" if row[0]==0 else nstr(mp.log(row[0]/row[2])/mp.log(mpf(10)**4),5)
    print("      %-28s %-13s %-13s %-12s %s"%(tag,nstr(row[0],6),nstr(row[1],6),nstr(row[2],6),o),flush=True)
print()
print("   and the ROOT CAUSE: do the two members share a height?")
g=mpf('14.134725')
z1=mpc(half+mpf('0.01'),g); z2=mpc(half-mpf('0.01'),g)
print("      violating pair heights: %s and %s   equal? %s"%(nstr(mp.im(z1),10),nstr(mp.im(z2),10),mp.im(z1)==mp.im(z2)),flush=True)
print()
print("   READING: a height tie forces equal weights, which the control above shows gives ZERO.")
print("   The object's own ordering therefore cannot separate the pair.")
print()
print("DONE",flush=True)
