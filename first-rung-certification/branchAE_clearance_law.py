"""BN91: how fast does the CONTOUR CLEARANCE shrink on the object?

The count's cost is set by the contour's distance to the nearest zero. On the object the zeros
have mean spacing 2*pi/log T, so a contour placed MIDWAY between consecutive zeros has clearance
~ pi/log T -- shrinking only LOGARITHMICALLY, not polynomially.

That is qualitatively different from every other cost this campaign has measured (all eps^2).

MEASURE IT on the real zeros: place a horizontal contour edge at the midpoint between consecutive
zeta zeros and read the actual clearance against pi/log(gamma). Expected value printed beside
every measurement (SA13).
"""
from mpmath import mp, mpf, zetazero, nstr, log, pi
import time
mp.dps=20
t0=time.time()
J=60
g=[mp.im(zetazero(j)) for j in range(1,J+1)]
print("   %d zeros in %.1fs"%(J,time.time()-t0),flush=True)
print()
print("   clearance of a midpoint contour vs the predicted pi/log(gamma)   (SA13: expected beside)")
print("      j     gamma          clearance        expected pi/log g   ratio")
for j in (1,5,10,20,30,40,50,58):
    c=(g[j]+g[j+1])/2
    cl=min(abs(c-x) for x in g)
    pred=pi/log(g[j])
    print("      %-5d %-14s %-16s %-19s %s"%(j+1,nstr(g[j],8),nstr(cl,8),nstr(pred,8),nstr(cl/pred,6)),flush=True)
print()
print("   and the WORST clearance over all consecutive midpoints in the sample")
worst=None
for j in range(len(g)-1):
    c=(g[j]+g[j+1])/2
    cl=min(abs(c-x) for x in g)
    if worst is None or cl<worst[0]: worst=(cl,j+1,g[j])
print("      worst midpoint clearance = %s at j=%d (gamma=%s);  pi/log g = %s"%(nstr(worst[0],8),worst[1],nstr(worst[2],8),nstr(pi/log(worst[2]),8)),flush=True)
print()
print("   READING: a clearance shrinking like 1/log T is LOGARITHMIC -- a cost the campaign has")
print("   never faced before, since every earlier wall shrank like a power of the margin.")
print()
print("DONE",flush=True)
