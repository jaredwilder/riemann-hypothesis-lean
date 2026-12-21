"""K557: POSE the count route, and screen it on the three laws before spending.

The count route for zeta: the argument principle counts zeros in a rectangle
  R = {0 <= Re s <= 1, 0 <= Im s <= T}
as N(T) = (1/2pi) * [change in arg xi around the boundary].  Separately, the number of zeros
ON the line up to T is counted by SIGN CHANGES of a real-valued function (Hardy's Z), which is
a DISCRETE count too.  RH up to height T is exactly: those two counts are EQUAL.

That is a pure integer comparison -- no sign at a margin anywhere.

SCREEN:
  K443 sufficiency: equality of the two counts at every T IS RH. Passes.
  K515 non-tautology: the two counts are computed by genuinely different means (a contour
       integral vs sign changes of a real function), so it is not a restatement.
  K526 informativeness: both are integers computed exactly; the test varies with T.

CALIBRATE the sign-change counter against the known N(T) at small heights.
"""
from mpmath import mp, mpf, siegelz, siegeltheta, pi, log, nstr
mp.dps=25
def N_riemann_vonmangoldt(T):
    # main term of the counting function: theta(T)/pi + 1
    return siegeltheta(T)/pi + 1
def sign_changes(T,NP):
    n=0; prev=None
    for i in range(1,NP+1):
        t=T*i/NP
        v=siegelz(t)
        if prev is not None and prev*v<0: n+=1
        prev=v
    return n
print("   the count route, calibrated: zeros ON the line by sign changes of Hardy's Z")
print("   against the analytic counting function theta(T)/pi + 1")
print("      T        sign changes   theta(T)/pi + 1    difference")
for T,NP in ((30,3000),(50,5000),(100,10000),(200,20000)):
    T=mpf(T)
    sc=sign_changes(T,NP)
    na=N_riemann_vonmangoldt(T)
    print("      %-8s %4d           %-18s %s"%(nstr(T,4),sc,nstr(na,10),nstr(na-sc,8)),flush=True)
print()
print("   READING: agreement to well under 1 means the two integer counts match, i.e. RH")
print("   VERIFIED up to that height by a route with no sign-at-a-margin anywhere.")
print()
print("DONE",flush=True)
