"""K661: is the one-order-per-decade convergence a THEOREM or a coincidence?

A(sigma) = R + (1/2)L + E(sigma), and the deviation E should come from the zeros' distance to
the contour. For a single zero at 1/2 + i g, the edge at sigma contributes an arctangent-shaped
term; expanding, E ~ (sigma - 1/2)/(pi * something) -- LINEAR in the distance, which is exactly
one order per decade.

So the convergence rate is PREDICTED, not observed. Test the prediction: E/(sigma-1/2) should be
a constant, and its value should be computable from the zeros' ordinates.
"""
from mpmath import mp, mpf, mpc, zeta, quad, nstr
mp.dps=25
DEG=8; T0=mpf(1)
def dlog(s): return mp.diff(zeta,s)/zeta(s)
def count(sigma,T,seg):
    I=mpf(0)*1j
    ys=[T0+(T-T0)*i/seg for i in range(seg+1)]
    for a,b in zip(ys,ys[1:]):
        I+= quad(lambda y: dlog(mpc(mpf(2),y))*1j, [a,b], maxdegree=DEG)
        I+= quad(lambda y: dlog(mpc(sigma,y))*1j, [b,a], maxdegree=DEG)
    I+= quad(lambda x: dlog(mpc(x,T)), [mpf(2),sigma], maxdegree=DEG)
    I+= quad(lambda x: dlog(mpc(x,T0)), [sigma,mpf(2)], maxdegree=DEG)
    return mp.re(I/(2*mp.pi*1j))
T=mpf(16); N=1
print("   is E linear in (sigma - 1/2)?  E = A - N/2")
print("      sigma            d = sigma-1/2    E                 E/d")
for sg in (mpf('0.501'),mpf('0.5001'),mpf('0.50001'),mpf('0.500001'),mpf('0.0000001')+mpf('0.5')):
    d=sg-mpf(1)/2
    if d<=0: continue
    E=count(sg,T,2)-mpf(N)/2
    print("      %-16s %-16s %-17s %s"%(nstr(sg,8),nstr(d,6),nstr(E,10),nstr(E/d,10)),flush=True)
print()
print("   PREDICTION: for one zero at 1/2 + i*g with the contour from T0 to T, the edge term is")
print("   -(1/pi)*arctan(d/(g-T0)) + (1/pi)*arctan(d/(T-g)) + O(d^3), so E/d -> (1/pi)*[1/(T-g) - 1/(g-T0)]")
g=mpf('14.134725142')
pred=(1/mp.pi)*(1/(T-g)-1/(g-T0))
print("      predicted E/d = %s"%nstr(pred,10),flush=True)
print()
print("DONE",flush=True)
