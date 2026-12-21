"""K995: the crowding test done right -- box FIXED, spacing shrinks, enclosed count GROWS.
Analytic evaluation (one cot call per sample). Enclosed count printed (SC35).
"""
from mpmath import mp, mpf, mpc, nstr, cot, pi
mp.dps=30
def cnt(s,x0,x1,y0,y1,NP):
    tot=mpc(0)
    c=[mpc(x0,y0),mpc(x1,y0),mpc(x1,y1),mpc(x0,y1)]
    for i in range(4):
        a=c[i]; b=c[(i+1)%4]
        for k in range(NP):
            t=(mpf(k)+mpf('0.5'))/NP
            z=a+(b-a)*t
            tot+= (pi/s)*cot(pi*z/s)*(b-a)/NP
    return mp.re(tot/(2*pi*mpc(0,1)))
x0,x1=mpf('0.05'),mpf('8.05')   # FIXED box, never moves
y0,y1=mpf('-0.4'),mpf('0.4')
print("   FIXED box [0.05,8.05] x [-0.4,0.4]; spacing shrinks; enclosed count GROWS (K811/SC35)")
print("      spacing s   enclosed   min NP     total evals")
for s_ in ('1','0.5','0.25','0.125','0.0625'):
    s=mpf(s_)
    enclosed=sum(1 for k in range(1,2000) if x0< k*s <x1)
    best=None; NP=25
    while NP<=25600:
        v=cnt(s,x0,x1,y0,y1,NP)
        if abs(v-enclosed)<mpf('0.4'): best=NP; break
        NP*=2
    print("      %-11s %-10d %-10s %s"%(s_,enclosed,best if best else ">25600",(4*best if best else "-")),flush=True)
print()
print("   READING: enclosed grows and the box is fixed, so a growing min NP is the crowding")
print("   cost and a flat one is crowding resistance.")
print()
print("DONE",flush=True)
