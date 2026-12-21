"""BN174: the COST DICHOTOMY is the live bound. State it exactly and test whether additivity
lowers it. The separator costs samples per region. If verdicts are additive, a tall region can be
covered by M short regions each costing c, total Mc -- versus one tall region costing C(T).
MEASURE both: does decomposition make the total cost SMALLER, EQUAL, or LARGER?
K811 one variable (the number of pieces). Truth printed.
"""
from mpmath import mp, mpf, mpc, nstr, pi, exp
mp.dps=25
half=mpf(1)/2
R=[]
for g in range(1,21):
    R+= [mpc(half,mpf(g)),mpc(half,-mpf(g))]
def box(y0,y1,NP):
    x0,x1=mpf('-1'),mpf(2)
    tot=mpc(0); c=[mpc(x0,y0),mpc(x1,y0),mpc(x1,y1),mpc(x0,y1)]
    for i in range(4):
        a=c[i]; b=c[(i+1)%4]
        for k in range(NP):
            z=a+(b-a)*((mpf(k)+half)/NP)
            tot+= sum(1/(z-r) for r in R)*(b-a)/NP
    return mp.re(tot/(2*pi*mpc(0,1)))
def minNP(y0,y1,true):
    for NP in (10,20,40,80,160,320,640,1280,2560):
        if abs(box(y0,y1,NP)-true)<mpf('0.4'): return NP
    return None
Y0,Y1=mpf('0.5'),mpf('20.5')
print("   cost of ONE tall region vs M stacked pieces, minimum samples per side to be correct")
print("      pieces   per-piece NP   TOTAL samples")
for M in (1,2,4,10,20):
    h=(Y1-Y0)/M; tot=0; ok=True
    for i in range(M):
        a=Y0+h*i; b=Y0+h*(i+1)
        true=sum(1 for r in R if a<mp.im(r)<b)
        n=minNP(a,b,true)
        if n is None: ok=False; break
        tot+= 4*n
    print("      %-8d %-14s %s"%(M,"varies" if M>1 else str(tot//4),tot if ok else "FAILED"),flush=True)
print()
print("   READING: if the total falls with M, additivity BUYS cost; if it rises, decomposition")
print("   costs more than it saves and the cost dichotomy is untouched by additivity.")
print()
print("DONE",flush=True)
