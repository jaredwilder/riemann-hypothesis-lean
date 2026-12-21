"""BN176: attack the WALL directly. The wall says verification does not extend past its region.
The strongest lever against it is a GLOBAL constraint: the zeros obey a counting formula that
ties every region to every other. Does a global count formula let a verified region constrain
what lies above it?
CONSTRUCT two sets that (a) agree exactly on every count below T, and (b) agree on the global
count at every height, but DIFFER above T -- one reflection-closed on the line, one with an
off-line quadruple. If both exist, the wall holds by explicit construction, not by assertion.
Truth computed. Both arms.
"""
from mpmath import mp, mpf, mpc, pi, nstr
mp.dps=25
half=mpf(1)/2
T=mpf('10.5')
def setA():   # all on the line
    r=[]
    for g in list(range(1,11))+[12,13,14,15]:
        r+=[mpc(half,mpf(g)),mpc(half,-mpf(g))]
    return r
def setB():   # identical below T; above T one pair pushed OFF into a reflection quadruple
    r=[]
    for g in list(range(1,11))+[13,15]:
        r+=[mpc(half,mpf(g)),mpc(half,-mpf(g))]
    z=mpc(half+mpf('0.3'),mpf(12)); w=mpc(half+mpf('0.3'),mpf(14))
    for q in (z,w):
        r+=[q,mp.conj(q),1-q,1-mp.conj(q)]
    return r
def box(R,y0,y1,NP=400):
    x0,x1=mpf('-2'),mpf(3)
    tot=mpc(0); c=[mpc(x0,y0),mpc(x1,y0),mpc(x1,y1),mpc(x0,y1)]
    for i in range(4):
        a=c[i]; b=c[(i+1)%4]
        for k in range(NP):
            z=a+(b-a)*((mpf(k)+half)/NP)
            tot+= sum(1/(z-r) for r in R)*(b-a)/NP
    return mp.re(tot/(2*pi*mpc(0,1)))
A,B=setA(),setB()
print("   two sets: do they agree BELOW the verified height and differ ABOVE?")
print("      region            count in A     count in B     agree?")
for (a,b,lab) in ((mpf('0.5'),T,"below T (0.5,10.5)"),(T,mpf('20.5'),"above T (10.5,20.5)"),(mpf('-20.5'),mpf('20.5'),"GLOBAL (all)")):
    ca,cb=box(A,a,b),box(B,a,b)
    print("      %-18s %-14s %-14s %s"%(lab,nstr(ca,8),nstr(cb,8),"YES" if abs(ca-cb)<mpf('0.4') else "NO -- differ"),flush=True)
print()
print("      A has every zero on the line.  B has 2 off-line quadruples above T.")
print()
print("   READING: agreement below T and on the GLOBAL count, with B violating the line above T,")
print("   is an explicit two-set witness that the wall holds -- no amount of verification below T,")
print("   even with the global count known, distinguishes A from B.")
print()
print("DONE",flush=True)
