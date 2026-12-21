"""K1043's named escape: does the per-piece sample floor FALL with the region?
The theorem assumes a constant floor. Measure the floor directly against region height, with a
finer ladder starting below the previous run's smallest budget (which was 10 and already passed
at M=1, so the floor was never located). K811: one variable, height. Truth computed per piece.
"""
from mpmath import mp, mpf, mpc, pi
mp.dps=25
half=mpf(1)/2
R=[]
for g in range(1,41):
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
print("   the per-piece FLOOR against region height; ladder from 1, truth computed")
print("      height   true count   minimum NP per side")
for H in (1,2,4,8,16,32):
    a=mpf('0.5'); b=a+H
    true=sum(1 for r in R if a<mp.im(r)<b)
    f=None
    for NP in (1,2,3,4,6,8,12,16,24,32,48,64,128,256):
        if abs(box(a,b,NP)-true)<mpf('0.4'): f=NP; break
    print("      %-8d %-12d %s"%(H,true,f if f else ">256"),flush=True)
print()
print("   READING: a floor CONSTANT in height leaves K1043 binding. A floor that GROWS means")
print("   decomposition is even worse than linear. A floor that FALLS is the escape.")
print()
print("DONE",flush=True)
