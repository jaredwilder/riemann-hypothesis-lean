"""K1047: build the COUNT-PRESERVING version. One off-line quadruple replaces TWO on-line pairs.
Then the two sets must agree below T AND globally, differing only above T.
DISCRIMINATOR PRINTED AND CHECKED BEFORE ANY READING (the SA18 law, written last round).
"""
from mpmath import mp, mpf, mpc, pi, nstr
mp.dps=25
half=mpf(1)/2
T=mpf('10.5')
def box(R,y0,y1,NP=400):
    x0,x1=mpf('-2'),mpf(3)
    tot=mpc(0); c=[mpc(x0,y0),mpc(x1,y0),mpc(x1,y1),mpc(x0,y1)]
    for i in range(4):
        a=c[i]; b=c[(i+1)%4]
        for k in range(NP):
            z=a+(b-a)*((mpf(k)+half)/NP)
            tot+= sum(1/(z-r) for r in R)*(b-a)/NP
    return mp.re(tot/(2*pi*mpc(0,1)))
# A: on-line pairs at 1..10 and at 12,13,14,15  -> above T: 4 zeros (2 pairs -> 8 points? no)
# count points: each g gives 2 points (+g,-g). Restrict boxes to POSITIVE side only for clarity.
def A():
    r=[]
    for g in list(range(1,11))+[12,13,14,15]: r+=[mpc(half,mpf(g)),mpc(half,-mpf(g))]
    return r
def B():
    # above T keep 12,15 on line (2 points each side); replace 13,14 by ONE quadruple -> 4 points
    r=[]
    for g in list(range(1,11))+[12,15]: r+=[mpc(half,mpf(g)),mpc(half,-mpf(g))]
    z=mpc(half+mpf('0.3'),mpf('13.5'))
    r+=[z,mp.conj(z),1-z,1-mp.conj(z)]
    return r
a,b=A(),B()
print("   COUNT-PRESERVING construction. discriminators printed and CHECKED first.")
rows=[]
for (y0,y1,lab) in ((mpf('0.5'),T,"below T"),(T,mpf('20.5'),"above T"),(mpf('-20.5'),mpf('20.5'),"GLOBAL")):
    ca,cb=box(a,y0,y1),box(b,y0,y1)
    same=abs(ca-cb)<mpf('0.4')
    rows.append((lab,ca,cb,same))
    print("      %-9s A=%-12s B=%-12s %s"%(lab,nstr(ca,8),nstr(cb,8),"agree" if same else "DIFFER"),flush=True)
below=rows[0][3]; glob=rows[2][3]; above=rows[1][3]
print()
print("      CHECK: below agrees=%s  global agrees=%s  above agrees=%s"%(below,glob,above),flush=True)
if below and glob and not above:
    print("      *** WITNESS BUILT: the two sets are indistinguishable below T and globally,")
    print("      and B violates the line above T. The wall holds by explicit construction.")
elif below and glob and above:
    print("      counts agree everywhere -- the COUNT cannot see the violation at all,")
    print("      which is a stronger statement than the wall and must be checked separately.")
else:
    print("      NO WITNESS: the construction is still separable. reading withheld.")
print()
print("DONE",flush=True)
