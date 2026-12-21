"""BN184: DERIVE the obstruction in closed form instead of reading it off a table.
Quadruple at z = 1/2+d+it: points z, zbar, 1-z, 1-zbar.
Two on-line pairs at heights g,h: squared heights u=g^2, v=h^2.
Match p2 and p4. Solve exactly for u+v and uv, then the discriminant decides admissibility.
Do it with exact rational arithmetic where possible, and CHECK the closed form against the
measured table rows from last round.
"""
from fractions import Fraction as F
from mpmath import mp, mpf, mpc, nstr, sqrt
mp.dps=40
half=mpf(1)/2
def pk(S,k): return sum(w**k for w in S)
def quad(d,t):
    z=mpc(half+d,t); return [z,mp.conj(z),1-z,1-mp.conj(z)]
def pair(g): return [mpc(half,g),mpc(half,-g)]
# pair moments: p2 = 2*(1/4 - u),  p4 = 2*(1/16 - (3/2)u + u^2)   [check numerically]
def p2pair(u): return 2*(mpf(1)/4-u)
def p4pair(u): return 2*(mpf(1)/16-mpf('1.5')*u+u**2)
print("   STEP 0  verify the pair-moment formulas against direct summation")
for g in ('1','3.7','13.5'):
    gg=mpf(g); u=gg**2; S=pair(gg)
    print("      g=%-6s p2 direct %-18s formula %-18s | p4 direct %-20s formula %s"
          %(g,nstr(mp.re(pk(S,2)),10),nstr(p2pair(u),10),nstr(mp.re(pk(S,4)),12),nstr(p4pair(u),12)),flush=True)
print()
print("   STEP 1  solve u+v and uv from the two matched moments, then the discriminant")
print("      d      t        u+v              uv               DISC = (u+v)^2-4uv   admissible?")
for d in ('0.01','0.3','1.0','3.0'):
    for t in ('5','13.5','40'):
        dd,tt=mpf(d),mpf(t)
        Q=quad(dd,tt)
        # p2: 2*(1/4-u)+2*(1/4-v) = 1 - 2(u+v) = P2  -> u+v = (1-P2)/2
        P2=mp.re(pk(Q,2)); s=(1-P2)/2
        # p4: 2*(1/16-1.5u+u^2)+2*(1/16-1.5v+v^2) = 1/4 -3(u+v) +2(u^2+v^2) = P4
        P4=mp.re(pk(Q,4))
        sq=(P4-mpf(1)/4+3*s)/2          # = u^2+v^2
        pr=(s**2-sq)/2                  # = uv
        disc=s**2-4*pr
        ok = disc>=0
        print("      %-6s %-8s %-16s %-16s %-20s %s"%(d,t,nstr(s,10),nstr(pr,10),nstr(disc,10),"YES" if ok else "no"),flush=True)
print()
print("   STEP 2  the discriminant in closed form: compare DISC against -16 d^2 t^2 ... and against")
print("      other candidate closed forms, printing the ratio so a match is visible not asserted")
print("      d      t        DISC                 DISC / (d^2 t^2)      DISC / (d t)^2 *(-16)?")
for d in ('0.01','0.3','1.0','3.0'):
    for t in ('5','13.5','40'):
        dd,tt=mpf(d),mpf(t); Q=quad(dd,tt)
        P2=mp.re(pk(Q,2)); s=(1-P2)/2
        P4=mp.re(pk(Q,4)); sq=(P4-mpf(1)/4+3*s)/2; pr=(s**2-sq)/2
        disc=s**2-4*pr
        print("      %-6s %-8s %-20s %-21s %s"%(d,t,nstr(disc,12),nstr(disc/(dd**2*tt**2),12),nstr(disc/(-16*dd**2*tt**2),12)),flush=True)
print()
print("DONE",flush=True)
