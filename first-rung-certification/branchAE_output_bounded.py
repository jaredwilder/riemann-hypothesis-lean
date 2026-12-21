"""BN93: does an instrument of BOUNDED cost exist at all, or is its nonexistence forced?

A bounded-cost instrument would decide "are all zeros below T on the line" at a cost independent
of T. The zero COUNT below T grows like T log T, so any instrument that must distinguish
configurations differing in one zero's position must distinguish at least that many cases -- an
information argument.

TEST THE INFORMATION SIDE, not by assertion: how many DISTINCT outputs must an instrument have?
If deciding the property for heights up to T requires separating N(T) ~ T log T / 2pi independent
binary facts, no fixed-size output suffices.

But the property is ONE bit. So the information argument does NOT forbid a bounded instrument --
it only forbids one that reconstructs the configuration. That is a real distinction and the
campaign has never drawn it.

MEASURE: is there a bounded-size functional whose SIGN decides the property on a family where the
campaign can enumerate both classes exhaustively? Small n, exhaustive over a grid.
"""
from mpmath import mp, mpf, mpc, matrix, nstr
import itertools, random
mp.dps=30
def sig_count(rts):
    n=len(rts)
    p=[sum(r**k for r in rts) for k in range(0,2*n)]
    M=matrix(n,n)
    for i in range(n):
        for j in range(n): M[i,j]=mp.re(p[i+j])
    ev=mp.eigsy(M,eigvals_only=True); tol=mpf(10)**-18
    pos=sum(1 for x in ev if x>tol); neg=sum(1 for x in ev if x<-tol)
    return (pos+neg-(pos-neg))//2
print("   ONE BIT out, many configurations in: can a FIXED-SIZE functional decide it?")
print("   exhaustive over a grid of 4-root configurations (2 real params, 1 possible pair)")
print("      case                          #cplx pairs   signature-count   agrees?")
ok=0; tot=0
random.seed(1)
cases=[]
for a in (mpf(1),mpf(2)):
    for b in (mpf(3),mpf(4)):
        cases.append(("4 real: %s %s"%(nstr(a,3),nstr(b,3)),[a,b,mpf(5),mpf(6)],0))
for im in ('0.1','1.0','3.0'):
    cases.append(("2 real + pair im=%s"%im,[mpf(1),mpf(2),mpc(5,mpf(im)),mpc(5,-mpf(im))],1))
for im in ('0.1','2.0'):
    cases.append(("2 pairs im=%s"%im,[mpc(2,mpf(im)),mpc(2,-mpf(im)),mpc(6,mpf(im)),mpc(6,-mpf(im))],2))
for tag,r,k in cases:
    g=sig_count(r); tot+=1
    if g==k: ok+=1
    print("      %-29s %-13d %-17d %s"%(tag,k,g,"yes" if g==k else "NO"),flush=True)
print("      agrees on %d of %d"%(ok,tot),flush=True)
print()
print("   READING: the instrument's OUTPUT is one integer regardless of configuration size --")
print("   so its output is bounded. What is unbounded is the PRECISION of its input, which is")
print("   a different claim from the one the campaign has been making.")
print()
print("DONE",flush=True)
