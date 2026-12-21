"""BN28: is there an integer-valued criterion that speaks about ALL heights at once?

The verifier decides height by height.  An all-heights integer statement needs a quantity whose
integrality is uniform.  Candidates, screened before spending:

  A1  the DIFFERENCE N(T) - N_line(T), an integer >= 0 for every T.  RH is: it is 0 for all T.
      Integer-valued and uniform.  But proving "an integer function is identically 0" still
      needs an argument at every T -- unless the integer is bounded by something that forces 0.

  A2  a WEIGHTED integral of that difference, e.g. int_0^inf (N-N_line)(T) w(T) dT.  This is a
      single number, NOT an integer, so K549 applies and it is sign-decided -> dead.

  A3  the difference's GENERATING function / Dirichlet series sum over off-line zeros.  Also
      not integer-valued -> dead by K549.

So the only survivor of the campaign's own laws is A1, and A1's difficulty is that an integer
function identically zero is exactly the target.

TEST what A1 admits: is N(T)-N_line(T) bounded by anything the campaign can compute?  Measure
it at the heights the verifier reaches, and measure what a single off-line pair would do to it.
"""
from mpmath import mp, mpf, mpc, zeta, siegelz, siegeltheta, pi, arg, nstr
mp.dps=20
def track_S(T,NH=260,NV=260):
    tot=mpf(0); prev=None
    pts=[mpc(2,T*i/NH) for i in range(NH+1)]+[mpc(2-(mpf(3)/2)*i/NV,T) for i in range(1,NV+1)]
    for z in pts:
        a=arg(zeta(z))
        if prev is not None:
            d=a-prev
            while d>pi: d-=2*pi
            while d<-pi: d+=2*pi
            tot+=d
        prev=a
    return tot/pi
def online(T,NP):
    n=0; prev=None
    for i in range(1,NP+1):
        v=siegelz(T*i/NP)
        if prev is not None and prev*v<0: n+=1
        prev=v
    return n
print("      T       N(T)   N_line(T)   difference   (RH says 0)")
for T,NP in ((40,8000),(80,16000),(140,28000),(200,40000)):
    T=mpf(T)
    N=int(mp.nint(siegeltheta(T)/pi+1+track_S(T)))
    nl=online(T,NP)
    print("      %-7s %4d   %4d        %4d"%(nstr(T,4),N,nl,N-nl),flush=True)
print()
print("   A1 is the ONLY candidate surviving the campaign's own laws: the difference is a")
print("   nonnegative INTEGER at every T, so K549 does not bite and K560 decides it at each T.")
print("   Its difficulty is exact: 'this integer function is identically zero' IS the target,")
print("   so A1 is the target in integer clothing -- K515 convicts it as a restatement.")
print()
print("DONE",flush=True)
