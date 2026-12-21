"""BN195: the OTHER half of the ratio. The fourth moment's SIGNAL grows like 24 d^2 t^2.
What absorbs it? For a real region read, the absorbing quantity is the uncertainty in the fourth
moment of the true zero set -- i.e. how much the fourth moment can move while the count stays
pinned. The count-preserving adversary moves the fourth moment by exactly the signal; the
question is whether the fourth moment of the true set is KNOWN to comparable precision.
MEASURE: compute sum over zeros up to T of rho^4 for the real zeta zeros, and compare its SIZE
to the signal 24 d^2 t^2 at the top of the range. The RATIO signal/total is the real figure.
"""
from mpmath import mp, mpf, mpc, zetazero, nstr
mp.dps=25
half=mpf(1)/2
print("   fourth moment of the true zero set vs the signal a violation injects")
print("      T       #zeros   |sum rho^4|            signal 24 d^2 T^2 (d=0.1)   ratio signal/total")
G=[]
j=1
for T in (100,300,600,900):
    while True:
        g=mp.im(zetazero(j))
        if g>=T: break
        G.append(mpc(half,g)); G.append(mpc(half,-g)); j+=1
    tot=sum(z**4 for z in G)
    sig=24*mpf('0.01')*mpf(T)**2
    print("      %-7d %-8d %-22s %-27s %s"%(T,len(G),nstr(abs(tot),10),nstr(sig,10),nstr(sig/abs(tot),8)),flush=True)
print()
print("   READING: a ratio that GROWS with T means the violation becomes relatively louder and")
print("   the fourth moment is the instrument that improves with height; a ratio that SHRINKS")
print("   means the true set's own fourth moment drowns it and height does not help.")
print()
print("DONE",flush=True)
