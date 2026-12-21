"""SA21: the fluctuating term is the item that stands between the epoch's result and the object.
STATE THE GAP EXACTLY, then measure what it costs.
The epoch's obstruction applies to a violation that preserves the count IN THE REGION READ.
For zeta, N(T) = smooth(T) + S(T). A violating quadruple at height t adds 4 where 2 stood: the
count rises by 2. For that to be invisible, S(T) must absorb 2.
SO THE QUESTION IS NOT whether S(T) is small -- it is whether S(T) can CHANGE BY 2 between the
two hypothetical worlds. Measure the empirical distribution of S(T): how often does it exceed 1?
If |S| never approaches 2 on a long range, a single quadruple is DETECTABLE by the smooth part
alone on that range. K811: T swept and printed. Truth: counts exact.
"""
from mpmath import mp, mpf, siegeltheta, zetazero, pi, nstr
mp.dps=20
def smooth(T): return siegeltheta(T)/pi + 1
G=[mp.im(zetazero(j)) for j in range(1,601)]
print("   S(T) sampled densely between consecutive zeros (midpoints), 600 zeros")
mx=mpf(0); over1=0; over15=0; n=0
vals=[]
for j in range(len(G)-1):
    T=(G[j]+G[j+1])/2
    N=j+1
    s=N-smooth(T)
    vals.append(s); n+=1
    if abs(s)>mx: mx=abs(s); Tmx=T
    if abs(s)>1: over1+=1
    if abs(s)>mpf('1.5'): over15+=1
print("      samples                : %d"%n,flush=True)
print("      max |S(T)|             : %s   at T = %s"%(nstr(mx,8),nstr(Tmx,8)),flush=True)
print("      |S| > 1                : %d  (%.2f%%)"%(over1,100.0*over1/n),flush=True)
print("      |S| > 1.5              : %d  (%.2f%%)"%(over15,100.0*over15/n),flush=True)
print("      highest zero used      : %s"%nstr(G[-1],10),flush=True)
print()
print("   THE GAP, EXACTLY: a single violating quadruple raises the regional count by 2.")
print("   For the smooth part alone to miss it, S would have to differ by 2 between worlds.")
print("   max |S| here = %s, so on THIS range a single quadruple is NOT absorbable."%nstr(mx,6))
print("   S(T) is unbounded in the limit, so this is a statement about the tested range only.")
print()
print("DONE",flush=True)
