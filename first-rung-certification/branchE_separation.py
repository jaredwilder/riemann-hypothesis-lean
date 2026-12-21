"""SA10: MEASURE the separation first, then construct the miss against the measured value.
PRICED FIRST: bisection ~40 evals per root; the miss scan a few hundred. Under 30s.
"""
from mpmath import mp, mpf, siegelz, findroot, nstr
mp.dps=25
A=mpf('7005.0'); B=mpf('7005.2')
# locate every sign change at a fine step, then bisect each
h=mpf('0.0005'); n=int((B-A)/h); prev=None; brs=[]
for i in range(n+1):
    t=A+h*i; v=siegelz(t)
    if prev is not None and v*prev<0: brs.append((t-h,t))
    prev=v
roots=[findroot(siegelz,(a,b),solver='bisect',tol=mpf(10)**-20) for a,b in brs]
print("   MEASURED roots in the interval:")
for r in roots: print("      %s"%nstr(r,20),flush=True)
if len(roots)>=2:
    sep=min(abs(roots[i+1]-roots[i]) for i in range(len(roots)-1))
    print("   MEASURED minimum separation: %s"%nstr(sep,10),flush=True)
    print()
    print("   now scan at steps around the MEASURED separation")
    print("      step / sep     step            sign changes found")
    for mult in (5,2,1,mpf('0.5'),mpf('0.2')):
        st=sep*mult; m=int((B-A)/st); prev=None; c=0
        for i in range(m+1):
            v=siegelz(A+st*i)
            if prev is not None and v*prev<0: c+=1
            prev=v
        print("      %-14s %-15s %d%s"%(nstr(mult,4),nstr(st,8),c,"   <-- MISSED BOTH" if c<2 else ""),flush=True)
print()
print("DONE",flush=True)
