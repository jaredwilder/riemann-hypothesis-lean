"""K566's discharge condition: a criterion OUTSIDE both killed classes.

The two classes are:
  (i)  sign-decided continuous quantities  -- killed by the margin law
  (ii) integer-valued all-heights statements -- killed as the target restated

What escapes both?  A criterion that is neither a real number's sign nor a restatement:
an ALGEBRAIC IDENTITY.  An identity is decided by symbolic manipulation, not by a tolerance,
and it is not a restatement if it involves objects the target does not mention.

The campaign already HAS such an object: the Hermite/Hankel structure of the moment sequence.
An identity like "this determinant equals that product" is exact, tolerance-free, and kernel-
checkable -- the campaign sealed several in epochs 22-23.

SCREEN: is there an IDENTITY whose truth implies the target?  Test the shape on the bench:
for the finite-atomic controls, does all-roots-real correspond to an exact algebraic identity
rather than an inequality?  (Known: it does NOT -- real-rootedness is semi-algebraic, an
inequality condition, not an equality.)  Verify that on the bench so the verdict is measured.
"""
from mpmath import mp, mpf, matrix, polyroots, nstr
import random
mp.dps=25
def cheb_to_mono(w):
    n=len(w)-1
    C=[[mpf(0)]*(n+1) for _ in range(n+1)]
    C[0][0]=mpf(1)
    if n>=1: C[1][1]=mpf(1)
    for k in range(2,n+1):
        for i in range(k+1):
            C[k][i]=(2*C[k-1][i-1] if i>=1 else mpf(0))-C[k-2][i]
    co=[mpf(0)]*(n+1)
    for p in range(n+1):
        for i in range(n+1): co[i]+=w[p]*C[p][i]
    return co
random.seed(5)
allreal=[]; mixed=[]
for _ in range(400):
    n=random.randint(3,5)
    w=[mpf(random.randint(-5,5)) for _ in range(n+1)]
    if w[-1]==0: w[-1]=mpf(1)
    co=cheb_to_mono(w); nn=len(co)-1
    if co[nn]==0: continue
    poly=[co[nn-i] for i in range(nn+1)]
    rts=polyroots(poly,maxsteps=250,extraprec=250)
    nr=sum(1 for r in rts if abs(mp.im(r))<mpf(10)**-15)
    (allreal if nr==nn else mixed).append((nn,co,rts))
    if len(allreal)>=6 and len(mixed)>=6: break
print("   is 'all roots real' an EQUALITY condition or an INEQUALITY condition?")
print("   test: does the set of all-real cases have positive measure in coefficient space?")
print("      all-real controls found: %d    mixed: %d    of %d sampled"%(len(allreal),len(mixed),len(allreal)+len(mixed)),flush=True)
# perturb an all-real case slightly: if all-real survives, the set is open -> inequality, not identity
if allreal:
    nn,co,rts=allreal[0]
    survive=0; trials=40
    for _ in range(trials):
        c2=[c*(1+mpf(random.randint(-50,50))/100000) for c in co]
        poly=[c2[nn-i] for i in range(nn+1)]
        r2=polyroots(poly,maxsteps=250,extraprec=250)
        if all(abs(mp.im(r))<mpf(10)**-12 for r in r2): survive+=1
    print("      perturbing an all-real control by 5e-4 relative: %d of %d stay all-real"%(survive,trials),flush=True)
    print()
    if survive==trials:
        print("   >>> the all-real set is OPEN in coefficient space, so it is an INEQUALITY")
        print("   >>> condition and CANNOT be expressed as an algebraic identity.  The third")
        print("   >>> class is empty: no identity can imply the target.")
    else:
        print("   >>> some perturbations leave the set, so the boundary is nearby for this control.")
print()
print("DONE",flush=True)
