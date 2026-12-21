"""BN150: ASK the question, for the first time. Does the zero family admit a finite invariant?

The quotient escape needs a map from the infinite zero family onto FINITELY many classes such
that the property is decidable per class. SCREEN candidates symbolically (SA15), CONTROL both
arms (each candidate must (a) have finitely many classes and (b) separate on-line from off-line).
"""
from mpmath import mp, mpf, mpc, nstr
mp.dps=25
half=mpf(1)/2
on  = [mpc(half,mpf(g)) for g in ('14.134725','21.02204','25.010858','30.424876')]
off = [mpc(half+mpf('0.01'),mpf('14.134725')), mpc(half-mpf('0.01'),mpf('14.134725'))]
cands = []
def cls_realpart(z): return "on" if mp.re(z)==half else "off"
def cls_sign_imag(z): return "pos" if mp.im(z)>0 else "neg"
def cls_parity_floor(z): return int(mp.floor(mp.im(z)))%2
def cls_functional_pair(z): return "self" if mp.re(z)==half else "paired"
cands=[("real part == 1/2",cls_realpart),
       ("sign of imag part",cls_sign_imag),
       ("parity of floor(imag)",cls_parity_floor),
       ("fixed by functional eq",cls_functional_pair)]
print("   candidate finite invariants on the zero family; BOTH arms controlled")
print("      invariant                  #classes on 4 on-line   separates off-line?   presupposes target?")
for nm,f in cands:
    cl_on = sorted({str(f(z)) for z in on})
    cl_off= sorted({str(f(z)) for z in off})
    sep = not (set(cl_off) <= set(cl_on))
    pres = nm in ("real part == 1/2","fixed by functional eq")
    print("      %-26s %-20s %-21s %s"%(nm,"%d %s"%(len(cl_on),cl_on),"YES" if sep else "no","YES" if pres else "no"),flush=True)
print()
print("   READING: an invariant that separates ONLY by reading the real part presupposes the")
print("   target; one that does not read it fails to separate. That is the question, asked.")
print()
print("DONE",flush=True)
