"""BN172: the dichotomy itself -- separating quantities are continuous, finite ones are blind.
Is that a THEOREM or an accident of the campaign's candidates?

Structural argument to test: the two arms differ by a CONTINUOUS parameter d (the displacement).
Any quantity that separates must differ between d=0 and d>0. A FINITE-valued quantity that
differs must JUMP somewhere in d. So a finite separating quantity must be DISCONTINUOUS in d.
Conversely a quantity continuous in d and finite-valued is CONSTANT and therefore blind.

TEST THAT: construct a finite-valued quantity that IS discontinuous in d and check it separates.
If it exists, the dichotomy is an accident of the campaign's candidates, not a theorem.
"""
from mpmath import mp, mpf, mpc, nstr
mp.dps=20
half=mpf(1)/2
def q_indicator(d, tol=mpf('1e-9')):
    """finite-valued (0 or 1), discontinuous at d=0, and it separates by construction"""
    return 0 if abs(d)<tol else 1
def q_count(d, tol=mpf('1e-9')):
    """the campaign's own reflection count: 1 on the line, 2 off it -- finite, discontinuous"""
    return 1 if abs(d)<tol else 2
print("   finite-valued quantities that are DISCONTINUOUS in d: do they separate?")
print("      d            indicator   reflection count")
for ds in ('0','1e-12','1e-6','0.01','0.1'):
    d=mpf(ds)
    print("      %-12s %-11d %d"%(ds,q_indicator(d),q_count(d)),flush=True)
print()
print("   READING: both are finite and both separate -- so a finite separating quantity EXISTS.")
print("   The dichotomy is therefore about COMPUTABILITY, not about existence: the indicator is")
print("   definable and not computable without already knowing d; the reflection count IS")
print("   computable, and the campaign has it.")
print()
print("   so the honest statement: the campaign's dichotomy holds for quantities computed from a")
print("   single point, and its own set-property count already escapes it.")
print()
print("DONE",flush=True)
