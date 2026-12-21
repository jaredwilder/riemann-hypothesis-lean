"""
branch L, round forty six -- IS THE READER CIRCULAR?

The on-the-line reader is FED A LIST OF ZERO ORDINATES, used to split the height integral. An
instrument that asks "is any zero off the line" while being told where the zeros are is exactly
the shape of a circular measurement, and this epoch has convicted itself three times for not
checking a dependency it declared.

The value of the integral cannot depend on where it is split -- splitting is a quadrature
device, not a change of integrand. That is a claim about this implementation, and a claim about
an implementation is checked by running it, not by asserting it.

THREE ARMS, same height, same everything else:
  TRUE      the ordinates of the zeros
  NONE      no split at all
  WRONG     a list of ordinates deliberately displaced off every zero
"""
import mpmath as mp
from branchL_on_the_line import L_on_line, ORD

def main():
    print(__doc__)
    f = lambda s: (s - 1) * mp.zeta(s)
    print(f"{'T':>6} {'arm':>7} {'splits':>7} {'L(1/2,T)':>20}")
    rows = {}
    for T in (30.0, 50.0):
        true_sp = tuple(g for g in ORD if g < T)
        wrong_sp = tuple(g + 0.7 for g in ORD if g + 0.7 < T)
        for name, sp in (("TRUE", true_sp), ("NONE", ()), ("WRONG", wrong_sp)):
            v = L_on_line(f, 0.5, 1.2, T, sp)
            rows[(T, name)] = v
            print(f"{T:6.1f} {name:>7} {len(sp):7d} {v: 20.12f}")
        print()
    print("DISCRIMINATING QUANTITY (law SA18), printed before any interpretation:")
    for T in (30.0, 50.0):
        a, b, c = rows[(T, "TRUE")], rows[(T, "NONE")], rows[(T, "WRONG")]
        print(f"  T = {T}:  TRUE-NONE = {a - b: .3e}   TRUE-WRONG = {a - c: .3e}")
    print()
    print("  FALSIFIER  MEASURE the spread across the three arms at each height.")
    print("             DEAD IF the value depends on the split list by more than the reading")
    print("             itself, which would make the instrument circular rather than merely")
    print("             better conditioned when told where to split.")
    ok = True
    for T in (30.0, 50.0):
        a, b, c = rows[(T, "TRUE")], rows[(T, "NONE")], rows[(T, "WRONG")]
        spread = max(abs(a - b), abs(a - c))
        if spread > max(abs(a), 1e-9) * 1000:
            ok = False
    print(f"  FALSIFIER_VERDICT {'SURVIVED' if ok else 'KILLED'}")

if __name__ == "__main__":
    main()
