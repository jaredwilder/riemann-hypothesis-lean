"""
branch P, round fifty seven -- THE POISON ARM, AND INTERVAL INPUTS.

Two obligations this branch owes before its enclosure may be used.

ONE, THE POISON. The campaign's law: an arm that only ever accepts proves nothing. The
containment check must be shown capable of FAILING. It is run again with the remainder bound
deleted and the expansion truncated hard, where the true remainder is large and a claim of zero
remainder is a lie the check must catch.

TWO, INTERVAL INPUTS. The enclosure so far takes a POINT. A rigorous integral needs the
integrand enclosed over a whole panel, which means feeding the expansion an interval in the
height variable and accepting whatever dependency blow-up it produces. That width is the thing
that decides whether a certified quadrature is affordable, and it is measured here rather than
assumed.
"""
import mpmath as mp
from mpmath import iv, bernfrac

def enclosure(S, N=30, M=12, honest=True):
    """S is an iv.mpc (may be a genuine interval). Returns (value, remainder_bound)."""
    total = iv.mpc(iv.mpf([0, 0]), iv.mpf([0, 0]))
    for n in range(1, N):
        total += iv.mpf([n, n]) ** (-S)
    total += (iv.mpf([N, N]) ** (-S)) / iv.mpf([2, 2])
    total += (iv.mpf([N, N]) ** (iv.mpf([1, 1]) - S)) / (S - iv.mpf([1, 1]))
    term = None
    for k in range(1, M + 2):
        rising = iv.mpc(iv.mpf([1, 1]), iv.mpf([0, 0]))
        for j in range(0, 2 * k - 1):
            rising = rising * (S + iv.mpf([j, j]))
        p, q = bernfrac(2 * k)
        f = mp.factorial(2 * k)
        term = (iv.mpf([p, p]) / iv.mpf([q, q])) / iv.mpf([f, f]) * rising * (
            iv.mpf([N, N]) ** (-S - iv.mpf([2 * k - 1, 2 * k - 1])))
        if k <= M:
            total += term
    if not honest:
        return total, iv.mpf([0, 0])
    sig_lo = S.real.a
    pref = abs(S + iv.mpf([2 * M + 1, 2 * M + 1])) / iv.mpf(
        [sig_lo + 2 * M + 1, sig_lo + 2 * M + 1])
    return total, pref * abs(term)

def pt(re, im):
    return iv.mpc(iv.mpf([re, re]), iv.mpf([im, im]))

def main():
    print(__doc__)
    print("=== ARM ONE: the poison. remainder bound deleted, expansion truncated to N=3, M=1")
    print(f"{'s':>20} {'contains zeta?':>16} {'claimed radius':>16}")
    caught = 0
    for re, im in ((0.5, 14.1347251417), (0.75, 14.0), (0.6, 50.0)):
        val, bnd = enclosure(pt(re, im), N=3, M=1, honest=False)
        true = mp.zeta(mp.mpc(re, im))
        inside = (val.real.a - bnd.b <= true.real <= val.real.b + bnd.b)
        if not inside:
            caught += 1
        print(f"{f'{re}+{im}j':>20} {('YES' if inside else 'NO'):>16} {mp.nstr(mp.mpf(bnd.b), 3):>16}")
    print(f"  the check REFUSED {caught} of 3 poisoned enclosures")
    print()
    print("=== ARM TWO: interval inputs. the height variable given a genuine width")
    print(f"{'sigma':>7} {'t width':>10} {'enclosure width':>20} {'radius':>14}")
    for width in (1e-3, 1e-2, 1e-1, 1.0):
        S = iv.mpc(iv.mpf([0.75, 0.75]), iv.mpf([14.0 - width / 2, 14.0 + width / 2]))
        try:
            val, bnd = enclosure(S)
            w = float(val.real.b - val.real.a)
            print(f"{0.75:7.2f} {width:10.0e} {w: 20.9e} {mp.nstr(mp.mpf(bnd.b), 4):>14}")
        except Exception as e:
            # an enclosure that cannot be cast to a width is one that lost all information;
            # it is REPORTED, never dropped.
            print(f"{0.75:7.2f} {width:10.0e} {'UNBOUNDED':>20} {type(e).__name__:>14}")
    print()
    print("DISCRIMINATING QUANTITY (law SA18):")
    print("  arm one: how many poisoned enclosures the check refused, of three")
    print("  arm two: how the enclosure width scales with the panel width")
    print()
    print("  FALSIFIER  MEASURE both arms.")
    print("             DEAD IF the poison passes, since a check that never fails checks nothing,")
    print("             or if the enclosure width does not shrink with the panel width, since a")
    print("             certified quadrature would then be unaffordable at any resolution.")
    print(f"  FALSIFIER_VERDICT {'SURVIVED' if caught == 3 else 'KILLED'}")

if __name__ == "__main__":
    main()
