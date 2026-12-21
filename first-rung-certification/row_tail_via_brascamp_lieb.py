"""K296's falsifier: Brascamp-Lieb on the TILTED measure in the LOGARITHMIC variable.

Work in t = log u.  The tilted density is
   p_m(t)  proportional to  exp(m t) Phi(e^t) e^t  =  exp((m+1) t) Phi(e^t).
Its log is  V_m(t) = (m+1) t + log Phi(e^t), and Brascamp-Lieb gives, for f(t) = t,
   Var_{p_m}(t)  <=  E[ 1 / (-V_m'') ] .
Note -V_m'' = -(d^2/dt^2) log Phi(e^t) is INDEPENDENT of m -- the tilt is linear in t and drops
out of the second derivative.  So the bound is one fixed function's harmonic-type average.

Compare that bound with the trigamma target (1/4)psi'((m+1)/2).
"""
from mpmath import mp, mpf, exp, pi, quad, log, psi, diff, nstr

mp.dps = 30


def Phi(u):
    s = mpf(0)
    for n in range(1, 14):
        n = mpf(n)
        s += (2 * pi ** 2 * n ** 4 * exp(mpf(9) * u) - 3 * pi * n ** 2 * exp(mpf(5) * u)) * \
             exp(-pi * n ** 2 * exp(4 * u))
    return s


def W(t):
    return log(Phi(exp(t))) + t          # log of Phi(e^t) e^t


def kappa(t):
    return -diff(W, t, 2)                # curvature, independent of m


print("   curvature -d^2/dt^2 [log Phi(e^t) + t]  (independent of the tilt):")
for tv in ('-2.0', '-1.0', '-0.5', '0.0', '0.5', '1.0'):
    t = mpf(tv)
    print("      t=%-6s  kappa = %s" % (tv, nstr(kappa(t), 12)), flush=True)

print()
print("   Brascamp-Lieb bound  E_{p_m}[1/kappa]  vs the trigamma target (1/4)psi'((m+1)/2)")
print("        m     BL bound E[1/kappa]      target               ratio    verdict")
LO, HI = mpf(-6), mpf(2)
for m in (2, 4, 8, 12, 20):
    dens = lambda t, m=m: exp((m + 1) * t) * Phi(exp(t))
    Z = quad(dens, [LO, -1, HI], maxdegree=10)
    bl = quad(lambda t: dens(t) / kappa(t), [LO, -1, HI], maxdegree=10) / Z
    tgt = psi(1, (mpf(m) + 1) / 2) / 4
    print("      %4d   %-22s %-20s %-8s %s"
          % (m, nstr(bl, 12), nstr(tgt, 12), nstr(bl / tgt, 6),
             "USABLE" if bl <= tgt else "too lossy"), flush=True)

print()
print("   READING: if the BL bound is below the trigamma target the binding row follows from a")
print("   classical inequality applied to the tilted measure -- the family the campaign killed")
print("   at epoch 20 for a different statement.")
print()
print("DONE", flush=True)
