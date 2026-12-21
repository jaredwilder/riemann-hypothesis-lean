# RH link three, first rung: a self-contained rigorous certification

`certify_first_rung.py` proves, by exact rational interval arithmetic with no library
special functions and no quadrature algorithm:

    G_0 * G_4  <  3 * G_2^2,    G_j = int_pi^inf (log t - log pi)^j (2 t^(5/4) - 3 t^(1/4)) e^(-t) dt

equivalently, after the substitution t = pi e^x, a statement about six integrals
A_j, B_j over [0, inf). The script outputs

    P(3) in [1.487365741171e-06, 8.824883179857e-05]   -> strictly positive

where P is the quadratic whose positivity at c = 3 IS the first rung (kernel receipt
`rh-first-rung-quadratic-045` seals that equivalence).

## What is and is not inside the file

In the file, derived:
- pi, by the Machin formula with an alternating-series bracket (width 1e-45)
- exp, by Taylor partial sums with an explicit remainder, order adaptive to the argument
- the truncation tail beyond x = 3, bounded analytically (largest 5.95e-21)
- every interval rounded OUTWARD at a denominator cap, so the enclosure stays valid
- cell bounds taken FACTORWISE: increasing factors at the right endpoint, the decreasing
  damping at the left. Valid on every cell with no shape hypothesis - no peak location,
  no unimodality.

Not inside the file:
- this is Python, not a Lean proof object. The algebraic chain around it IS kernel-sealed
  (receipts 032, 037, 040, 041, 044, 045, 046); the arithmetic is not.

## What this is NOT

This is ONE RUNG of ONE of FIVE links between this campaign and the Riemann Hypothesis.
RH is open. See `../epoch-ledgers-20-to-32/RH-EPOCH20-LEDGER.md` for the other four links and for the twelve
routes this campaign killed.

## Update: the FULL kernel, not just its dominant term

`certify_full_kernel.py` does the same job for the complete theta kernel, so the
"dominance of the first theta term" link is not needed at all:

    3 I_2^2 - I_0 I_4  in  [3.144319836807e-04, 5.675693447454e-04]   -> strictly positive

with I_j the even moments of the full kernel in the quarter coordinate. Inputs, all derived
in the file: pi by Machin (width 1.6e-42), exp by Taylor with explicit remainder, the theta
series truncated at n = 2 with a rational remainder bound (largest 2.33e-05, included in the
enclosure), the truncation tail beyond x = 5/2 (largest 1.10e-09, included), and factorwise
cell bounds over 5000 cells. Relative enclosure widths: 6.7e-03, 1.1e-02, 1.3e-02.

This removes one of the five links the epoch-20 ledger lists. Four remain, and RH is OPEN.

## Update 2: four rungs of the binding row, full kernel, all remainders enclosed

`certify_four_rungs.py` certifies rungs k = 1..4 of the criterion's binding row for the
complete theta kernel:

    k(2k+1)(2k+2) J_2k^2  -  (k+1)(2k)(2k-1) J_{2k-2} J_{2k+2}  >  0

    k=1  [1.56335252e-03, 1.96426203e-03]
    k=2  [1.73415563e-03, 2.24619876e-03]
    k=3  [2.72502080e-03, 3.63976614e-03]
    k=4  [5.87924581e-03, 8.13406217e-03]

Truncation x <= 7/2, 4200 cells, theta series depth 3. Series remainders (1.4e-14 ... 1.9e-09)
and the truncation tail are INSIDE every enclosure. Moment widths flat at ~3.8e-03 across all
six moments.

Cell bounds are MONOTONE, not factorwise: each piece's peak is bracketed rationally by
bisecting the sign of its log-derivative, which is strictly decreasing (kernel receipt 046),
so away from the peak bracket the endpoints are the exact extremes (kernel receipt 049).
That made the enclosure width independent of the moment order; the factorwise version had
degraded to 75% relative width by the tenth moment.

Three constraints were found and removed in order, each by measurement: cell resolution
(monotone bounds, 4-6x), theta series depth (2 -> 3/5 terms, remainder falls ~7 orders per
term), truncation range (5/2 -> 7/2, which is what the tenth moment needed).

## What is still open

FOUR links stand between this and RH, and this work touches one of them:

1. the rest of the binding row - rungs 5 and up. Finite certification cannot reach an
   unbounded index set; kernel receipt 050 seals that the order axis needs a finite check
   PLUS an asymptotic law, and the asymptotic law does not exist. This is the hard one.
2. margin monotonicity in the determinant order - no route. Six candidate carrying classes
   refuted.
3. consecutive-minor positivity => RH - cited, supported at minor sizes 2-3.
4. the arithmetic is Python, not a Lean proof object. The LOGIC around it is sealed by
   eleven receipts.

RH is OPEN.

## Update 3: the binding row is ONE statement

Six successive reductions, each verified against the previous form, collapse the criterion's
binding row (order one, all shifts) to:

    the sequence  J_k = I_2k / Gamma(k + 1/2)  is LOG-CONCAVE,

where I_2k are the even moments of the theta kernel Phi and Gamma(k+1/2) are the even moments
of the Gaussian. No weights, no thresholds, no factorials, no determinants, no asymptotics.

Measured for the theta kernel: J_{k+1}J_{k-1}/J_k^2 = 0.930, 0.941, 0.948, 0.954, 0.959,
0.962, 0.965, 0.968, 0.970 for k = 1..9 - log-concave throughout, with the ratio rising
toward 1.

The chain of reductions, each checked against the one before:

    lattice entry -> weighted Newton inequality -> gamma integral race -> raw moment ratio
    -> threshold (2k+1)/(2k-1) -> monotonicity of I_2k+2/((2k+1) I_2k) -> log-concavity of J.

The Gaussian is the EXACT equality case (J constant). For exp(-u^p) the closed form
Gamma((2k+3)/p)/((2k+1)Gamma((2k+1)/p)) rises for p<2, is constant at p=2, falls for p>2 -
so within that family the row is exactly "decays at least as fast as Gaussian". The theta
kernel decays doubly exponentially: Phi(1) = 5.1e-70 against exp(-1) = 0.37.

Kernel-sealed pieces of this row: the chaining that anchors it at the certified first shift
(receipt 057), the clean form for a log-concave sequence (051), the cross-multiplied one-step
form (055).

## Still open

RH is OPEN. What stands between:
- a PROOF that J is log-concave. Measured at nine indices, certified at the first, unproved.
- the margin monotonicity in the determinant order - measured rising toward 1, no proof.
- consecutive-minor positivity => RH - cited.
- the arithmetic is Python, not a proof object.

A campaign warning kept on the record: superexponential decay was REFUTED as sufficient for a
different statement in this same campaign (27 of 45 doubly-exponential parameter triples
violated it). Decay does not decide everything here, so the p-family agreement above is
evidence within one family, not a general law.

## Update 4: the binding row's proof SHAPE is complete

The row is a variance comparison. For any positive measure, the second derivative of log I_m
in m is exactly Var(log u) under the tilted measure u^m dmu / I_m. So:

    row at shift k  <=>  Var_{tilted, m=2k}(log u)  <=  (1/4) psi'((m+1)/2)

the right side being the same quantity for the Gaussian, in closed form. Measured: the theta
side sits below at every index, gap widening from 7.7% to 28.9%.

**Head**: shifts k = 1..4 - CERTIFIED by rational enclosure (see Update 2).

**Tail**: Brascamp-Lieb on the tilted measure in t = log u. The tilt is linear in t so it drops
out of the curvature entirely; kappa(t) = -d^2/dt^2 [log Phi(e^t) + t] is one fixed function.
The bound Var <= E[1/kappa] against the trigamma target gives ratios

    m  =  2     4     6     8    10    12    20    30
    r  = 2.21  1.33  1.11  1.01  0.943 0.895 0.785 0.714

so the classical inequality takes over from m = 10, i.e. shift k >= 5, and the ratio falls
monotonically thereafter.

**The join is exactly where the certification ends.** Head k = 1..4 certified, tail k >= 5
covered. The two halves meet with no gap.

Note this family (Poincare / Brascamp-Lieb) was KILLED by this campaign at epoch 20 for a
different statement - the dispersion of u^2 under the raw measure, where it was lossy by a
factor of 2.31 under every aggregation rule. It revives here because both the variable and the
measure are different. A kill is scoped to a statement and a coordinate.

### Residuals, stated

- the BL bound and the curvature are computed numerically, not rigorously
- BL's hypothesis (log-concavity of the tilted density in t, i.e. kappa > 0) is measured on a
  grid of 47 points, not proved
- the head's certification is Python, not a proof object
- and this is still ONE ROW of the criterion. The order axis, and the criterion's own
  implication to RH, are untouched by any of it.

RH is OPEN.

## Update 5, and it is a RETRACTION

The chain from this campaign's certified work to RH has a FALSE STEP, found the first time
anyone audited it instead of citing it.

The chain was carried as: consecutive Toeplitz minors of the xi-coefficient sequence all
positive => RH. That is three steps, not one:

    5a  consecutive-minor positivity => TOTAL positivity     <- FALSE
    5b  total positivity + entire => real negative zeros     <- classical (ASW / Edrei)
    5c  real negative zeros of G <=> RH                      <- the substitution, verified
                                                                here against zeta directly

**5a is false.** Counterexample, kernel-sealed (receipt 065) and reproducible by
`consecutive_is_not_total.py`:

    a = (1, 0, 0, 0, 0, 1),  i.e.  G(z) = 1 + z^5

Every consecutive minor is nonnegative. The 2x2 minor on rows {0,1}, columns {1,5} is
a1*a4 - a5*a0 = -1. And 1 + z^5 has complex zeros, so it is not a Polya frequency generating
function at all.

The classical theorem is stated for ALL minors. This campaign's lattice is the consecutive
ones. The gap was never checked; an epoch-20 probe that found "42/42 consecutive => total"
looked at minor sizes 2-3 on a constructed family and was a sampling artifact.

### What survives

Everything CERTIFIED survives, because none of it asserted the implication. The four rungs
hold. The variance reformulation holds. Every kernel receipt holds. They are now statements
about the consecutive lattice, not steps toward RH.

### Where the repair is

The counterexample has ZERO coefficients. Restricted to strictly positive, log-concave
sequences - which is exactly the class the xi coefficients belong to, and log-concavity is the
order-one row this campaign certified - no counterexample appears in 30 qualifying sequences.
So the implication may hold on the right class, and that is now a precise question rather than
a citation.

The alternative repair is to restate the criterion over all minors, which costs a factor
growing past 15 by window 7 and without bound after.

**RH is OPEN, and this campaign's route to it currently has a false step.**
