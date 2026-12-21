# RH epoch 24 ledger — branch B

Rounds 1-5 (absolute MSL rounds 648-652). Branch B, the arithmetic lane, entered for the first
time in the campaign after epoch 23's final round screened it and found it the only one of three
lanes passing all three of that epoch's kernel-sealed evidence laws.

## Why this lane

- **Sufficiency (K443):** its criterion is equivalent to RH by construction, not merely necessary
  — unlike branch C, which died of exactly that.
- **Non-tautology (K515):** the equivalence *transports* the question from analysis into
  arithmetic rather than restating it.
- **Informativeness (K526):** its quantity is computed exactly from primes, with no approximant
  anywhere, so a test constant across approximants cannot arise.

## The two-sided instrument

`branchB_zero_count_envelope.py`. The explicit formula gives two independently computed sides:
`psi(x) - x` from every prime power below x, and the zero sum from tabulated ordinates. No
previous lane in this campaign had a cross-check — both had one computed side and a conjecture
on the other.

**The residual oscillates.** At x=1000 it reads 3.13 / 2.42 / 2.71 / 0.92 across N = 25/50/100/200
zeros; at x=10000, 2.19 / 9.85 / 5.70 / 7.50. Non-monotone at every height. One row
(x=3000, N=200) reads 0.0136 — two orders below its neighbours by chance cancellation, and it is
the most dangerous row in the table, not the best. Accuracy is therefore the envelope *maximum*,
never a single row. Kernel-sealed: `rh-envelope-not-pointwise-092`.

The envelope scales as `sqrt(x)/gamma_N` to within a factor of three across two orders of
magnitude in x, so a run can be sized in advance.

## The result: six zeta zeros recovered from the primes alone

`branchB_spectrum_from_primes.py` / `.out.txt`. The periodogram of `(psi(x)-x)/sqrt(x)` in
`u = log x`, computed from every prime below 300,000 — **no analytic input whatsoever** — with
local maxima at a declared separation of 1.0:

    known ordinate    peak found    |diff|
    14.1347           14.125        0.010
    21.0220           21.025        0.003
    25.0109           25.075        0.064
    30.4249           30.475        0.050
    32.9351           33.025        0.090
    37.5862           37.600        0.014

The six strongest local maxima are exactly the first six zeta ordinates, in order of power.
Frequency grid spacing 0.025, so every difference above is within a few grid steps.

This is the first time in twenty-four epochs that an arithmetic computation in this campaign has
produced an analytic object.

**It proves nothing about RH.** Recovering ordinates confirms the explicit formula works and the
instrument is sound. A spectral *route* would need a completeness statement — that the spectrum
contains only frequencies matching zeros on the line — which has not been screened and may not be
testable at reachable heights.

## Self-audit

SA9: the first spectral run ranked frequencies globally and printed a top-8 that was one peak
resampled eight times; its five comparison rows for the later ordinates compared them all to the
same peak and were withdrawn. The remedy — local maxima with a declared separation — is what
produced the table above.

## The amplitude law, also from the primes alone

`branchB_amplitude_law.py` / `.out.txt`. The explicit formula predicts peak power times |rho|^2
is constant. Measured across the first eight ordinates, with |rho|^2 ranging ninefold from 200
to 1877, the product holds between 0.814 and 1.213 — a spread of 1.49. So the campaign has
recovered from arithmetic data, with no analytic input, both the positions of the first zeros
and the law governing their amplitudes.

## Why all three lanes failed the same way — and it is forced

`margin_blindness_is_forced.py` / `.out.txt`. On the verified bench (exact root classification),
take a family whose roots leave the real band continuously. The sufficient criterion's least
Hermite minor passes **smoothly through zero** at the crossing:

    t          0.90     0.99     0.999    1.0      1.001    1.01     1.10
    min minor  0.0095   9.95e-5  9.995e-7 0.0      -0.004   -0.04    -0.4
    real roots 4        4        4        4        0        0        0

The signal is continuous and vanishes to first order exactly where the property changes, while
the root count jumps. So the criterion's sign is decidable only with precision exceeding the
object's distance from the boundary.

Kernel-sealed as a theorem (`rh-margin-undecidable-093`): when a computed value sits within its
own tolerance of zero, **both** sign verdicts are realizable by admissible true values — the
computation decides nothing whatever it prints.

Together these close **computational decision** of the target as a family, not one route at a
time. They say nothing about whether RH is true, and nothing about non-computational routes.

Screened and consistent with this:
- Off-line-zero visibility (branch B): separates only above real part ~0.55. At 0.52 the
  distinguishing growth over four orders of magnitude in x is 1.287, against a control at 1/2.
- The contradiction bridge: an off-line zero at 0.55 would add growth x^0.05 — a factor of 1.88
  across the accessible range, while the observed normalized error swings from 0.105 to 0.619
  with a running maximum flat at 0.70487. The growth signature is smaller than the observable's
  own oscillation.

## The honest capability statement

This campaign can **measure** this object well — six zero positions and the amplitude law, both
out of the primes — and it **cannot adjudicate** it. The boundary between those is now two
kernel-sealed theorems rather than a run of disappointments.

## The escape: the obstruction is narrower than it looked

`discrete_route_escapes_margin.py` / `.out.txt`. The proved obstruction is about deciding the
**sign** of a quantity that vanishes at the boundary. A **count** is an integer, and an integer
computed to better than 1/2 is exact. On the verified bench a Sturm count stays correct at one
part in ten million from the crossing, where the Hermite minor has fallen to 1e-15 and its sign
is dead:

    t           0.9999999    1.0000001
    Sturm count 4            0            (exact, matches truth)
    min minor   9.9999995e-15 -4.0e-7     (sign unusable)

Kernel-sealed (`rh-integer-decidable-094`): a real within 1/2 of two integers forces them equal.
So the campaign now holds two theorems partitioning its route space — sign-decided criteria
decide nothing inside their tolerance, integer-valued ones decide exactly below 1/2. Route
selection is mechanical from here: **pose integer-valued criteria**.

## The count route, posed and run end to end

`branchB_count_route.py`, `branchB_argument_tracker.py` / `.out.txt`. Compare two integers:
zeros in the rectangle by the argument principle, against zeros on the line by sign changes of
Hardy's Z. Their equality at every height *is* RH up to that height, with no sign at a margin
anywhere.

A first attempt to get the analytic integer cheaply — rounding `theta(T)/pi + 1` — **failed**,
and is on the record: the correction S(T) exceeds 1/2 at T=75 and again at T=180. Two of four
heights agreed, and reporting only those would have claimed a verification the method cannot
support.

The continuous argument tracker supplies it properly (accumulating increments along
2 -> 2+iT -> 1/2+iT, never a principal value):

    T      theta/pi+1     S(T)          N(T)    sign changes   dist to integer
    35     4.871806418    0.128193582   5       5              1.0e-25
    75     18.53664432   -0.536644321   18      18             0
    100    29.0024099    -0.002409902   29      29             4.1e-25
    120    38.10995281   -0.109952807   38      38             0
    180    68.34310288    0.656897125   69      69             0

N(T) lands on an integer to 25 digits at every height, reproduces the standard counts (29 below
T=100, 69 below T=180), and **equals the on-line count at every height**.

**What this is:** RH verified up to T=180 by the campaign's own route, end to end, integer
against integer. The route works.

**What this is not:** RH is verified in the literature to heights beyond 10^13. This adds
nothing to that, and the route's cost grows with T, so it can never prove the theorem — it can
only ever verify further. The value here is that the route runs, and that it is the one route
shape the campaign's own obstruction theorem does not kill.

## The criterion space, closed

`criterion_space_closed.py` / `.out.txt`. With the verifier running, the question becomes:
is there an integer-valued criterion that speaks about **all** heights at once? Three candidates,
screened against the campaign's own laws:

- a weighted integral of the count difference — not integer-valued, dies by the margin law
- a generating series over off-line zeros — not integer-valued, dies by the margin law
- the count difference `N(T) - N_line(T)` itself — integer-valued and nonnegative, and the
  statement that it vanishes identically **is the target**. Dies by the tautology law.

(The difference reads 0 at T = 40, 80, 140, 200, extending the verification.)

So the campaign's laws admit a **verifier** and admit **nothing that proves**.

## Why the whole criterion space was doomed

`target_condition_is_open.py`, `openness_explicit_radius.py` / `.out.txt`. Real-rootedness is an
**open** condition in coefficient space. That is not an observation — it has an explicit radius:
a polynomial with simple real roots alternates in sign at interlacing points, and alternation
survives any perturbation smaller than the least value there divided by the coefficient scale.
For `(x-1)(x-2)(x-3)`: values -6, 0.375, -0.375, 6 at the interlacing points, radius
`0.375/85 = 0.00441`. Verified: 30/30 perturbations stay all-real at 0.9x the radius, only 5/30
at 50x.

An open condition cannot be the vanishing of a function it violates at one of its own points
(kernel-sealed, `rh-open-not-identity-095`). So **every criterion equivalent to the target is an
inequality**, and the margin law applies to every one of them. The three lanes did not fail by
bad luck or bad choice — they failed by a property of the condition itself. The count route
escapes only by deciding one height at a time rather than characterizing the condition.

## The six laws

All kernel-sealed this epoch and the last; three carry empty axiom footprints:

1. A criterion admitting a counterexample cannot imply the property. (`...-081`, no axioms)
2. A separator equivalent to a property adds nothing. (`...-090`, no axioms)
3. A test constant across approximants discriminates nothing. (`...-091`, no axioms)
4. A sign-decided quantity decides nothing inside its own tolerance. (`...-093`)
5. An integer known to better than 1/2 is decided exactly. (`...-094`)
6. An open condition has no characterizing identity. (`...-095`)

Together they close the campaign's criterion space: it contains a verifier and no prover.

## Outside the closed space: the operator route, and its first rung

`operator_route_screen.py`. The closure theorem bounds criteria *about the object*. A criterion
about a **different** object — self-adjointness of an operator whose spectrum is the ordinates —
passes all six laws: it is structural rather than sign-at-a-tolerance, it speaks of something the
target does not mention, and it varies across candidates. It is the first criterion the campaign
has constructed that escapes its own closure.

It also has **zero testable content from the campaign's data**: every finite real sequence is
trivially the spectrum of a diagonal symmetric matrix, so the recovered ordinates say nothing
about whether a meaningful operator exists. Neither killed nor startable — unless a first rung
can be built from the arithmetic rather than fitted to the ordinates.

**The first rung is the trace formula**, and building it took two failures and a sealed
obstruction:

1. First attempt: test-function width chosen an order of magnitude below the smallest ordinate,
   so the zero side was suppressed eleven orders and *printed as an exact zero* which the probe
   then divided by. SC21, filed with both defects.
2. Repaired with the width set from the ordinates — and the repair revealed a **structural
   block**, not a fixed mistake. The zero side rose to 34 while the prime side collapsed through
   166 orders: a Gaussian reaching gamma=14.13 forces its transform below log 2 = 0.693, and the
   two widths are reciprocal. Kernel-sealed (`rh-dual-scale-tension-096`): two reciprocal scales
   cannot both exceed demands whose product is above 1.
3. The escape is a **modulated** test function — `exp(-(r-c)^2/2s^2) + exp(-(r+c)^2/2s^2)`, whose
   transform is `s*sqrt(2/pi)*exp(-s^2u^2/2)*cos(cu)`. Now `c` handles the ordinates and `s`
   handles the primes, and the two demands decouple.

`branchB_trace_formula.py` / `.out.txt` — both sides live at every setting:

    c       s      zero side       prime side      |prime|/|zero|
    14.13   1.0    2.000e+00       1.356e+00       0.678
    25.00   1.0    2.001e+00       8.994e-01       0.450
    50.00   1.0    2.247e+00       5.925e-01       0.264
    14.13   0.5    2.000e+00       1.677e+00       0.839
    25.00   0.5    2.000e+00       1.449e+00       0.725

The rung exists. The campaign now owns three instruments — a count-route verifier, a spectral
handle that reads zeros and their amplitude law out of the primes, and a trace formula with both
sides carrying signal. None of them is a proof of anything.

## The full explicit formula, closed to ten digits — after four convicted probes

The refutation-directed rung (a single test function with W(h) < 0 refutes RH outright, with no
sign-at-a-margin anywhere — the one attack shape the campaign's own laws permit) needs the Weil
functional assembled correctly. Getting there took four self-convictions:

- **SC22** — swept the zero side alone for a negative value. It is a sum of positive Gaussians
  and *cannot* be negative. Vacuous.
- **SC23** — assembled zero side and archimedean term over *different populations* (30 ordinates
  against the full zero density). Repaired by matching; tail mass then below 1e-90.
- **SC24** — the transform pair was **asserted, not derived**: the test function is a squared sum
  of Gaussians, whose transform is a convolution. Checked numerically against its own definition:
  wrong at 8 of 8 points, by factors 8.9 to 111, wrong in *sign* at four. Kernel-sealed that an
  asserted pair invalidates an identity (`rh-asserted-pair-invalidates-097`).
- **SC25** — four rounds of repairing pieces with no whole-assembly control. The remedy was a
  control the campaign already owned: run the machinery in the form verified at round 2. It
  reproduced that residual — **0.137011 at x=100 with 60 zeros, digit for digit** — proving the
  machinery sound and localizing the defect to the pieces the smooth form adds.

Throughout, every probe returned W < 0 — which would refute a theorem verified twelve orders
beyond this arithmetic. The probe was convicted every time; no claim about the object was ever
made.

The missing piece was the `-g(0) log pi` term. With all five pieces present
(`branchB_explicit_formula_full.py` / `.out.txt`) the identity **closes**:

    t     c     zero_sum     poles       -g0*log pi   arch         prime        residual
    0.15  20    2.99573e+00  9.9906e-08  -3.04454e+00 6.08504e+00  4.47671e-02  +5.2e-10
    0.20  30    3.27168e+00  5.7657e-32  -2.28341e+00 5.39468e+00 -1.60399e-01  -2.5e-10
    0.12  10    1.28659e+00  4.43008e-01 -4.01931e+00 4.90584e+00  4.29473e-02  +5.5e-10

Zero sum from tabulated ordinates, prime sum from every prime below 200,000, transform computed
from its own definition, poles from the test function at complex argument. **Residual ~5e-10.**

The campaign now owns four instruments: a count-route verifier, a spectral handle, a two-sided
trace formula, and a fully closed explicit formula. None is a proof.

## The refutation sweep: a clean null, with the threshold declared first

The one attack the campaign's own laws permit is refutation, not proof: **one** witness with a
negative functional refutes RH outright, with no sign-at-a-margin anywhere. Kernel-sealed
(`rh-refutation-beats-decision-098`): exhibiting beats deciding, and the margin law binds proofs
only.

The searchable object uses **no zero data at all** — poles + `-g(0)log pi` + archimedean - prime
sum. Calibrated against the zero sum it agrees to **seven digits**, and after amortization to
relative 1e-10. So the campaign can compute a sum over the zeta zeros from the primes alone,
which supersedes the six recovered ordinates.

Amortization: exchanging the order of summation makes the prime kernel independent of the test
function, so it is computed once (18,120 prime powers x 3,001 grid points, 2.8s) and every
setting is a dot product. A sweep that would not finish became **1,210 settings in 2.9 seconds**.

`branchB_refutation_sweep.py` / `.out.txt`:

    calibrated absolute error   5.264e-10
    qualifying threshold        1000x = 5.264e-07   (declared BEFORE the sweep)
    settings swept              1210
    minimum W_arith             -6.082764e-08  at t=0.60, c=0.0
    QUALIFYING witnesses        0

A negative value exists and **does not qualify** — its magnitude sits two orders below the
declared threshold, at a setting where the quantity is near zero for trivial reasons. The law
that refuses it was sealed *two rounds before the value appeared*, which is the only order in
which such a law means anything.

**Clean null.** Consistent with RH over this family; proves nothing.

## What the null actually covers — stated exactly

Three questions, each answered:

**Is it a sample or a cone?** The functional is **linear in h** — verified to 4.2e-16, machine
precision (`branchB_linearity_cone.py`). A nonnegative combination of atoms is negative only if
an atom is. Kernel-sealed (`rh-cone-collapses-099`): the null over a finite atom set extends to
the entire nonnegative cone they generate. So the sweep covers an infinite-dimensional cone, not
1,210 points.

**Is it one envelope or several?** Two genuinely different shapes were swept — squared sinc
(hard oscillation) and squared Lorentzian (heavy tails), the two least like a Gaussian
(`branchB_refutation_new_shapes.py` / `.out.txt`). 120 settings in 0.1 s, minimum **+5.35e-03**,
positive by five orders, zero qualifying witnesses. The near-zero values in the Gaussian family
are that envelope's feature, not the object's. The prime kernel is independent of the test
function entirely, so it is shared across *families* — any future shape is nearly free.

**Are the atoms even admissible?** The criterion's domain is the nonnegative even functions
(Bochner). Every atom is nonnegative by construction, and its transform's Gram matrix at the
first eight prime logarithms has strictly positive smallest eigenvalue — 5.66e-02, 1.35e-01,
1.42e-02, 1.09e-03 (`branchB_atoms_admissible.py` / `.out.txt`). Sampled necessary condition,
not a proof, and stated as such.

So: the null is a **cone statement over three envelope families of admissible test functions**.
That is a far larger claim than a finite sweep and an arbitrarily small part of a domain that is
every nonnegative even function. Both halves of that sentence are the point.

## The sharpest move: the cone collapses to one variable

A sweep cannot enumerate the criterion's domain. It does not have to. **W is linear and the
domain is a cone**, and a linear functional is negative somewhere on a cone exactly when it is
negative on an **extreme ray**. The extreme rays of the nonnegative even functions are the point
masses. So the entire refutation question is the sign of **one function of one variable**
(`branchB_extreme_ray_reduction.py`).

The first attempt at that profile produced three large negatives (-1.88, -1.08, -0.43) at
centres where no zeta zero lies and the true value should be near zero. **Refused** (SC26): the
narrow atoms spanned about 1.5 grid points — the same under-resolution that produced 600 spurious
zeros earlier in this campaign.

With the resolution requirement enforced at >=20 points across the atom — the run uses 100 to 200
(`branchB_extreme_ray_profile.py` / `.out.txt`):

    c         W_norm(t=0.5)    W_norm(t=1.0)
    0.000     1.793e-10        4.398e-07
    5.000     5.887e-11        1.579e-07
    10.000    7.737e-05       -7.385e-08
    14.135    3.989e-01        7.979e-01     <- zeta ordinate
    21.022    3.991e-01        7.979e-01     <- zeta ordinate
    25.011    3.991e-01        7.979e-01     <- zeta ordinate
    28.000    2.567e-02        6.216e-06
    45.000    1.029e-01        2.958e-03
    90.000    2.287e-01        4.679e-02

22 admitted rows, **one** negative: -7.4e-08 at c=10, two orders below the declared threshold of
5.264e-07 and at a centre with no zero nearby. Does not qualify.

The profile has structure worth naming: it is **large exactly at the zeta ordinates** (0.399 and
0.798, identical across all three) and small everywhere else. The extreme-ray value of the Weil
functional is reading the zero density out of the primes — the same phenomenon as the spectral
handle, now in the form that decides the whole cone.

## And the obstruction reappears at the reduced problem

Two seals now bracket the cone: a nonnegative combination of nonnegative generators is
nonnegative (`rh-cone-collapses-099`), and a refuting combination forces a refuting generator
(`rh-extreme-ray-decides-100`). The cone is nonnegative exactly when its generators are — the
only reduction in this campaign that turned an infinite search finite.

The remaining step is the **continuum transfer**: the generators are a continuum, and a
continuous function nonnegative on a dense set is nonnegative everywhere. So a dense scan plus a
slope bound should finish it (`branchB_continuum_transfer.py` / `.out.txt`):

    dense scan, step 0.25, c in [0,40], 161 points
    minimum                            -7.77e-12  at c = 7.00
    empirical Lipschitz constant        2.43e-01
    guaranteed bound between points    -3.03e-02      <- NEGATIVE

It fails, and the failure is structural. **The profile's infimum is zero** — it vanishes
wherever no zeta zero lies. There is no positive margin for a finite scan to certify, so the
transfer would have to distinguish zero from slightly-below-zero. That is the margin obstruction,
exactly.

So the obstruction is **invariant under every reduction this campaign performed** — from a
two-dimensional determinant lattice, to an infinite-dimensional cone, to one function of one
variable. Each reduction was real; each reduced object has infimum zero; the obstruction
survived all three. That is invariance under *this campaign's* reductions, not under all
possible ones.

## The hardest refusal, and why it was right

No quotient restores a margin (`branchB_margin_restoration_fails.py`): away from the ordinates
the profile's values sit at the seventh decimal **with both signs** — numerical zero. The
vanishing is the object's geometry, not the reduction's fault. The criterion is an equality at
almost every point wearing an inequality's clothes.

Measuring how the margin dies (`branchB_margin_decay.py` / `.out.txt`), mid-gap between the
first two ordinates, as the test function narrows:

    atom width   20      10      5       2.86     2.0      1.25     0.667
    W_norm       1.27e-1 1.55e-1 1.25e-1 3.08e-2  2.19e-3  4.04e-7  +1.26e-4

The first run of that table gave **-1.29e-03** in the last column — a value passing the
campaign's declared threshold by three orders, the most tempting output of the entire campaign.

It was **refused**, on a law written thirteen rounds earlier: that run had cut the half-width
from 250 to 80 and the prime bound from 200,000 to 100,000 for speed, without recalibrating.

Rerun at the calibrated parameters: the six parameter-insensitive settings reproduce **digit for
digit**, and the one sensitive setting **flips sign** to +1.26e-04. The qualifying negative was
an artifact of the truncation. The refusal was right on the merits, not merely cautious.

Kernel-sealed (`rh-uncalibrated-void-101`): a threshold derived from a calibrated error belongs
to the calibrated parameters alone, so a value read at other parameters cannot meet it.

## Epoch 24 closed: what was built, what was proved, what was refused

**Rounds 1-50, absolute MSL rounds 648-697. Eleven commits.**

Five instruments, each verified against something independent:
1. a two-sided explicit formula (primes on one side, zeros on the other)
2. a spectral handle reading zero positions out of the primes
3. a count-route verifier, integer against integer
4. a modulated trace formula with both sides carrying signal
5. the full Weil functional, closing to ten digits

Read out of the primes, with no analytic input: **six zeta ordinates** (all within 0.09), the
**amplitude law** (peak power x |rho|^2 constant to a factor 1.49 across a ninefold range), and
a **whole zero sum** to seven digits. The campaign can compute over the zeros without knowing
them.

Verified: RH to **T = 200**, by integer comparison. Adds nothing to a literature that reaches
past 10^13, and the route's cost grows with T so it can only verify, never prove.

Proved, and kernel-sealed: the criterion space contains a verifier and no prover; the target's
condition is **open**, so every equivalent criterion is an inequality and the margin law binds
all of them; the one escaping attack shape is **refutation**, not proof; the cone collapses to
its extreme rays, so an unenumerable domain becomes one function of one variable; and the
obstruction is **invariant under all three reductions** the campaign performed, because every
reduced object has infimum zero.

Executed: the refutation sweep — 1,210 settings plus two further envelope families, threshold
declared in advance at 1000x the calibrated error. **Zero qualifying witnesses.** A clean null
over an admissible cone.

Refused: a value of -1.29e-03, passing that threshold by three orders, produced on an instrument
whose parameters had been cut for speed. Refused on a law written thirteen rounds earlier, then
**proved an artifact** by a rerun at calibrated parameters where it flipped sign.

Self-convictions filed and answered this epoch: SC21-SC27. Corrections C11, C12. Every one
banked with its remedy.

**The target is OPEN.** Nothing in this epoch bears on whether it is true.

## Target

**OPEN.**
