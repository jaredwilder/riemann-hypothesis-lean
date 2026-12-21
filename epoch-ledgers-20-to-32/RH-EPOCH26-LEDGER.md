# RH epoch 26 — reopening branch A, and convicting the campaign's own classification

Four epochs built instruments; epoch 25 sealed that no instrument of that kind reaches the
target (`rh-finite-verification-never-proves-112`). So epoch 26 opened on the one lane whose
obstruction was **not** that wall: **branch A**, the de Bruijn-Newman heat flow — the only lane
whose criterion is equivalent to RH by construction, so no sufficiency screen can kill it.

## The classification that held for three epochs

Epoch 23 recorded the pair energy `E = sum 1/(z_i - z_j)^2` **anti-correlated** with the
property: rising 0.132 → 0.142 → 0.247 → 0.435 as a pair approached the line's edge, then
*falling* to 0.051 once the pair had left — below the unperturbed 0.132. On that basis branch A
was classified as obstructed, and stayed so.

## Round 2: the exact controls say the opposite

`branchA_fixed_domain_sign.py` / `.out.txt` — twelve independent conjugate root sets, built
exactly (no zeta, no truncation), one pair displaced by d = 0, 0.05, 0.2, 0.5:

    cfg 10:  -54.011352  →  -44.487953  →  -0.059153995  →  +4.3278562     RISE
    ...
    FALL 0   RISE 12   MIXED 0   of 12

**Twelve of twelve rise** — the direction a detector needs. Kernel-sealed
(`rh-two-directions-cannot-both-hold-113`) that one function cannot both rise and fall strictly
between the same two points, so this could not be averaged away.

## Round 4: the campaign convicts itself

Reading `branchA_verified_controls.py` line by line settles it. The epoch-23 control builds its
zero list from the **in-band roots only** and sums over pairs drawn from that list. A conjugate
pair leaving the line leaves the **sum**. Removing two terms from a sum of positive terms lowers
it. Both measurements are arithmetically correct; they compute different functions.

**SC31 — the anti-correlation was an artifact of a summation domain that shrank exactly when the
property appeared.** A detector whose domain changes with what it detects manufactures a signal
of its own, with the wrong sign.

**Law: a detector's domain of summation must be fixed independently of the property being
detected.**

Branch A's obstruction is **withdrawn**. On a fixed domain the quantity moves the right way. The
lane's real deficit reverts to what epoch 23 already named: three numbers its three sealed bound
shapes consume — a tail bound, a rate, and a ceiling.

## The chain, and the hypothesis it needs

Reading the three sealed bound shapes from their own receipts (083, 084, 086) shows they are not
three needs but **one chain**: an energy ceiling bounds each pair's contribution, which forces a
minimum separation, which forbids the collision that creates a complex pair; the rate shape kills
any sustained approach. Three missing numbers collapse to **one** - the ceiling.

**The global ceiling does not exist** (`branchA_ceiling_existence.py` / `.out.txt`). Over the first
200 zeta ordinates the energy per zero rises 0.391 → 0.689 → 1.015 → 1.212 → 1.398, and the local
energy normalized by `(log gamma)^2` rises 0.0183 → 0.0542. Neither settles. (The last row of each
table is a truncation-edge artifact and is not read as a turn.)

**The local form survives**, and it is what the chain actually consumes. Three kernel attempts
failed proving `d >= 1/sqrt(B)` - the first naming a renamed Mathlib primitive, the rest an
arithmetic step the solver would not take. Dropping the root and stating `1 <= B*d^2`, **the form
the sealed collision shape already consumes**, sealed clean on the first attempt
(`rh-local-ceiling-suffices-114d`).

**SA11 - law: an obligation is written in the form its consumer consumes, never in the form that
reads most naturally.** The prover's difficulty was a property of the form, not the mathematics.

## Where branch A actually stands

The chain is now kernel-sealed end to end as an **implication**. Its single hypothesis is a local
energy ceiling *along the flow*. Measured (`branchA_flow_energy.py` / `.out.txt`):

    FORWARD (repulsive)    gap 1e-4 -> 1.078      every planted close pair opens
    BACKWARD (toward t=0)  gap 1.0  -> 0.0376     max local energy 490,450 -> 1,410,616

The drift is repulsive. Forward, every close pair the campaign planted flies apart. Backward -
the direction that runs toward t=0, which is the direction the argument needs - gaps close and the
local energy grows through a million.

So branch A's sealed implication has a hypothesis **the flow's own structure works against**. The
lane is unobstructed in its quantity, sealed in its logic, and blocked on orientation.

## Re-orienting: two exact laws, and the circularity they meet

The flow fights the energy. So the campaign looked for a quantity the repulsion does not fight.

**The spread is exactly linear in time** (`branchA_spread_law.py` / `.out.txt`). For
`S = sum (z_k - z_j)^2`, the rate is **identical across configurations whose spreads differ by a
factor of three**, and across sizes it reads 36, 96, 200, 360, 896, 1800 at n = 3,4,5,6,8,10 -
exactly `2n^2(n-1)`, depending on nothing but the count. Kernel-sealed
(`rh-linear-spread-two-sided-115`) that a constant rate squeezes a quantity between its endpoint
values on every interval, **in both directions** - including backward, where the energy failed.

But the spread is collision-blind. So branch A held a collision-sensitive quantity that is
unbounded and an exactly controlled quantity that says nothing about collisions.

**The join exists** (`branchA_joint_quantity.py` / `.out.txt`). The log-gas energy
`F = sum log|z_k - z_j|` - the flow's own potential - satisfies

    dF/dt = |drift|^2 / 2      measured as 0.49999993 ... 0.49999938 across rates spanning 43x

so it is monotone by identity, and it diverges to -infinity at any collision. Collision-sensitive
*and* controlled.

Monotonicity alone does not forbid the collision: backward, F falls *toward* that value. The
exclusion needs an upper bound on `|drift|^2` over a finite backward interval.

## And that bound is circular — measured to eleven digits

`branchA_circularity.py` / `.out.txt`, driving a pair together:

    d       1e-1      1e-2      1e-3      1e-4      1e-5      1e-6
    |drift|^2 * d^2   8.667     8.0068    8.00007   8.0000007 8.0000000068  8.00000000007

**The product converges to exactly 8.** The bound needed to forbid a collision diverges at
precisely the rate of the collision it must exclude. It is available only once the separation is
bounded below — which is the conclusion.

Branch A is blocked by a structural fact about its own quantities, measured rather than assumed.
Closing it needs a drift bound from the object's **analytic** structure, not from its root
separations.

## The escape that was not one

The circularity was measured on the *sum* form of the drift. But the drift at a zero has an
analytic form that names no other zero: `sum_{j!=k} 2/(z_k-z_j) = H''(z_k)/H'(z_k)`. Verified
exactly on five exact polynomials (`branchA_analytic_drift.py` / `.out.txt`) - both sides agreed
to every printed digit, with a uniform relative difference of exactly 2.0 that identified a **sign
convention error**, not a failed identity (C11). On the object the ratio is modest: 0.827, 1.212,
1.405, 1.642, 1.740, 1.800 over the first six zeros.

Kernel-sealed (`rh-bound-transfers-only-where-equal-116`) that a bound transfers between two
expressions exactly where they are equal - which legitimizes the move at every **simple** zero,
and names its cost in the same breath: the analytic form needs `H'(z_k) != 0`, which fails
precisely when two zeros merge.

Then the escape closed (`branchA_derivative_floor.py` / `.out.txt`):

    d          1e-1   1e-2   1e-3   1e-4   1e-5   1e-6
    |H'(z_k)|  14.4   1.44   0.144  0.0144 0.00144 0.000144
    |H'| / d   144.0  144.0  144.0  144.0  144.0  144.0     (stable to 1e-25)

`|H'|` factors **exactly** into the closing separation times a far product that is itself constant
at 144.0. So bounding `H'` below *is* bounding `d` below. The analytic representation buys
nothing.

**Three representations, one obstruction.** The pair energy, the squared drift norm, and now the
derivative at a zero each carry the same circularity with an exact constant. It is a property of
arguing from the **root configuration itself**, not of any quantity chosen from it. Branch A needs
an input that is not a function of the root configuration, and the campaign has none.

## The non-configurational route, tested control-first and lost at the margin

The obstruction is a property of arguing from the root configuration. So the campaign went to the
**coefficients**, which know nothing about where the roots are. Three candidates, and - applying
at proposal time the law epoch 22 paid fifty rounds to forge - **the control arm ran first**
(`branchA_turan_control.py`, `branchA_higher_criteria.py`, and their outputs):

    on configurations with a genuine complex pair:
      Turan            +683 ... +667      detects nothing
      Hankel-3         negative always    but also negative on all four ALL-REAL configs: no test at all
      Newton           fires above ~2     zero false alarms on the all-real arm

Two candidates died in the round they were proposed. Kernel-sealed
(`rh-sound-detector-contradiction-117`) that a sound detector firing anywhere refutes the property
there - so **sensitivity is free and only soundness is load-bearing**. Branch A had its first
non-configurational object that separates the property at all.

Then the flow test. The first probe asserted its direction and ran the pair *away* from the axis
(SA12 - **law: a probe that asserts a direction verifies it on its own first steps**). With the
direction verified (`branchA_newton_flow.py` / `.out.txt`):

    max|Im|     3.00      2.90      2.79      2.69      2.59  | 2.48     2.16     1.81     1.26
    min Newton  -9.9e6   -6.6e6    -3.3e6    -8.8e5    -3.0e5  | +12.0   +20.6   +29.3   +43.7

The criterion stops firing while the pair is still at |Im| ~ 2.5, and its value then **rises
monotonically as the pair approaches the axis** - moving *away* from detection exactly as the
configuration approaches the boundary case.

**Margin blindness, for the third independent time.** The Hermite minors of epoch 23, the sampling
instruments of epochs 24 and 25, and now the coefficient criterion all lose discrimination at the
marginal configuration. It is a recurring property of this campaign's instruments, not a fact
about any one of them.

## A detector that is not margin-blind — and what it actually reads

Every detector so far was built to be LARGE when the property fails. That is backwards: at the
margin the failure is infinitesimal, so the right detector must VANISH at the boundary and be
signed on either side. The **discriminant** is exactly that shape, and it is computable from
coefficients alone. Control arm first (`branchA_discriminant.py` / `.out.txt`):

    |Im|          2.0     1.0     0.5     0.1     0.01    0.001   1e-5
    discriminant  neg     neg     neg     neg     neg     neg     neg      detects at ALL SEVEN
    all-real arm  positive at 5 of 5 — zero false alarms
    |D| / |Im|^2  17.97   13.28   13.24   13.24            converging to a constant

**The campaign's first detector that is not margin-blind** - firing five orders of magnitude below
where the Newton criterion went blind, and degrading toward the boundary rather than away from it.

Its transfer needs no infinite product. Kernel-sealed (`rh-windowed-sign-suffices-118`) that a
negative window times a positive remainder is negative, so a finite window decides - provided
every excluded pair contributes positively.

That looked like the circularity again (a fourth time this epoch): "excluded pairs are positive"
reads as "excluded zeros are real". **It is not** (`branchA_parity.py` / `.out.txt`):

    real zero x conjugate pair (both cross terms)   +16.84     positive automatically
    two DISTINCT conjugate pairs (4 terms)          +11681     positive automatically
    a conjugate pair with ITSELF                    -4.0       the only negative

Every pair contributes positively **except a conjugate pair with itself** - and that exception is
the detection, not an assumption. **The circularity is broken.**

The price is exact. `sign(disc) = (-1)^(number of conjugate pairs)`, confirmed at 4 of 4 counts.
The detector reads **parity**. And the functional equation's symmetry means a violation of this
target produces a *quadruple* off the line - an **even** number of pairs.

So the campaign's first non-circular, non-margin-blind detector is blind to exactly the case that
matters.

## Counting instead of multiplying — and the wall, quantified

A product's sign counts pairs mod 2. To count them exactly, count sign changes instead: the
**Hermite form** of the power sums, where `(rank - signature)/2` is the number of complex
conjugate pairs. Epoch 23 had retired this route - but for a **truncation** reason on the object,
not for its counting power. Tested directly (`branchA_exact_count.py` / `.out.txt`):

    pairs      0    1    2    3        rank 8 throughout, signature 8, 6, 4, 2
    count      0    1    2    3        correct at 4 of 4, INCLUDING the even case
    at |Im| =  0.5, 0.1, 0.01, 0.001   count 2 correct at every margin

**Parity blindness was an artifact of using a product.** And the campaign nearly inherited epoch
23's verdict at a wider scope than its own evidence supported.

Then the honest caveat: the count is a discrete verdict resting on eigenvalue *signs*
(`branchA_precision_wall.py` / `.out.txt`):

    |Im|        1e-1      1e-2      1e-3      1e-4      1e-5      1e-6      1e-8
    count       1         1         1         1         1         1         1
    min |eig|   5.12e-7   3.08e-9   3.07e-11  3.07e-13  3.07e-15  3.07e-17  3.07e-21
    /|Im|^2     5.12e-5   3.08e-5   3.067e-5  3.067e-5  3.067e-5  3.067e-5  3.067e-5

The count is right at every margin tested. The eigenvalue carrying it falls as **3.07e-5 x |Im|^2**
- so the instrument resolves a pair at margin `eps` exactly while the arithmetic carries more than
`eps^2`. **The precision wall, quantified with a constant rather than named.**

Kernel-sealed (`rh-cost-finite-each-unbounded-all-119b`): no fixed budget covers every margin,
while each margin is affordable. The instrument **refutes any named violation and never
establishes absence**. That is epoch 25's sealed wall, reached through a fifth independent route.

(The seal landed on the second attempt. The first fought a rewrite; restating it in its consumer's
form sealed it at once — the law forged in round 9 of this epoch, paying inside the same epoch.)

## Two escapes from the cost: one closed, one a genuine join

**Normalization does not work** (`branchA_normalization_escape.py` / `.out.txt`). Three
normalizations of the counting instrument - relative, by trace, by the geometric mean of the
spectrum - all fall as `|Im|^2` exactly as the raw gap does, and two are **ten orders worse** than
raw. The reason is structural and the measurement only confirms it: dividing a vanishing gap by a
quantity that stays finite at the boundary leaves a ratio that still vanishes. The whole family is
refuted by one observation.

**Changing the question does work, partly.** Every instrument so far asked "is this pair off the
line, and by how much" - a margin-sized answer, hence a margin-sized cost. The margin-independent
question is "does the number of zeros in this region equal the number on the line in it" - both
integers, difference 0 or >= 2, no small answer possible.

That is branch E's integer instrument, whose blocker was a **separation bound**. Branch A's
signature counts real roots *without locating them* (`branchAE_join.py` / `.out.txt`):

    0 / 1 / 2 complex pairs        signature 6 / 4 / 2      correct
    6 real, two 1e-9  apart        signature 6              correct
    6 real, two 1e-15 apart        signature 5              WRONG

**The lanes join**: branch A supplies exactly the count branch E needed and could not get from
sign changes. But the join improves the *constant* of the squared-margin rule rather than escaping
it, so the joined instrument stays under the sealed cost dichotomy - a refuter of named violations,
never an establisher of absence. And it returns the same answer for a precision failure as for a
genuine double root, which the campaign cannot yet tell apart.

## The margin leaves the answer, then leaves the instrument

Kernel-sealed (`rh-integer-gap-no-small-answer-120`, **axiom footprint {Quot.sound, propext}** -
two, below the standard three): two counts differing by an even amount and not equal differ by at
least **2**. The joined question admits no small answer. The margin is gone from the *answer* -
and the campaign's own measurements kept it in the *instrument*, which located the whole remaining
difficulty precisely: compute an integer count at a cost independent of the configuration's
margins.

The first attempt failed, and failed instructively (`branchAE_contour_invalid.py` / `.out.txt`).
It returned ~1e-32 at all fifteen settings where **6** was the known answer - a table perfectly
constant across separations, which is exactly what a successful run would have looked like to a
reader comparing rows to each other instead of to the truth.

**SA13 - law: a known answer is printed beside each measurement, never only in the reading line.**

Applied immediately (`branchAE_margin_free_count.py` / `.out.txt`):

    separation   expected   NP=40   NP=80   NP=160   max err
    1e-2         6          6.0     6.0     6.0      7.9e-31
    1e-6         6          6.0     6.0     6.0      3.2e-30
    1e-10        6          6.0     6.0     6.0      2.4e-30
    1e-15        6          6.0     6.0     6.0      3.2e-30
    1e-20        6          6.0     6.0     6.0      3.9e-30
    exclusion controls: expected 4, got 4.0 at both 1e-2 and 1e-15

**Forty samples suffice at a separation of 1e-20.** The counting half of the joined question
escapes the squared-margin rule completely - the cost is set by the contour's clearance from the
zeros, not by how close two interior zeros lie.

The difficulty does not vanish; it **moves**. On the object the zeros grow dense with height, so
any contour is eventually close to one, and the clearance is the new cost. (The law written one
round earlier paid within one round - the fourth time this epoch.)

## The mildest cost law the campaign has ever measured — and why it changes nothing

The count's remaining cost is the contour's clearance from the nearest zero. Measured on the
object (`branchAE_clearance_law.py` / `.out.txt`), over all 59 consecutive midpoints among the
first 60 zeros, with the prediction printed beside each measurement:

    j     gamma      clearance   pi/log(gamma)   ratio
    2     21.02      1.994       1.032           1.93
    21    79.34      1.787       0.718           2.49
    51    146.00     0.711       0.630           1.13
    worst over all 59 midpoints: 0.4226 at gamma = 111.03   (prediction 0.667)

The clearance shrinks like **1/log T** - logarithmically. Every other wall this campaign has
measured shrank as a *power* of the margin. This is the mildest cost law in twenty-six epochs, and
it was reached by a real reduction, not by a change of accounting.

And it changes nothing. Kernel-sealed (`rh-order-irrelevant-to-dichotomy-121`): a cost exceeding
a budget anywhere is not bounded by that budget, **whatever its order**. The reduction from `eps^2`
to `log T` is a large gain in **reach** and none in **kind**.

**The finding worth keeping**: twenty-six epochs have improved the *constants* and the *orders* of
this campaign's instruments, and have never once produced an instrument of **bounded** cost - which
is now sealed as the only kind that could reach the target. The program's own measure of progress
has been the wrong one throughout.

## One cost, three axes — and the campaign had never separated them

Forty-five rounds treated "cost" as one quantity. It is three.

**Output size is bounded** (`branchAE_output_bounded.py` / `.out.txt`). The signature count agrees
with the declared answer at 9 of 9 configurations and returns **one integer** whatever the
configuration size. The property is one bit; no information argument forbids a bounded instrument.

**Precision in the number of zeros is bounded** (`branchAE_precision_count.py` / `.out.txt`):
**8 digits** suffice at 6 roots and at 48 alike.

**Precision under crowding** - the object's actual regime - took two attempts. The first
(`branchAE_crowding_invalid.py` / `.out.txt`) scaled the contour with the cluster, so it measured
*scale invariance* and returned a true answer to a question nobody asked. That was the **third**
probe this epoch to hold the decisive variable fixed while varying a proxy (SC32), and it is now a
theorem with an **empty axiom footprint** (`rh-proxy-probe-establishes-nothing-122`): a reading
that factors through a proxy is identical on any two situations the proxy does not separate.

**Law: a probe names the variable its question is about and proves on its own output that this
variable changed and the others did not.** Applied
(`branchAE_crowding_fixed_contour.py` / `.out.txt`):

    contour: center 0, radius 1 — IDENTICAL in every row
    n         4      8       16      32       64       128
    spacing   0.400  0.222   0.118   0.0606   0.0308   0.0155
    count     4.0    8.0     16.0    32.0     64.0     128.0     (expected beside each)
    min ok    8      8       8       8        8        8   digits

**Eight digits across a 26-fold crowding at a fixed contour.** Bounded on every axis the campaign
separated.

## Epoch 26 closed at round 50 (absolute 797)

The epoch reopened a lane the campaign had closed **on its own measurement artifact** — a detector
whose summation domain shrank exactly when the property appeared. It then broke a circularity that
wore four faces, built the first detector that is not margin-blind, replaced its parity with an
exact count, quantified its cost law and then dismantled it, and split one cost into three axes,
measuring all three bounded across their tested ranges.

**Eleven kernel seals (receipts 113-122), two with fewer than three axioms and one with none.
Four failed seals, each recorded as a failure.** Five measurement laws, every one forged by a
measured failure of the campaign's own, each paying inside the same epoch.

**What separates this from a result:** bounded *across a tested range* is not bounded *in the
limit*, and the sealed dichotomy needs the latter. That gap is the whole distance remaining on
this route, and it is now stated in one sentence rather than spread across five instruments.

**Target: OPEN.**
