# RH EPOCH 30 — the moment ladder

Epoch 29 closed with one surviving obligation: **a region-read quantity that a size-preserving
violation cannot preserve.** Every counting instrument was sealed blind to such a violation
(`rh-cardinality-blind-to-swap-152`): a quantity depending on a finite set only through its size
assigns the same value to two sets of equal size.

Epoch 30 opens by obeying epoch 29's *last* law first — **test the instrument against a
constructed adversary before spending a round characterizing it.**

## Round 1 — the second moment breaks the blindness

Candidate: the contour moments `∮ z^p f'/f`, which return the **sum of the p-th powers** of the
enclosed zeros rather than their number. Run against the exact adversary that defeated the count
(`branchI_a.py` / `.out.txt`); every moment first checked against its own direct sum:

    p    all-on-line        with off-line quadruple    difference
    0    28.00000508        28.00000503                agree to 8 figures
    1    14.00000254        14.00000251                agree to 8 figures
    2    -2231.000786       -2229.640772               1.36
    3    -3353.50118        -3351.461159               2.04

Measurement error is 1 part in 1e6. The second and third moments separate **six orders above the
error floor**. The orders that fail are exactly the two the reflection symmetry preserves.

**SA19, caught this round:** the probe's own "separates?" column read *no* at every row. Its
predicate was scaled to 1% of the **quantity's magnitude** — for a moment of size 2231 that demands
a difference of 22. **Law:** a separation predicate is scaled to the measurement *error*, never to
the magnitude of the thing measured.

## Round 2 — the adversary answers, and dies one rung up

Solve (not guess) for the on-line heights matching the quadruple's second moment
(`branchI_b.py` / `.out.txt`): the quadruple has `p2 = -727.64`, two on-line pairs give
`p2 = 1 - 2g² - 2h²`, so matching needs `g² + h² = 364.32` — solvable in reals at `g = h =
13.496666255`.

    order   off-line quad    two on-line pairs   |diff|
    0       4.0              4.0                 0
    1       2.0              2.0                 0
    2       -727.64          -727.64             0
    3       -1092.46         -1092.46            0
    4       131373.9124      131636.3524         262.44

Orders 0-3 match at **exactly zero**; the third comes *free* once the second is bought — the
reflection symmetry hands the adversary each odd order above the even one it pays for. It dies at
order 4.

The frame is now clear: a **moment-matching game**, free parameters against readable orders.

## Round 3 — the parameter count overstates the adversary

Numerical solving found nothing at sizes Q = 1, 2, 3 (`branchI_c.py` / `.out.txt`). The algebraic
route shows **why** (`branchI_d.py` / `.out.txt`): the even moments determine the elementary
symmetric functions of the squared heights (Newton), hence the polynomial whose roots they are.
Solved exactly, the roots are **complex** at every size — `168.91 ± 7.8i` at Q=1, and with
`224.91 - 9.0i` at Q=2,3.

The matching configuration exists over **C** and is **not realizable as real heights**. Counting
free parameters overstates the adversary's reach: it must solve its equations *inside* the
admissible set, and the solution leaves it. This reconciles exactly with round 2 — the adversary
buys every order below 4 and cannot buy 4.

## Round 4 — and that is a refutation, not a failed search

**Kernel-sealed** (`rh-matching-needs-admissible-root-153`), the campaign's **fifteenth EMPTY axiom
footprint**: if a matching condition has at most one solution and that solution is inadmissible,
then no admissible solution exists. Newton's identities make the matching configuration unique, so
exhibiting it outside the admissible set **refutes** the adversary rather than failing to find it.

## Where this stands

Open, and named exactly:

- **the uniqueness premise** is supplied by Newton's identities, which this campaign has used and
  not sealed — the next kernel obligation;
- **admissibility for all placements** — the off-line quadruples were placed at one real
  displacement and evenly spaced heights. Whether inadmissibility holds for *every* placement is
  unmeasured, and it is the whole question.

## Rounds 5-8 — the obstruction, in closed form, kernel-sealed

**Is inadmissibility one placement's accident or every placement's law?** Swept
(`branchI_placement_sweep.py` / `.out.txt`) over 6 displacements x 5 heights, each matching
configuration reconstructed uniquely: the squared heights come back as a **conjugate pair at all
30 placements**, admissible at **zero** of them.

**The closed form, measured** (`branchI_closed_form.py` / `.out.txt`), pair-moment formulas checked
against direct summation first:

    discriminant / (d²t²)  =  -16.0   at all 12 placements, across four orders of magnitude

**The closed form, derived** (`branchI_symbolic.py` / `.out.txt`) — symbolic in `d` and `t`, no
floating point:

    quadruple:   p₂ = 4d² - 4t² + 1
                 p₄ = 4d⁴ - 24d²t² + 6d² + 4t⁴ - 6t² + 1/4
    matched:     u + v = 2t² - 2d²
                 u · v = (d² + t²)²
    DISCRIMINANT = -16 d² t²

So `u, v = (t ± i d)²`. **Real if and only if the displacement is zero.**

**Kernel-sealed** (`rh-smallest-adversary-on-line-only-154`): two *real* numbers with that sum and
that product force `d = 0` whenever `t ≠ 0` — the squared difference is `-16d²t²`, and no real
square is negative.

> For one off-line quadruple against two on-line pairs, the size-preserving violation is
> realizable **exactly on the critical line and nowhere else.**

## What that is, and what it is not

It is the first object this campaign has produced that has the target's own shape and rests on the
kernel. It is **not** a proof of anything about zeta. Named openings, in order:

- **the algebra from the quadruple's moments to the two symmetric-function identities** is
  computer-algebra, not sealed — the seal takes those identities as hypotheses;
- **larger adversaries** are untouched. More quadruples carry more parameters, and whether their
  admissible region stays empty is the whole question;
- the adversary family is **reflection-closed quadruples replacing on-line pairs**, which is a
  model of a violation, not zeta's zero set.

## Rounds 10-16 — the lift, a self-conviction, and the gap named

**Larger adversaries** (`branchI_larger_adversaries.py` / `.out.txt`). At Q=2, the candidate root
multiset `{(t₁ ± i d₁)², (t₂ ± i d₂)²}` satisfies `p₂, p₄, p₆, p₈` **all four exactly and
symbolically**. The obstruction is **additive over quadruples**: the matching squared heights are
the per-quadruple pairs, so reality forces *every* displacement to zero at *every* adversary size.
Extra parameters buy the adversary nothing.

That lift rests on a **uniqueness premise** — that the even moments determine the multiset.

**SC38, the kernel round that convicted itself.** The obligation written to discharge that premise
carried uniqueness *in its own hypothesis list* and applied it to itself. The kernel returned a
clean verdict **on a tautology**. Receipt 155 is banked **VACUOUS**. **Law:** an obligation whose
hypotheses entail its conclusion by direct application is banked as vacuous, never as a discharge,
and every obligation is read for this before it is filed.

Then the premise honestly, in halves:

- `rh-uniqueness-honest-156` — equal size plus all positive power sums gives *every* power sum.
  The count is free. (This is the epoch's count-preserving setup, stated exactly.)
- `rh-roots-determine-multiset-157b` — over **C**, the monic product of linear factors determines
  the multiset. **Second half sealed.**
- remaining half is Newton's identities. Receipts 158 and 159 located both lemmas in Mathlib
  (`mul_esymm_eq_sum`, `psum_eq_mul_esymm_sub_sum` — the errors are argument mismatches, which only
  arise *after* a name resolves). **Located, not used.**

**SA20:** two rounds spent establishing a tool exists rather than using it. **Law:** a lookup is
banked as a lookup and never counted as a step toward the obligation the tool was sought for.

## Round 16 — the model-to-object gap is narrower than stated

The epoch's adversary assumed two things. Neither turns out to be a free choice
(`branchI_model_to_object.py` / `.out.txt`):

**The quadruple shape is forced by the object.** An off-line zero of zeta drags `ρ, ρ̄, 1-ρ, 1-ρ̄`
with it — functional equation plus conjugation. The model's shape *is* the object's shape.

**The count is pinned by a classical known function.** `N(T) - θ(T)/π - 1`, measured directly
against located zeros:

    T        10       30       50      100      200      400      800
    S(T)   -0.024   -0.565   +0.577  -0.002   -0.193   +0.361   +0.344

Maximum 0.577 — **six tenths of a single zero across nearly two orders of height.**

So count-preservation was not an assumption imposed; it is a constraint the object supplies. The
gap is exactly the size of the fluctuating term — **and that term is known to be unbounded as the
height grows, and already exceeds ½ at two of seven tested heights**, so the smooth part does not
by itself fix the integer count even here.

## Rounds 18-20 — the premise discharged at the used size, and the bridge priced

`rh-newton-two-determines-160`: two pairs agreeing on their sum and their sum of squares agree on
their product — Newton at exactly the size the theorem uses, proved directly rather than by
hunting a library lemma. Combined with `157b` (polynomial determines multiset), **the uniqueness
premise is fully discharged at size two and the smallest-adversary theorem is unconditional.**

The general statement is **parked with its obstacle named**: `Multiset.prod_X_sub_C_coeff`
resolves, and coefficient extensionality quantifies over *all* indices while the identity holds
only below the degree. A formalization detail, not a mathematical one.

**SA21:** five rounds had gone to that premise and one to the fluctuating term — which is the item
that actually stands between this result and a statement about zeta. **Law:** rounds are spent in
proportion to how far each open item stands between the campaign and the target, not to how
tractable it looks.

## Round 20 — the bridge condition is a number, and it is out of reach by this route

A violating quadruple raises the regional count by **exactly 2**. For the known smooth part to
miss it, the fluctuating term would have to differ by 2 between the two worlds. So the bridge
needs `|S| < 2`.

Measured densely (`branchI_fluctuating_term.py` / `.out.txt`), 599 inter-zero midpoints to height
939:

    max |S(T)| = 0.4454  at T = 727.73
    |S| > 1.0  :  0 of 599
    |S| > 1.5  :  0 of 599

**SC39, caught this round.** The probe's own closing line read "a single quadruple is NOT
absorbable on this range" — a verdict about violations, drawn from a zero set already known to
satisfy the target in that range. That is circular. **Law:** a measurement taken on an object that
already satisfies the target in the measured region establishes a **threshold**, never a verdict.
The line is refused; the threshold stands.

And the threshold is the bad news. `S(T)` has known estimates growing like `log T`, which exceed 2
above a modest height. **The epoch's obstruction reaches only a bounded range, and this route
cannot make it unbounded.** To go further the campaign must either bound that term differently, or
read a quantity a violation changes by more than the term can absorb.

## Rounds 22-24 — the instrument was the wrong one, and its successor is drowned

The bottleneck named two exits. The second was: read a quantity a violation changes by more than
the absorbing term can take. Measured against height at fixed displacement
(`branchI_signal_growth.py` / `.out.txt`):

    t          10      50      200     1000     5000      20000
    count       2       2       2       2        2         2
    p₂ signal  0.04    0.04    0.04    0.04     0.04      0.04
    p₄ signal  23.9    600     9600    240000   6.0e6     9.6e7

**Kernel-sealed** (`rh-second-moment-height-blind-162`): the second-moment difference between an
off-line quadruple and the on-line four points at the same height is **exactly `4d²`** — the
height cancels identically. The epoch built twenty rounds on an instrument that is **blind to
height as a matter of algebra**. No height could ever have improved its bridge.

The fourth moment's signal does grow, like `24d²t²`. But a signal is half a ratio. Against the
true zero set's own fourth moment (`branchI_absorber.py` / `.out.txt`):

    T                100        300        600        900
    |Σρ⁴|            1.63e9     5.72e11    2.16e13    1.79e14
    signal           2400       21600      86400      194400
    signal/total     1.47e-6    3.78e-8    3.99e-9    1.08e-9

The ratio **falls by a factor of ~1300 across a ninefold rise in height.** The violation gets
relatively *quieter*. The instrument that looked sensitive is **drowned**.

## Branch I, bounded on both instruments

- second moment: **height-blind, kernel-sealed**;
- fourth moment: **drowned**, measured against the crudest absorber (the total, not the
  uncertainty in it — a sharper absorber would only narrow the conclusion).

What survives is real: an unconditional obstruction theorem, `discriminant = -16d²t²`, forcing
the smallest modeled violation onto the critical line, lifted symbolically to every adversary
size. What does not survive is the route from it to the object at unbounded height.

The epoch's own discipline is what caught this. The constructed-adversary law written at the end
of epoch 29 turned a twenty-round misdirection into a sealed negative result in two rounds instead
of leaving it as silent waste.

## Rounds 26-28 — the family closes from both ends, and the escape is caught between a seal and a law

**Negative moments** invert the drowning: `Σ1/ρ` converges, so the absorber stops growing.
Measured (`branchI_negative_moments.py` / `.out.txt`), with a classical control on the absorber
(`Σ1/ρ = 0.02226` over 800 zeros against `1 + γ/2 - ln(2√π) = 0.02311`, the 4% gap being the
truncation):

    t          20         60         200        600        2000
    signal     7.45e-7    9.25e-9    7.50e-11   9.26e-13   7.50e-15     decays like t⁻⁴

So the **whole moment family fails at height from both directions**: positive orders drown because
the absorber outgrows the signal; negative orders go blind because the signal dies against a
constant absorber. No order escapes.

**SC40 — refused at design, before the data.** The first quantity built outside the family carried
`(Re z - ½)²` as a factor. Its absorber vanishes identically on every on-line zero, so its ratio is
infinite **by construction**. That is a weight reading the real part — the same thing epoch 29
convicted in real-part partitions. The run was left to finish for the record and its numbers are
not cited. **Law:** read a proposed instrument for whether its weight reads the real part *before*
running it. (First time in thirty epochs a design was killed before its data arrived.)

That left three simultaneous requirements: local in height, blind to the real part, still sensitive
to a displacement. **Kernel-sealed** (`rh-height-only-weight-is-blind-164`): they are
**incompatible**. A weight depending only on the height gives the quadruple *exactly* the same
total as the two pairs, because the quadruple sits at the **same two heights** the pairs sit at.
Blind to the real part ⇒ blind to this adversary, at every displacement and every height.

**SC41.** The first obligation of that same kernel round was a tautology — a hypothesis applied to
itself — the *same* disease convicted at round 11, with a law already written against it. Receipt
163 is banked **VACUOUS**. **Law amended:** the tautology check runs *before* the cable is called,
not after the receipt returns; a law read only in hindsight did not prevent its second violation.

## Branch I, as it actually stands

Caught between a seal and a law: a weight blind to the real part is **proved** blind to the
adversary; a weight reading the real part **presupposes the target**. No admissible instrument
remains.

What survives, unconditional: `discriminant = -16d²t²`, forcing the smallest modeled violation onto
the critical line, lifted symbolically to every adversary size.

## Round 30 — branch I closes on a proved dichotomy

**Kernel-sealed** (`rh-symmetric-weight-dichotomy-165c`, third attempt): a weight symmetric under
negating its first coordinate **factors through that coordinate's square.**

Every weight respecting the object's own reflection symmetry is therefore a function of
`((Re - ½)², Im)` — the **squared distance from the critical line** and the height. There is no
third form. So:

| horn | outcome | closed by |
|---|---|---|
| constant in `(Re-½)²` | **blind to the adversary** — it sits at the same two heights | theorem (`164`) |
| varies in `(Re-½)²` | built from the distance to the line | the campaign's own epoch-29 law |

The first horn is a theorem. The second is a **judgment**, not a theorem — and the ledger says so.
The only way past this is to show a weight varying in that argument can be justified without
assuming the target.

**Branch I: CLOSED by a proved dichotomy** — the cleanest stopping reason in ten branches. Not
exhaustion, not fatigue: every admissible instrument is blind by theorem, and every sensitive one
is built from the quantity the target asserts.

## Rounds 32-35 — branch J, and the common cause isolated at last

Branch I died because every *weight over the zero set* respecting the reflection symmetry is a
function of the squared distance to the line. **Branch J** reads something that is not a function
on the zero set at all: the entire function's **Taylor coefficients**, through their **Hankel
determinants** — nonlinear in the zeros, so the dichotomy does not apply.

**The first adversary test was void** and caught by its own first row: two on-line pairs are 4
points, two quadruples are 8, so the worlds carried 16 and 20 zeros while the prose claimed them
equal. **Law:** the count-preserving property is printed as a number and checked *before* any
instrument is applied. (`rh-quadruple-costs-two-pairs-166` makes the arithmetic a theorem: one
quadruple costs exactly two pairs.)

Rebuilt behind that gate (`branchJ_adversary_first.py` / `.out.txt`), 16 against 16:

    k                 1      2         3         4         5
    separates?        no     YES       YES       YES       YES

**Branch J passes the adversary-first gate branch I was never given.** Two rounds later it is dead.

**At height** (`branchJ_height.py` / `.out.txt`), relative separation, counts gated at every row:

    T        6          12         24         48
    k=2      5.21e-3    4.78e-4    3.78e-5    2.70e-6      ~14x per doubling

**The cause, isolated** (`branchJ_isolate_cause.py` / `.out.txt`). Two causes had been confounded in
every run of every branch: the background grows with height (dilution), or the instrument loses
reach (intrinsic). Hold the background **fixed** at 44 points in both worlds and move only the
adversary:

    adversary T   25         50         100        200
    k=2           2.60e-5    1.66e-6    1.05e-7    6.61e-9      ~16x per doubling

**It is intrinsic, not dilution.** A violation at height `t` is read at a strength falling like
`t⁻⁴` — at constant set size, by counting, by moments of every order, and by nonlinear
determinants alike. That is one cause behind three branch failures, and it is the same `t⁻⁴` branch
I measured on negative moments by an entirely different route.

**What this costs the campaign:** every further instrument in these families is already refuted.
The next one must read a zero at a strength **independent of its height** — and nothing the
campaign owns does.

## Rounds 36-41 — BRANCH K: the obstruction was the coordinate, and the first height-stable instrument

The isolated obstruction demanded an instrument reading a zero at a strength **independent of its
height**. The object supplies its own scale: mean spacing `2π/log(t/2π)`, which *shrinks*. So a
fixed displacement is a **growing** feature in spacing units (`branchK_s.py` / `.out.txt`, spacing
formula controlled against measured gaps to within 2% at four heights):

    t          25        100       1e3       1e4       1e6       1e9
    raw t⁻⁴    1.0       3.9e-3    3.9e-7    3.9e-11   3.9e-19   3.9e-31
    unfolded d 0.0220    0.0440    0.0807    0.117     0.191     0.301

**Kernel-sealed** (`rh-unfolding-reverses-decay-167b`): that growth is strictly monotone in the
height at every fixed displacement — a direction, not a sample.

**First attempt failed, and worse than raw** (`branchK_t.py` / `.out.txt`). Unfolding the *height*
and reusing branch J's reader decayed ~600x per doubling against raw's 16x. Flaw named rather than
concluded away: it rescaled one coordinate and left the other, a **shear**.

**Then the fix** (`branchK_u.py` / `.out.txt`): divide **both** coordinates by the same local
spacing — a **similarity**, not a shear — centred on the adversary. Counts gated, background fixed:

    T           25        50        100       200
    similarity  1.1e-2    1.27      0.144     0.151      does not decay
    raw         2.6e-5    1.7e-6    1.1e-7    6.6e-9     4000x collapse
    shear       4.7e-3    7.3e-6    7.4e-8    1.5e-9     worse still

Non-monotone, two values above 1 — the signature of a reference determinant near zero. So it was
**audited before being believed** (`branchK_v.py` / `.out.txt`), at two truncations and three
precisions:

    T       |ref det|    |gap|      relative
    25      25.275       0.28755    0.0114
    50      0.22676      0.28834    1.272
    100     2.3351       0.33577    0.1438
    200     2.2698       0.34364    0.1514

**Every reading identical to eight figures across all three numerical settings** — not noise. The
**absolute gap is stable and slightly rising** (0.2875 → 0.3436 across an eightfold rise in
height); the wobble was entirely the reference determinant wandering. The relative normalizer is
retired as the misleading statistic.

**This is the campaign's first instrument whose signal does not weaken with height** — exactly what
the isolated obstruction demanded, and the difference from the failed version is one design
choice: a similarity instead of a shear.

**What it is not:** four heights, one displacement, one background, **synthetic worlds of on-line
integer heights**. Nothing has been run against the actual zeta zeros.

## Rounds 43-45 — on the object, and then the control that killed it

**On the object** (`branchK_on_the_object.py` / `.out.txt`): windows of twenty *actual* zeta zeros,
one pair replaced by a count-preserving quadruple, counts gated:

    T          30         80         150        250
    |gap|      0.00114    0.425      0.184      0.387      no systematic decay
    |ref|      4.10       3.70       5.52       5.09       reference stable

So the escape from the `t⁻⁴` obstruction is **not** an artifact of the synthetic ladder. The
mechanism is kernel-sealed too (`rh-similarity-preserves-ratio-168`): a common divisor preserves
ratios, a one-sided divisor does not — which is exactly why the similarity worked where the shear
failed.

**Then the null control** (`branchK_null_control.py` / `.out.txt`). Build world B a second way:
same count, same neighbourhood, same rearrangement — but **every point stays on the line**.

    T                    30         80         150        250
    violation |gap|      0.00114    0.425      0.184      0.387
    null      |gap|      0.00109    0.375      0.120      0.288
    ratio                1.04       1.13       1.54       1.34

**The instrument reads rearrangement, not displacement.** A world with no violation in it produces
a gap of the same order. Every gap this branch reported is uninterpretable as detection.

**SC42.** The branch built the instrument, measured it at height, audited its numerics across three
settings, ran it on the object, and banked it as the campaign's first surviving reader — across
**nine rounds** — without once comparing it to a world where nothing leaves the line. **Law:** an
instrument's *first* test is the null world. Before the adversary, before height, before any audit.
Every property measured on an instrument that cannot tell a violation from a rearrangement is a
property of nothing.

**RR64:** the reading of the gap as displacement detection is retracted. What survives: the height
stability itself, the sealed similarity mechanism, the sealed monotone unfolding, the isolated
coordinate diagnosis.

## Where the campaign actually stands

**Stability without selectivity.** Every instrument has been one or the other:

| | selective | stable in height |
|---|---|---|
| counting, moments, determinants (raw) | yes | **no** — `t⁻⁴` |
| similarity-rescaled reader | **no** — null ≈ violation | yes |

Never both at once. That is the campaign's real position, and it is sharper than anything it held
before this epoch.

## Rounds 47-48 — selectivity, quantified

The natural guess was that the trade-off follows from what the epoch already sealed: a common
divisor preserves ratios (`168`), so a similarity should rescale the violation gap and the null gap
by the same factor and leave selectivity **invariant** — which would mean no rescaling could ever
buy it.

**The prediction is refuted** (`branchK_selectivity.py` / `.out.txt`), at three of four heights:

    T           30        80        150       250
    raw         1.044     1.095     1.066     1.217
    rescaled    1.044     1.134     1.537     1.343

The rescaled reader is modestly *more* selective. The rescaling is not a similarity of the whole
configuration once a nonlinear reader and a translation are applied.

What survives is a number, and it is the sharpest statement of the campaign's position yet:

> **In both coordinates, a genuine violation exceeds a pure on-line rearrangement by between 4%
> and 54%. No reader this campaign owns separates them by more than a factor of 1.5.**

**Kernel-sealed consequence** (`rh-weak-selectivity-needs-repeats-169`, banked at *low* honest
weight — its content is nearly arithmetic and the ledger says so): a reading bounded by 1.5x the
null never crosses a threshold set above that multiple. **No single reading decides anything.** Any
positive result from these instruments must rest on many readings, and the campaign has not built
an aggregate.

**Target: OPEN.**

---

## EPOCH 30 CLOSED — 50 rounds, absolute 948-997

**The arc.** Epoch 29 closed sealing every counting instrument blind to a size-preserving
violation. Epoch 30 opened by obeying epoch 29's last law first — test the instrument against a
constructed adversary *before* characterizing it — and that one discipline decided the whole epoch.

**What was proved.**

| result | status |
|---|---|
| `discriminant = -16 d²t²` — the smallest modeled violation is realizable **only on the critical line** | derived symbolically, kernel-sealed (`154`), unconditional at the size used |
| the obstruction is **additive over quadruples** — lifts to every adversary size | symbolic, conditional on general uniqueness |
| a size-only quantity cannot separate equal-size sets | kernel-sealed (`152`, epoch 29) |
| a weight symmetric in the real part **factors through `(Re-½)²`** | kernel-sealed (`165c`) |
| a height-only weight is **blind to the adversary** | kernel-sealed (`164`) |
| unfolded displacement **grows monotonically** in height | kernel-sealed (`167b`) |
| a common divisor preserves ratios — why similarity worked and shear failed | kernel-sealed (`168`) |

**What was diagnosed.** The `t⁻⁴` decay that killed three independent instrument families
(counting, moments of every order, nonlinear determinants) was isolated to be **intrinsic, not
dilution** — measured at constant set size — and then shown to be a property of the **coordinate**,
dissolvable by rescaling both axes at the object's own local spacing.

**What was retracted.** The epoch's headline. The height-stable reader was built, measured, audited
at three numerical settings, run on the actual zeta zeros, and banked as the campaign's first
surviving instrument — across nine rounds — before anyone compared it to a world where **nothing
leaves the line**. The null produces gaps of the same order. **RR64.**

**Where it ends:** *stability without selectivity.* Raw readers are selective and decay like `t⁻⁴`;
the rescaled reader is stable and cannot tell a violation from a rearrangement. Quantified: **no
reader separates them by more than a factor of 1.5**, so no single reading decides anything.

**Self-accounting:** 5 self-convictions, 4 self-audits, all discharged. **11 laws written**, the
sharpest being *an instrument's first test is the null world — before the adversary, before height,
before any audit.* **2 receipts banked VACUOUS** by the campaign against itself (one a tautology
that repeated a disease convicted 17 rounds earlier, with a law already written against it), **1
banked at explicitly LOW weight**, **1 headline retracted 4 rounds after it was made.**

**Target: OPEN.** No fact about the zeta function was established. The honest product of 50 rounds
is one unconditional obstruction theorem about a modeled violation, seven kernel seals, a diagnosis
that dissolved a three-branch failure, and a measured ceiling on how well anything the campaign owns
can see what it is looking for.
