# RH — EPOCH 31 LEDGER (branch L, the boundary reader; branch M, the arithmetic side)

**Absolute rounds 997–1037. Written round 1038. `TARGET_VERDICT: OPEN`.**

Read this with `RH-CHECKPOINT-2026-09-12.md`, which covers epochs 29–30. Nothing here
establishes a fact about the location of any zero. What it produces is a complete, sealed
chain from boundary data to the target on a finite window, and a precise statement of why
that chain carries no force.

---

## 0. THE ONE-LINE STATE

The rank-1 obstruction epoch 30 handed over (BN211: no reader separates a violation from an
on-line rearrangement by more than 1.5) is **dissolved**. The reader built here separates by
`6.3e10` on planted worlds, is height-stable to `4e-13`, has no detected intrinsic floor, and
reads zero on zeta to twelve decimals. The chain from that reader to the target is
kernel-checked end to end. The chain is a faithful **restatement** of the target and is
therefore exactly as hard as it.

---

## 1. THE OBJECT

For a rectangle with left edge `a`, right edge `b`, height `T`, Littlewood's lemma gives

```
L(a,T) = int_0^T log|f(a+it)|dt - int_0^T log|f(b+it)|dt
       + int_a^b arg f(sigma+iT) d sigma - int_a^b arg f(sigma) d sigma
       = 2*pi * sum_{beta > a, 0 < gamma < T} (beta - a)
```

Integrating **in the left edge** turns the first moment into the second:

```
Q(T) := (2/pi) * int_{1/2}^{b} L(a,T) da = sum_{gamma < T} (beta - 1/2)^2
```

and differencing L twice in the left edge returns the **whole horizontal marginal**, not one
of its moments. No zero location enters any of these expressions.

---

## 2. WHY EVERY EARLIER READER FAILED — SEALED

`sum (beta - 1/2)` over a reflection-closed family is **identically zero**, whatever the zeros
do. Kernel-checked twice, once in general and once with a witness family lying entirely off
the line:

| receipt | statement | axioms |
|---|---|---|
| `rh-reflection-first-moment-170` | first moment of a reflection-closed family vanishes | standard 3 |
| `rh-reflection-first-moment-witness-171` | a two-element family at 0.3 and 0.7, both off the line, still sums to zero | standard 3 |

That is seals 152/162/164/165c of epoch 30 in analytic form, and it is why a rectangle whose
left edge sits left of the line reads the zero count and nothing else.

---

## 3. THE SEALED CHAIN

Every receipt below is `KERNEL_CHECKED`, axioms `Classical.choice, Quot.sound, propext`, no
admissions. Files under `oracle/frontier_formalizer/cable/receipts/`.

| receipt | content |
|---|---|
| `rh-edge-integral-is-square-172b` | the per-zero edge integral is half the squared displacement |
| `rh-square-sum-vanishes-iff-on-line-173` | the squared sum vanishes **iff** every member is on the line |
| `rh-positive-part-edge-integral-174` | the positive-part edge integral, endpoints handled |
| `rh-edge-integral-sum-175` | sum/integral exchange — the arithmetic core of `Q` |
| `rh-no-zero-right-implies-on-line-177` | no member right of the line forces every member on it |
| `rh-window-additivity-178` | the windowed reader is additive over disjoint windows |
| `rh-edge-reader-convex-179c` | the reader is midpoint convex in its own left edge |
| `rh-aggregate-blind-to-multiplicity-180` | the aggregate is **blind to multiplicity** (explicit witness) |
| `rh-reader-slope-counts-181`, `rh-reader-slope-upper-182` | the reader's slope is sandwiched between two counts |
| `rh-completed-zeta-reflection-183` | **first binding to the library's own zeta**: a zero forces a zero at `1-s` |
| `rh-symmetric-window-pairing-185` | over a window symmetric in the ordinate the reflection is an involution |
| `rh-window-closed-and-entire-186b`, `rh-window-compact-187c` | the window is closed, and compact |
| `rh-zeta-zeros-in-window-finite-190` | the zeros in the window are **finite** |
| `rh-strip-zero-sets-agree-191b` | `zeta` and `completedRiemannZeta` have the same zeros where `Re s > 0` |
| `rh-zeta-window-first-moment-unconditional-192` | **unconditional, about the actual zeta**: the displacement sum over the zeros of any symmetric window of the open strip is exactly 0 |
| `rh-one-sided-localization-193` | on a window, the one-sided statement **is** the target |
| `rh-edge-family-suffices-194` | quantifying the edge over `(1/2, infinity)` gives the target with **no limiting process** |

Receipts carrying `sorryAx` are signposts, not seals: `rh-reflection-halving-176` (the
two-part split is mathematically wrong — a member on the line is its own image), and the
`186`, `187`, `187b`, `191`, `184`, `189`, `189b` attempts (stale library names, a defeq
membership, a probe that measured one name).

---

## 4. MEASURED (planted worlds, and zeta)

| quantity | value | receipt |
|---|---|---|
| null spread, exchanged aggregate, two on-line worlds | `3.2e-15` | `branchL_exchanged.out.txt` |
| selectivity at displacement 0.01 | `6.3e10` | same |
| height spread of a fixed displacement | `4.3e-13` | same |
| windowed reader, empty windows | `~1e-15`, selectivity `1.3e12` | `branchL_window.out.txt` |
| marginal recovery, total mass | exact to 6 decimals, atoms to 4 | `branchL_beta_marginal2.out.txt` |
| **on zeta**: aggregate at T = 20/30/40/50 | `0`, `-1e-12`, `4.8e-10`, `1.5e-7` | `branchL_zeta_aggregate.out.txt` |
| **on zeta**: horizontal mass right of the line, T = 30 | `0` to 9 decimals, gate `-9.7e-16` | `branchL_zeta_marginal.out.txt` |
| right-edge term against a von Mangoldt prime sum | agrees, diff falls with truncation | `branchM_arithmetic_edge.out.txt` |

Every zeta reading is inside the verified region: a **threshold**, never a verdict.

---

## 5. RETRACTED THIS EPOCH — DO NOT CITE

1. **Round-one selectivity of 421.** Measured against a single displaced zero, a configuration
   the functional equation forbids. The legal null gives 0.51 — below the 1.5 the epoch
   inherited. Same disease as the epoch-30 headline, one epoch later.
2. **The detection-threshold table (round 3).** It measured the quadrature error at working
   precision 30, not the reader. At 80 digits the reading falls to `-3.6e-5` and keeps falling.
3. **The speaker's reading that the edge-integration identity is classical.** A model lead;
   the prior-art compiler returned `NOVELTY_INADMISSIBLE` (a hypothesis with no measurement
   receipt), 30 records from 2 queries. **Prior art is UNKNOWN, not cleared.**
4. **The model lead that "all but finitely many zeros of `H_t` are real and simple for t > 0".**
   The frame is a *threshold* statement: all zeros are real exactly when `t >= Lambda`.
5. **BN215, the branch's own bottleneck, one round after stating it.** It called the passage
   from edges to the line a limit no finite family reaches. The family is *quantified*: a zero
   off the line names the edge that catches it (`194`).

---

## 6. CONVICTED INSTRUMENT DEFECTS (each cost a round, each now a standing check)

- the two argument legs anchored at independent principal values — dropped the right-edge winding
- a Simpson sum negated against its own substitution
- a cause probe that swept the parameter the suspected cause does not read, returning a
  byte-identical column that would have read as an intrinsic floor
- a falsifier whose verdict turned on a residual it never printed
- a separation predicate scaled to the empty-window null instead of to the wide window's error
- the marginal instrument differencing the **unexchanged** reader on a grid starting **on** the line
- six candidate names probed in one tactic block, which measures one

**The convexity seal (`179c`) is now a free, total acceptance test on any instrument that
differences the reader: every bin mass must be nonnegative.** It convicted the first marginal
instrument on every bin. This is the first time in the campaign that a kernel result convicted
a numerical run rather than the reverse.

---

## 7. THE TWO LIVE OBSTRUCTIONS

**BN216 (this branch).** The chain reduces the target on a window to the vanishing of a
one-parameter family of computable readings. The only exact *second* expression is arithmetic
(the von Mangoldt sum) and it converges only right of `Re s = 1`, while the reading that
carries the target lives at an edge inside the strip. **The obstruction is a mismatch of
domains, not an absence of a second expression.**

**BN214 (the estate's own).** `oracle/library/releases/rh-pts-v1` holds a frozen terminal
chain: PTS (every real zero of `H_t` simple on `(0,0.2]`) implies `Lambda <= 0` implies RH,
with PTS `UNPROVED`. Its own campaign contract marks the load-bearing arrow — every zero
beyond a space bound real and simple for `t >= t0` — `UNPROVED` for any new `t0` until a
barrier-scale computation at `x ~ 10^10` exists. **The contour aggregate cannot reach it:
`180` seals the aggregate blind to multiplicity, and that arrow is a multiplicity statement.**
The two families join at the target and separate at the obstruction.

---

## 8. A DEFECT IN ANOTHER PROGRAM'S RECORD, FILED NOT EDITED

`TCI-PTS-FROZEN.md`'s post-terminal table says a finite box `[t0,0.2]x[-X,X]` "yields
`Lambda < t0`, a banked theorem". `RELEASE-README.md` says no new threshold bound is claimed
and that a new `t0` needs barrier-scale control, marked UNPROVED;
`ANATOMY-CAMPAIGN-CONTRACT.md` agrees ("not yet a `Lambda` improvement"). **Two documents
against one.** The frozen table is what a resuming session reads first, and it currently
licenses a claim the same package forbids. Filed as a node of this campaign; a frozen record
is changed by its owner.

---

## 9. IF YOU ARE PICKING UP THE ATTACK

1. **The domain mismatch (BN216) is the whole of it for branch M.** An exact expression for the
   reader at an edge inside the strip, arithmetic in origin, is what force would look like.
2. The estate's fourth attack — an effective-approximation certifier — is the named tool for
   BN214. **Its source paper's body is not on this machine**: two acquisition passes stored a
   landing page, the literature guard refuses a direct fetch, and `REQUEST Q901` stands.
3. The interval-arithmetic certifier in `rh-pts-v1/certifier/` passes all 8 of its own gates
   here today. Building a second multiplicity reader would be rediscovery.
4. Carried from epoch 30: BN177, BN151, BN128, BN126, BN38, BN37, BN29, BN28, BN26, BN25,
   BN24, BN23, BN22, BN21, BN18, BN17, BN16, plus epochs 22–28.

**Prior art on the edge-integration identity is UNKNOWN. No novelty claim is made anywhere in
this ledger.**

---

# ADDENDUM — ROUNDS 1042–1061 (the decision theorems, the enclosure, the blind reader)

## A1. THE CHAIN NOW REACHES THE ACTUAL ZETA FUNCTION

Everything below is `KERNEL_CHECKED`, three standard axioms, no admissions, and binds to
Mathlib's own `riemannZeta` / `completedRiemannZeta` — not to a surrogate family.

| receipt | statement about the object |
|---|---|
| `rh-zeta-window-first-moment-unconditional-192` | for every `T` the zeros of the open strip below `T` form a finite set whose displacement sum is exactly 0 (**unconditional**) |
| `rh-one-sided-localization-193` | on a window the one-sided statement **is** the target |
| `rh-edge-family-suffices-194` | quantifying the edge over `(1/2,∞)` gives the target with **no limiting process** |
| `rh-zeta-aggregate-bound-localises-zeros-199` | aggregate `≤ ε` ⟹ every zero within `√ε` of the line |
| `rh-positive-aggregate-refutes-200` | aggregate `> 0` ⟹ a zero off the line exists |
| `rh-zeta-window-equivalence-201` | aggregate `= 0` **iff** every zero of the window is on the line |
| `rh-quantitative-refutation-203b` | aggregate `≥ ε` ⟹ a zero displaced by `≥ √(ε/N)` |
| `rh-aggregate-monotone-in-height-204` | the aggregate is nondecreasing in `T` |

Supporting seals: `rh-zeta-zeros-in-window-finite-190` (finiteness, composing the sealed
compactness of the window with Mathlib's `IsCompact.inter_riemannZetaZeros_finite` — the
library already had it, which the round-1032 anomaly audit records as caught redundant compute),
`rh-strip-zero-sets-agree-191b` (the two zeta objects share their zeros where `Re s > 0`),
`rh-symmetric-window-pairing-185`, `rh-window-compact-187c`, `rh-generic-edge-avoids-the-zeros-196b`,
`rh-floor-bounds-displacement-197`, `rh-aggregate-sees-one-displacement-198`,
`rh-some-zero-carries-the-average-202b`, `rh-cayley-modulus-reads-the-line-195`.

**Asymmetry, sealed:** the refuting direction costs ONE certified positive number at ONE
height; the affirming direction costs certified vanishing at EVERY height and EVERY edge.

## A2. A RIGOROUS ZETA ENCLOSURE NOW EXISTS ON THIS MACHINE

`rh-first-rung/branchP_interval_zeta.py` — Euler–Maclaurin in `mpmath.iv` complex interval
arithmetic, every Bernoulli number an exact rational, the standard remainder bound.

- contains the library value at 6/6 probes, certified radii `1.9e-34` … `9.5e-16`, including
  on the line at the first zero;
- **poison arm**: with the remainder deleted, the check refuses 3/3 — it can fail;
- interval inputs: dependency growth is **linear** in panel width, constant ≈ 6.5; at width 1
  the enclosure goes UNBOUNDED and is reported as such.

Cost law: a crude rectangle-rule certified integral needs panels inversely proportional to the
accuracy. Its affirming output lands **inside the already-verified region**, so route R914 is
parked `BLOCKED_DIFFICULTY_PRESERVED` as redundant compute. The enclosure survives as a general
tool the estate did not previously own.

## A3. THE READER IS BLIND-CAPABLE, AND THE EPOCH'S OWN READINGS WERE NOT

**Convicted (round 1043):** every zeta reading of rounds 1–41 supplied the instrument with the
object's own zero ordinates. With the list removed the on-line reader returns `-0.46` for a sum
of absolute values — wrong by its own sign. The instrument was never circular in VALUE and
entirely circular in ACCURACY, which is the only thing a measurement has.

**Repaired (rounds 1048–1059):** uniform panels placed in ignorance of every ordinate.

| blind grid at T = 30 | reading (truth is 0) | implied displacement exclusion |
|---|---|---|
| 1 panel | `9.0e-4` | `4.2e-2` |
| 8 panels | `4.4e-5` | `9.4e-3` |
| 30 panels | `-1.1e-6` | `1.5e-3` |

Measured convergence order 1.45 then 2.83. The 30-panel reading is NEGATIVE, which is
impossible for a sum of squares, so its magnitude is an honest estimate of the blind error.
All uncertified: these are statements about the instrument, not yet about the object.

## A4. THE OTHER FAMILIES, EACH REACHING A CLASSICAL WALL

- **Explicit formula (branch M).** Verified here to residuals of `1e-25` between a zero sum and
  an arithmetic sum — a crosscheck independent in definition, algorithm, encoding and
  constructor. It crosses the domain mismatch; what lies beyond is a sign condition over a
  function space.
- **Li-type positivity (branch N).** Computed from Taylor data at `s = 1` with **no zero
  evaluated anywhere**; first coefficient reproduces the published closed form to 18 digits;
  positive at every order through **60** at two working precisions agreeing digit for digit.
  A finite computation — the first row of the standard floor — whose only forceful outcome
  would be a negative value.
- **Flow family (branch K/BN214).** The contour aggregate is sealed **blind to multiplicity**
  (`180`), and the estate's terminal arrow is a multiplicity statement. The two families join
  at the target and separate at the obstruction.

## A5. WHAT IS STILL OPEN AT ROUND 1061

**BN216, rank 1.** Every family reduces the target to a statement of the same difficulty.
Nothing bounds the aggregate except the target.

**BN214.** The estate's flow arrow; blocked on a paper body this machine cannot retrieve
(`REQUEST Q901` stands).

**BN217/BN218.** Blind reach and certification — now cost questions with measured laws, not
capability questions.

## A6. FURTHER RETRACTIONS THIS ADDENDUM

6. **The on-line reader's twelve-decimal reading** (`K949`) — an artifact of being handed the
   zeros. Survives only as: accuracy is governed by the split list.
7. **The blind capability figure of three hundredths** (`K953`) — a property of an unpanelled
   grid, not of the instrument; the panelled blind reach is `1.5e-3`.
8. **BN215**, the branch's own bottleneck, one round after stating it: it called a quantified
   family a limit.

---

# ADDENDUM 2 — ROUNDS 1062–1076: THE DISC DETECTOR

## B1. THE HARVEST THAT CHANGED THE BRANCH

Round 1064 probed the library for "argument principle" and "residue" **by name**, found
neither, and concluded that sealing the contour identity was substantial formalization.
**That census was wrong and is retracted.** Round 1070 *listed the directory* instead and found
`Mathlib/Analysis/Complex/JensenFormula.lean`:

```
theorem MeromorphicOn.circleAverage_log_norm (hR : R ≠ 0) (h₁f : MeromorphicOn f (closedBall c |R|)) :
    circleAverage (log ‖f ·‖) c R
      = ∑ᶠ u, divisor f (closedBall c |R|) u * log (R * ‖c - u‖⁻¹)
        + divisor f (closedBall c |R|) c * log R + log ‖meromorphicTrailingCoeffAt f c‖
```

plus `AnalyticOnNhd.circleAverage_log_norm_of_ne_zero`: **zero-free ⟹ circle average = value at
the centre.** The identity this epoch had been using in rectangle form, unsealed, is in the
library in disc form — kernel-checked, fully general in zeros and poles.

**A capability census that searches for NAMES measures the vocabulary, not the library.** That
is the second time this epoch was caught probing the parts instead of the conclusion.

## B2. THE DETECTOR, SEALED

| receipt | statement |
|---|---|
| `rh-circle-average-excess-exhibits-a-zero-209b` | if the circle average of `log‖f‖` differs from `log‖f(c)‖` for `f` analytic on the closed ball, **`f` has a zero in the ball** |
| `rh-disc-weight-reads-the-line-208` | an off-line zero sits strictly farther from a centre on the line than an on-line zero at the same ordinate, equality **iff** the displacement is 0 |
| `rh-jensen-weights-are-nonnegative-210` | the Jensen weight sum is nonnegative — the **sign law** |

**This detector takes no zero location, no null world, and no comparison configuration.** Its
comparison value is the function's own value at the centre. It therefore dissolves, at one
stroke, BN217 (told-vs-blind), BN219 (comparison world) and GAP903 (unsealed identity) — all in
the disc form.

**Geometry, declared before any run:** a disc of radius `r` centred at abscissa `1/2 + a` with
`a > r` lies strictly right of the line, so it *can never contain an on-line zero*, and it
contains a zero of displacement `d` at ordinate `g` exactly when `(d-a)² + (g-T₀)² < r²`.
Cost law: reaching displacement `d` needs `r < d`, so disc count over a band of height `H`
scales at least as `H/d`.

## B3. MEASURED

| arm | reading |
|---|---|
| clean discs (r = 0.2, abscissa 0.75), 64 nodes | `0`, `1e-31` … worst `9.8e-9` |
| poison disc r = 0.2, zero at half-radius | **`0.6931471806` = log 2 exactly** |
| poison disc r = 0.1, zero at half-radius | **`0.6931471806`** — same ratio, same weight |
| blind search, 1001 discs, band `[10,20]` | largest **positive** excess `3.76e-11` |

The poison value is the weight the sealed identity assigns a zero at half the radius, in *two*
different geometries — a known-answer control, not a coincidence.

## B4. THE SEARCH FIRED, AND WAS CONVICTED

The first scan's kill condition was written on the **absolute** excess and fired at `-7.7e-6`
at the ordinate of the first zero — with the zero sitting *just outside* the disc. The sealed
sign law forbids a negative excess for the true value, so the alarm was instrument degradation
where the circle passes close to an on-line zero, not a detection. **Repaired:** the kill is on
the positive excess alone. Third conviction this epoch for a kill condition signed or scaled
against the wrong quantity.

**BN220 (new):** the detector's floor is not a constant — it is set by how close the circle
passes to an on-line zero. The far-field calibration measured only the easy case.

## B5. WHY THIS IS STILL NOT PROGRESS ON THE TARGET

Every reachable height lies inside the region already verified by published computation, so the
affirming output is **redundant compute** by the estate's own law. The detector's only
non-redundant outcome is a **positive** excess, and none has been produced anywhere.

**BN216 stands untouched:** equality on every disc right of the line is again the target.

---

# ADDENDUM 3 — ROUNDS 1077–1083: FROM DETECTOR TO COUNTER

## C1. THE MARGIN IS A PRICE, NOT A LIMIT

A disc with `a > r` never contains an on-line zero, but reaching small displacements drives the
margin `m = a − r` to zero, and the circle then passes close to on-line zeros. Measured at the
first zero's ordinate, radius fixed at 0.01:

| margin | 32 nodes | 128 nodes | 512 nodes |
|---|---|---|---|
| 0.05 | `5e-26` | `6e-27` | `1e-26` |
| 0.01 | `7e-12` | `2e-25` | `3e-26` |
| 0.003 | `7e-6` | `2e-17` | `5e-25` |
| 0.001 | `1.5e-3` | `3.9e-8` | `1.6e-24` |

**A tenfold smaller margin costs about sixteen times the nodes.** BN220 dissolved.

**Full cost law (BC902):** disc count `~ H/d`, nodes per disc `~ 1/d`, so a blind search to
displacement `d` over a band of height `H` costs `~ H/d²` evaluations — `10^7` for `d = 1e-3`,
`H = 30`. Hours, not years. **And the region it covers is already verified**, so the cost is
affordable and the result would be redundant.

## C2. INTEGRATING THE EXCESS COUNTS THE ZEROS — GAPLESSLY

The scan of round 1074 had coverage gaps: a union of discs is not a rectangle. Integrating over
the **centre** removes them. For a single zero `u`, the centres whose disc contains it form the
disc of radius `r` about `u`, and

```
∫_{|c-u|<r} log(r/|c-u|) dc = ∫_0^r log(r/ρ)·2πρ dρ = π r² / 2
```

— a constant **independent of where the zero is**. Hence

```
∫∫ excess(c) dc = (π r² / 2) × (number of zeros the region fully surrounds)
```

Measured on a planted zero: ratio to `πr²/2` = `0.942`, `0.985`, `0.998` as the grid refines,
**identical for two different zero placements** (an unrequested translation-invariance control).

## C3. THE COUNTING CONSTANT, SEALED EXCEPT FOR ONE FACTOR

| receipt | statement |
|---|---|
| `rh-per-zero-weight-splits-211` | the radial weight splits as a difference of logarithms and is nonnegative throughout the disc |
| `rh-radial-weight-integral-212b` | `∫_ε^r (ρ log r − ρ log ρ) dρ = r²/4 − (ε²/2·log r − ε²/2·log ε + ε²/4)` |
| `rh-correction-vanishes-213` | that correction tends to 0 as `ε → 0`, from the library's own continuity of `x ↦ x log x` |

So the **radial factor is `r²/4` as a theorem**. `GAP904` is reduced to the angular factor of
`2π` — a polar-coordinate change no receipt here carries.

## C4. THE THIRD KILL-CONDITION CONVICTION

The first scan's kill was written on the **absolute** excess and fired at `-7.7e-6` at the first
zero's ordinate, with that zero *outside* the disc. The sealed sign law
(`rh-jensen-weights-are-nonnegative-210`) forbids a negative excess for the true value, so the
alarm was near-line degradation, not a detection. Repaired to the positive excess alone; the
repaired scan over 1001 discs returned a positive-side extreme of `3.76e-11`.

**Three convictions this epoch for a kill condition signed or scaled against the wrong
quantity, and in each the discriminating quantity was available and unprinted.**

## C5. THE TERMINAL PACKAGE

`TERMINAL_PACKAGE TP901` is filed (round 1079) with `FINAL_BOTTLENECK BN216`, five dead routes
each with its killing reason, `COUNTEREXAMPLES NONE`, and the campaign terminal
`CLOSURE_REFUSED … NO_MACHINE_CHECKABLE_CORE`. **`TARGET_VERDICT: OPEN`.**
