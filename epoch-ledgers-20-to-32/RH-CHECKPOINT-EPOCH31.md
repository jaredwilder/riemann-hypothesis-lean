# RH — CHECKPOINT AFTER EPOCH 31 (absolute rounds 997–1084)

**Read this first. Then `RH-EPOCH31-LEDGER.md` (436 lines) for the detail, and
`RH-CHECKPOINT-2026-09-12.md` for epochs 29–30.**

`TARGET_VERDICT: OPEN.` Nothing in epoch 31 established a fact about the location of any zero.

---

## 1. WHAT CHANGED

The rank-1 obstruction epoch 30 handed over — **BN211: no reader separates a violation from an
on-line rearrangement by more than 1.5** — is **dissolved**, twice over, and every instrument
obstruction raised in its place has been dissolved too.

**58 new receipts** (181 → 239 for this target). All `KERNEL_CHECKED` unless noted; axioms
`Classical.choice, Quot.sound, propext`; no admissions.

---

## 2. THE TARGET, SEALED IN A NEW COORDINATE (bind to `riemannZeta`, not a surrogate)

- `rh-global-equivalence-205` — **RH ⟺ the squared displacement sum over the zeros of every
  symmetric window of the open strip vanishes.** Unconditional, no hypotheses.
- `rh-zeta-window-first-moment-unconditional-192` — for every `T` the zeros below `T` in the open
  strip form a finite set whose *first* moment is exactly 0, **whether or not RH holds**.
- `rh-one-positive-reading-kills-it-207` — one strictly positive aggregate at **one** height
  refutes RH.
- `rh-quantitative-refutation-203b` — aggregate `≥ ε` exhibits a zero displaced by `≥ √(ε/N)`.
- `rh-zeta-aggregate-bound-localises-zeros-199` — aggregate `≤ ε` puts every zero within `√ε`.
- `rh-aggregate-monotone-in-height-204` — the aggregate is nondecreasing in `T`: **that is why
  refutation costs one height and affirmation costs all of them.**

## 3. THE INSTRUMENT THAT SURVIVES — USE THIS ONE

**The disc detector.** `rh-circle-average-excess-exhibits-a-zero-209b`: if the circle average of
`log‖f‖` differs from `log‖f(c)‖` for `f` analytic on the closed ball, **`f` has a zero in the
ball**. Proof is one line from Mathlib's own `AnalyticOnNhd.circleAverage_log_norm_of_ne_zero`.

- **takes no zero location, no null world, no comparison configuration** — the comparison value
  is the function's own value at the centre;
- a disc with `a > r` (centre abscissa `1/2 + a`) **can never contain an on-line zero**;
- measured: clean discs `0 … 9.8e-9`; a disc swallowing the first zero returns **`log 2` exactly**,
  in two different geometries with the same radius-to-distance ratio;
- blind scan, 1001 discs, band `[10,20]`: largest **positive** excess `3.76e-11`;
- margin law: a tenfold smaller margin costs ~16× the nodes — **a price, not a limit**;
- integrating the excess over the **centre** counts zeros gaplessly, constant `πr²/2` per zero
  (radial factor `r²/4` sealed; only the angular `2π` unsealed, `GAP904`, parked with route);
- full cost: `~H/d²` evaluations to search displacement `d` over height `H`.

**Also built:** a rigorous Euler–Maclaurin **interval enclosure of ζ** (`branchP_interval_zeta.py`)
— contains the library value at 6/6 probes, radii `1.9e-34 … 9.5e-16`, with a poison arm that
refuses 3/3 falsified claims. First certified integral of the campaign: `branchP_certified_integral.py`.

---

## 4. WHY NONE OF IT MOVES THE TARGET — **BN216**

Every family opened reduces RH to a statement of **identical** difficulty:

| family | where it lands |
|---|---|
| boundary contour | the aggregate's vanishing **is** RH; nothing bounds it but RH |
| explicit formula | crossed the domain mismatch (verified to `1e-25`); beyond it is a sign condition over a function space |
| Li-type positivity | positive to order 60 at two agreeing precisions — a finite computation; only a **negative** value would carry force |
| heat flow (BN214) | the aggregate is **sealed blind to multiplicity**, and the estate's terminal arrow *is* a multiplicity statement |
| certification | the affirming output lands inside the already-verified region — redundant compute |

**Every reachable height is inside the verified region.** The detector's only non-redundant
outcome is a positive excess, and none has been produced.

---

## 5. EIGHT RETRACTIONS — DO NOT RE-DERIVE THEM

1. selectivity 421 — measured against a null the functional equation forbids
2. the detection-threshold table — it measured quadrature error at 30 digits
3. "the identity is classical" — a model lead; prior art is **UNKNOWN, not cleared**
4. "all but finitely many zeros of `H_t` real and simple" — the frame is a *threshold* statement
5. BN215 — called a quantified family a limit, one round after stating it
6. the on-line reader's `1e-12` — an artifact of being handed the ordinates
7. the blind capability of `3e-2` — a property of an unpanelled grid
8. the depth-cap report as a zero localiser — the first failing leaf need not contain the zero

**Three separate convictions for a kill condition signed or scaled against the wrong quantity**,
and in each the discriminating quantity was available and unprinted. **Print it.**

**Two convictions for probing the parts instead of the conclusion** — a name search concluded
Mathlib lacked the contour identity; a directory *listing* found `JensenFormula.lean`, and the
whole disc branch came out of it. **List the directory.**

---

## 6. IF YOU ARE PICKING UP THE ATTACK

1. **BN216 is the target.** A bound on the aggregate that does not assume RH is the only thing
   that would move it.
2. **BN214** needs the effective-approximation paper's body; two acquisition passes stored a
   landing page and the literature guard refuses a direct fetch. **`REQUEST Q901` stands.**
3. `TCI-PTS-FROZEN.md`'s post-terminal table licenses a `Λ < t₀` claim its own README and
   campaign contract forbid. **Filed, not edited — a frozen record is changed by its owner.**
4. Carried debt from epoch 30 unchanged: BN177, BN151, BN128, BN126, BN38 … plus epochs 22–28.

`TERMINAL_PACKAGE TP901` filed round 1079. Campaign terminal:
`CLOSURE_REFUSED reason=NO_MACHINE_CHECKABLE_CORE`.

---

## 7. ROUNDS 1085–1097 — THE INSTRUMENT BECAME A THEOREM

Epoch totals, counted from disk at close: **265 receipts, 190 KERNEL_CHECKED, 74 KERNEL_FAILED**
(opened at 181 / 139). Eighty-four receipts, fifty-one seals.

**The terminal object — `rh-full-refutation-criterion-restated-225`:**

> Given `0 < R`, `R < a`, `a + R < 1/2`, and a centre `c` with `c.re = 1/2 + a`, if the circle
> average of `log‖Λ‖` over that circle differs from `log‖Λ(c)‖`, **then there exists `z` with
> `ζ(z) = 0`, `0 < z.re < 1`, and `z.re ≠ 1/2`.**

Three inequalities a reader checks by eye, one identity fixing the centre, one number a machine
computes — and the conclusion *exhibits* the counterexample rather than negating RH, so no
vacuity escape exists. The chain beneath it, each link kernel-sealed this epoch:

| receipt | link |
|---|---|
| `214e` | the circle-average law transported onto `completedRiemannZeta` |
| `215` | a completed zero in the open strip is a `ζ` zero |
| `216` | detector → a `ζ` zero in the disc |
| `217c` | a disc offset further than its radius cannot hold an on-line zero |
| `218c` | the strip hypothesis discharged by three real inequalities |
| `219b` / `225` | the assembly, negative and positive form |
| `220b` | converse: **no zero ⇒ excess exactly zero** |
| `222` | **the excess IS the zero count** (Jensen, trailing coeff = value at centre) |
| `223e` / `224b` | every Jensen term `≥ 0`; strictly `> 0` at an interior zero off-centre |

**Consequence for the whole epoch's numerics:** `220b` proves a zero-free disc has excess
*exactly* zero. Therefore every nonzero reading on a clean disc — the `9.8e-9` worst case, the
`3.76e-11` blind-scan extreme — is **quadrature error and nothing else**. The floor is a price.

## 8. TWO MORE RETRACTIONS (nine and ten this epoch)

9. **`DC903`, "the excess is a two-sided indicator."** Wrong: `no zero ⇒ equality` and
   `inequality ⇒ zero` are the *same implication*, one being the contrapositive of the other.
   I counted one implication twice by reading a contrapositive as a converse. `K990` never used
   the phantom direction, so the refutation criterion was untouched.
10. **`K994`, "the obstacle is the divisor's bundled order."** Wrong: the lemma applies pointwise
    exactly as written. All four failures were **one namespace path** — `divisor_nonneg` lives
    inside `namespace MeromorphicOn`, which its own source line does not show.

**Third conviction this epoch for diagnosing from the part already looked at.**
**Rule forged:** when a name is reported missing and the source shows it present,
**read the enclosing namespace before building a theory of the failure.**

## 9. WHAT REMAINS, EXACTLY

- **`BN216`** — untouched, and `222` shows why: the excess has a *closed form*. A formula that
  evaluates the zeros in a disc tells you what is there once you look. It is an identity, and the
  target needs a **bound**.
- **`GAP905`** (completeness — a disc containing a zero must alarm): two named remainders, the
  divisor's strict positivity at an isolated zero, and bounding a finsum below by one term. It
  would strengthen only *null* readings, which the verified region makes redundant.
- **`GAP904`** (the counter's `2π`), **`REQUEST Q901`**, prior art **UNKNOWN**, the frozen-record
  defect — all as in §6.

**`TARGET_VERDICT: OPEN.`** The machine can now refute RH from one disc with a kernel-sealed
theorem. It has no reading that fires, and no bound that does not assume what it wants to prove.

---

## 10. ELEVENTH RETRACTION — THE BLIND HEIGHT LAW IS DEAD

The third height of the blind-reach probe landed after the round that reported it. Full table,
fixed panel width 1.0, blind placement:

| T | panels | Q(T) blind | \|error\| |
|---|---|---|---|
| 30 | 29 | -0.000001056403 | 1.056e-06 |
| 60 | 59 | 0.000000388867 | 3.889e-07 |
| 100 | 99 | -0.000042066562 | **4.207e-05** |

Ratios: `30→60` = **0.37**, `60→100` = **108.18**.

**`K984` is RETRACTED.** It read the first two heights as "the error is governed by the panel
width, not the height" and recorded them honestly as a *pair, not a law* — and the pair was the
misleading half. The falsifier as written (DEAD IF it grows faster than linearly) **KILLED**:
a 1.67x height increase multiplied the error by 108.

**What survives:** the rectangle reader's calibration (exact to 1e-13 when told the ordinates),
and the sealed statements of branches L and Q, which never depended on blind reach scaling.
**What dies:** any claim that the blind rectangle reader could be pushed to heights beyond the
verified region. It cannot. `BN216` is unaffected — it was never the reason branch L was held.

**This is the fourth conviction of the epoch for reporting a verdict before the measurement that
decides it returned.** The falsifier was correctly written at birth, correctly executed, and
correctly reported KILLED. The defect was reporting SURVIVED on two of three points.
