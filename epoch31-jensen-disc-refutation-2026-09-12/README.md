# Epoch 31 — zeta-specific formal coordinates and a kernel-checked one-disc RH refutation certificate

**Author:** Jared Wilder  
**Date:** 2026-09-12  
**Status:** exact formal falsification / zero-detection instruments; **none has fired; RH remains open**  
**Novelty boundary:** Jensen's formula and circle-average zero detection are classical. No novelty claim is made for that underlying analytic identity. The contribution of this epoch is the explicit binding to Mathlib's actual `riemannZeta` / `completedRiemannZeta` objects, the finite-window displacement coordinate, the certificate architecture, the quantitative witness geometry, the certification plumbing, and the surrounding audit/falsifier estate.

## 1. Terminal one-disc theorem

The exported kernel-checked theorem `rh-full-refutation-criterion-restated-225` proves:

Let `R,a : ℝ` and `c : ℂ`. Assume

\[
0<R,\qquad R<a,\qquad a+R<\frac12,
\qquad \Re c=\frac12+a.
\]

If

\[
\operatorname{circleAverage}_{|z-c|=R}
\log|\Lambda(z)|
\ne
\log|\Lambda(c)|,
\]

where `Λ` is Mathlib's `completedRiemannZeta`, then there exists `z : ℂ` such that

\[
\boxed{
\zeta(z)=0,\qquad
0<\Re z<1,\qquad
\Re z\ne\frac12.
}
\]

Thus a single rigorously nonzero disc excess in one admissible off-line disc is a direct certificate refuting RH and **proves the existence of** an offending zeta zero in the open critical strip.

That wording is deliberate: the Lean theorem is an existential mathematical theorem. It does **not** numerically output the coordinate of the witness zero.

The exported terminal theorem is kernel checked with only the standard recorded Mathlib axioms

`Classical.choice`, `Quot.sound`, `propext`.

There is no `sorry` in the sealed theorem.

## 2. The other zeta-specific result of the 100-round run: a finite-window displacement coordinate

The Jensen-disc branch is not the only surviving result of the epoch. Earlier rounds built a second exact zeta-bound coordinate from the squared horizontal displacement of zeros in symmetric finite windows of the open strip.

The exported kernel-checked chain includes:

- `rh-zeta-window-first-moment-unconditional-192` — the signed first horizontal moment of the zeros in every symmetric finite window is exactly zero, unconditionally;
- `rh-zeta-aggregate-bound-localises-zeros-199` — if the squared-displacement aggregate is at most `ε`, every zero in the window lies within `√ε` of the critical line;
- `rh-positive-aggregate-refutes-200` — a positive aggregate gives an off-line zero;
- `rh-zeta-window-equivalence-201` — aggregate `=0` iff every zero in the window is on the line;
- `rh-quantitative-refutation-203b` — aggregate `≥ε` forces a zero displaced by at least `√(ε/N)`;
- `rh-aggregate-monotone-in-height-204` — the aggregate is nondecreasing as the symmetric window grows;
- `rh-global-equivalence-205` — RH is equivalent to vanishing of the squared-displacement aggregate for every symmetric finite window in the open strip;
- `rh-one-positive-reading-kills-it-207` — one strictly positive reading at one height refutes RH.

Supporting seals include the finiteness of the zeta-zero set in each compact window, equality of `riemannZeta` and `completedRiemannZeta` zero sets in the relevant open-strip region, reflection pairing, and quantitative displacement lemmas.

This is an exact **reduction / coordinate**, not a new zeta bound. It explains a real asymmetry: refutation needs one certified positive value; affirmation would require a new mechanism forcing all such nonnegative readings to vanish.

## 3. The exported Jensen-disc formal chain

The terminal assembly is supported by the following kernel-checked links from the export:

- `214e` — transports Mathlib's circle-average law to `completedRiemannZeta` on an admissible closed ball;
- `215` — a completed-zeta zero in the open strip gives a `riemannZeta` zero;
- `216` — nonzero disc excess exhibits a zeta zero in the disc;
- `217c` — an off-line disc with offset exceeding radius cannot contain a critical-line zero;
- `218c` — the open-strip geometry follows from `0<R`, `R<a`, `a+R<1/2`;
- `219b` / `225` — negative and positive assembled refutation forms;
- `220b` — a zero-free disc has **exactly zero** excess;
- `222` — Jensen identifies the excess with the weighted divisor sum;
- `223e` / `224b` — Jensen terms are nonnegative and the geometric log factor at an interior noncenter point is strictly positive.

The complete exported source/receipt corpus is published in `EPOCH31-SOURCE-PACKET-2026-09-12.tar.gz`; see `SOURCE-PACKET.md`.

## 4. Post-export strengthening: quantitative witness geometry and GAP905 closure

The immutable checkpoint recorded `GAP905` as open. It is now closed **post-export**, without rewriting the historical checkpoint.

GitHub Actions run `34740781742`, against pinned Mathlib commit `55a449c5f283959116e88a56660d122ec4172f98`, kernel-checks all four public probes:

1. `Epoch31QuantitativeDisc.lean` — completed-zeta quantitative disc witness;
2. `Epoch31QuantitativeZetaDisc.lean` — direct `riemannZeta` quantitative disc witness;
3. `Epoch31Gap905.lean` — a genuine interior analytic zero carries a strictly positive Jensen term;
4. `Epoch31Gap905Full.lean` — an interior zero, with the exact center/nonzero/analytic hypotheses stated in the theorem, forces **strictly positive circle-average excess**.

Together with exported theorem `220b`, the formal detector now has the useful two-sided mathematical behavior under its exact domain hypotheses:

\[
\text{zero-free closed disc}\Longrightarrow\text{excess}=0,
\]

while

\[
\text{interior zero}\Longrightarrow\text{excess}>0.
\]

The quantitative probes also localize any witness zero horizontally:

\[
\boxed{
a-R\le \Re z-\frac12\le a+R,}
\]

so an admissible firing proves displacement at least `a-R>0` from the critical line.

This strengthens the certificate. It still does not provide a firing or a global RH bound.

## 5. Formal-coverage accounting

A direct scan of the final exported Epoch-31 cable directory gives:

- **85** Lean theorem attempts in the Epoch-31 numbering range;
- **52 `KERNEL_CHECKED`**;
- **33 `KERNEL_FAILED`**;
- **22** source files directly mentioning `riemannZeta`;
- **27** directly mentioning `completedRiemannZeta`;
- **17** directly mentioning `Real.circleAverage`.

The larger campaign close counted **265 receipts, 190 `KERNEL_CHECKED`, 74 `KERNEL_FAILED`** across the accumulated target state. Those are different denominators and should not be conflated.

The failed Lean attempts remain in the raw packet for audit history; they are not promoted as theorems.

## 6. What the numerical scanner can and cannot currently certify

The theorem is exact. The current scanner is **not yet a rigorous firing engine**.

Epoch 31 contains three distinct computational layers:

1. `branchP_interval_zeta.py` — an outward-rounded Euler–Maclaurin pointwise enclosure for `zeta(s)`; calibration contains the library value on all tested probes and includes a poison arm that refuses deliberately falsified claims;
2. `branchP_certified_integral.py` — a certified interval calculation for an easier rectangular/integral subproblem;
3. `branchQ_disc_detector.py` / `branchQ_scan.py` — high-precision numerical circle-average instrumentation using ordinary quadrature.

The third layer is not a proof-producing enclosure of the entire Jensen excess.

The exact theorem `220b` makes this distinction decisive:

\[
\text{zero-free disc}\Longrightarrow\text{excess}=0
\]

**exactly**.

Therefore the tiny nonzero readings observed on clean discs are quadrature error, not weak evidence of hidden zeros. A genuine firing requires an interval enclosure of the full circle-average excess whose interval excludes zero.

## 7. A second disc asset: integrating excess counts enclosed zeros

Late rounds also derived a gapless zero-counting construction by integrating the Jensen excess over disc centers. For a single zero the center-domain integral has the position-independent value

\[
\int_{|c-u|<r}\log\frac r{|c-u|}\,dc=\frac{\pi r^2}{2}.
\]

The epoch kernel-sealed the radial part:

- `rh-per-zero-weight-splits-211` — the radial weight decomposes into elementary logarithmic terms and is nonnegative;
- `rh-radial-weight-integral-212b` — the truncated radial integral has the exact closed form with leading factor `r²/4`;
- `rh-correction-vanishes-213` — the correction vanishes as the inner cutoff tends to zero.

The full planar counting constant still carried exported gap `GAP904`: the angular `2π` / polar-coordinate assembly was not sealed in that run. The numerical translation-invariance control approached the predicted `πr²/2` constant from two different planted-zero placements as the grid refined.

This route is therefore a **partially formalized zero-counter**, not a closed zeta theorem, and is preserved at that exact status.

## 8. Why the instrument is asymmetric

Refutation is existential. One certified off-line disc firing is enough.

Affirmation is global. Showing that many accessible discs have zero excess does not prove RH; all currently affordable scans lie inside already verified zero territory, and an identity evaluating a zero aggregate does not supply the new bound required by RH.

This is the live bottleneck recorded in Epoch 31 as **BN216**:

> the epoch produced exact identities and formally correct local refutation certificates; RH still requires a new inequality or structural bound that does not assume the conclusion.

That is the correct separation between an exact **falsifier / detector** and a proof of the universal statement.

## 9. The negative ledger is part of the result

Epoch 31 contains **eleven retractions**, retained in the checkpoint and ledger instead of silently erased.

Among them:

- a selectivity headline was killed because its comparison world violated the functional equation;
- a detection-threshold table was recognized as quadrature error rather than detector signal;
- a library capability census based on name-search was retracted after directory inspection found Mathlib's Jensen formula;
- several numerical reach claims were retracted after blind testing exposed hidden dependence on supplied zero ordinates;
- `DC903` was retracted because an implication and its contrapositive had been counted as two independent directions;
- `K984` was killed only when the third scheduled blind-height measurement arrived: the error jumped by a factor of about **108** from the `T=60` result to the `T=100` result.

The standing procedural lesson is explicit in the source record: a verdict waits for the last scheduled measurement, and failed routes remain available so later work does not rediscover them.

## 10. Export integrity and source authority

The supplied session export passes byte-level archive integrity and artifact closure. Its top-level semantic-state flag is false because the semantic reducer does not recognize several forms emitted in this epoch, including retraction/decision forms, and therefore cannot resolve one projected retraction target.

No raw data is missing.

For this release the authority order is:

1. raw theorem source + kernel cable receipt;
2. raw transcript / checkpoint / ledger;
3. derived semantic projection only where the reducer parsed the relevant forms.

See `VERIFY-AUDIT.md` and `SOURCE-PACKET.md`.

## 11. Published files

- `RH-CHECKPOINT-EPOCH31.md` — immutable exported handoff, including the state before post-export GAP905 closure;
- `RH-EPOCH31-LEDGER.md` — detailed round ledger and retractions;
- `FORMAL-COVERAGE.md` — exported cable theorem IDs and formal status;
- `EPOCH31-SOURCE-PACKET-2026-09-12.tar.gz` — all 85 exported Lean attempts, all 85 cable receipts, source integrity records, and selected actual computational artifacts;
- `SOURCE-PACKET.md` — packet contents and hashes;
- `QUANTITATIVE-DISC-WITNESS.md` — post-export quantitative formal witness;
- `formal-probes/epoch31-quantitative-disc/` at repository root — live pinned-Mathlib CI probes, including the now-closed GAP905 full theorem;
- selected interval and scanner programs/outputs from the actual epoch.

## 12. What is not claimed

This release does **not** claim:

- a proof or disproof of RH;
- that any scanned clean disc fired;
- a certified circle-average numerical excess;
- a numerical coordinate extractor from the existential Lean theorem;
- novelty of Jensen's formula;
- that finite verified-height scanning advances the universal affirmative direction;
- that the 33 failed exported Lean attempts are theorems;
- that `GAP904`'s full planar zero-counter assembly was sealed in the epoch.

It records something narrower but real: **multiple exact zeta-specific coordinates, a kernel-checked local falsifier/detector against Mathlib's actual zeta objects, a post-export quantitative localization theorem, a post-export formal closure of the interior-zero ⇒ positive-excess direction, certification infrastructure, and an explicit self-correction ledger.**