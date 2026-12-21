# 100-round RH final release — estate index

**Author:** Jared Wilder  
**Date:** 2026-09-12  
**Repository:** `jaredwilder/riemann-hypothesis`  
**Status:** public research release; **RH remains open**

This is the public index for the 100-round final ingestion and the immediately adjacent estate-recovery work. It exists to prevent two opposite errors: treating every exact auxiliary theorem or formal certificate as though it solved RH, and treating a large body of proved, falsified, formalized, and reusable mathematics as though it were worthless because RH itself remains open.

The correct state is between those caricatures. There is **no proof or disproof of RH and no new off-critical zeta zero**. There is, however, a substantial formal-certificate and reduction estate, several exact auxiliary theorems, working numerical/certification infrastructure, and an unusually explicit negative/retraction record. Those are published here at their actual strength.

---

## 1. Source closure and provenance

The supplied final session export was ingested from the raw archive rather than from a prose summary.

Source session-export SHA-256:

`19e82a27bc0f82d23618698c0552a7bf0a3c5080d90d4cfb6dc7cff1919146ce`

The raw export reports zero member-hash mismatches, zero missing archive members, archive-integrity pass, artifact-closure pass, and a reducer replay matching its recorded reducer state. Its top-level semantic-state flag is false because the semantic reducer did not recognize several forms emitted by the run, including retraction/decision forms, and one projected retraction target could not be resolved. That is **semantic-registry debt, not missing raw data**. Formal claims in this release are therefore controlled by theorem source plus kernel receipt, not by the lossy semantic projection.

The complete Epoch-31 source packet is public at:

`epoch31-jensen-disc-refutation-2026-09-12/EPOCH31-SOURCE-PACKET-2026-09-12.tar.gz`

Packet SHA-256:

`c15ce1a45bc19a56aeaa67a3e59a8affd8a76d894597f18fe4fbc09b6c59a1f3`

It contains all **85** exported Epoch-31 Lean attempts, all **85** corresponding cable receipts, the checkpoint and detailed ledger, integrity records, the disc detector, interval-zeta code and poison controls, the certified-integral program, and the late measurement that killed `K984`. See `epoch31-jensen-disc-refutation-2026-09-12/SOURCE-PACKET.md`.

---

## 2. What the 100 rounds actually produced

### A. A zeta-specific finite-window displacement coordinate

The run formalized a family of exact statements around the horizontal displacement of zeta zeros from the critical line in symmetric finite windows. The exported kernel-checked chain includes:

- `rh-zeta-window-first-moment-unconditional-192`: the signed first horizontal moment cancels exactly in every symmetric finite window;
- `rh-zeta-aggregate-bound-localises-zeros-199`: a small squared-displacement aggregate localizes every zero in the window;
- `rh-positive-aggregate-refutes-200`: a positive aggregate gives an off-line zero;
- `rh-zeta-window-equivalence-201`: aggregate zero iff every zero in the window is on the line;
- `rh-quantitative-refutation-203b`: aggregate `≥ ε` forces at least one zero displaced by `≥ √(ε/N)`;
- `rh-aggregate-monotone-in-height-204`: the nonnegative aggregate is monotone as the window grows;
- `rh-global-equivalence-205`: RH is equivalent to vanishing of this squared-displacement aggregate for every symmetric finite window in the open strip;
- `rh-one-positive-reading-kills-it-207`: one genuinely positive window reading refutes RH.

The earlier sealed edge-reader chain also contains exact structural machinery such as `rh-edge-integral-is-square-172b`, sum/integral exchange `175`, window additivity `178`, convexity `179c`, slope/count comparisons `181`/`182`, zeta reflection `183`, symmetric-window pairing `185`, finite zeta-zero windows `190`, and strip zero-set agreement `191b`.

These are **exact zeta-specific reductions / coordinates**, not new bounds on zeta. They turn RH into nonnegative finite-window observables with one-sided falsification rules, but they do not supply a positive reading or a proof that every reading is zero.

### B. A kernel-checked Jensen-disc refutation certificate

Epoch 31 then built an end-to-end formal local falsifier against Mathlib's actual `completedRiemannZeta` / `riemannZeta` objects.

For an off-critical disc with

\[
0<R<a,\qquad a+R<\tfrac12,
\qquad \Re c=\tfrac12+a,
\]

if the circle average of `log |Λ|` differs from `log |Λ(c)|`, the terminal theorem proves the **existence** of a zeta zero in the open critical strip whose real part is not `1/2`.

The exported terminal chain includes kernel-checked links `214e`, `215`, `216`, `217c`, `218c`, `219b`, `220b`, `222`, `223e`, `224b`, and `225`. The final exported theorem uses only the standard recorded Mathlib axiom footprint `Classical.choice`, `Quot.sound`, and `propext`; there is no `sorry` in the sealed theorem.

This is a logical existence theorem. It is **not** a numerical coordinate extractor. A rigorous numerical firing still needs a certified interval enclosure of the full circle-average excess that excludes zero.

The complementary theorem `220b` is load-bearing: on a zero-free admissible disc the excess is exactly zero. That classifies the tiny nonzero clean-disc readings from ordinary quadrature as numerical error rather than weak evidence for hidden zeros.

### C. Post-export quantitative strengthening and completed GAP905

The public formal-probe layer strengthens the disc witness geometrically: if an admissible disc fires, a witness zero is localized to

\[
a-R\le \Re z-\tfrac12\le a+R,
\]

so its off-line displacement is at least `a-R>0`.

The immutable exported checkpoint recorded `GAP905` as open. It is now **closed post-export**. GitHub Actions run `34740781742` checked all four probes against pinned Mathlib commit `55a449c5f283959116e88a56660d122ec4172f98`:

- completed-zeta quantitative disc witness — pass;
- direct `riemannZeta` quantitative disc witness — pass;
- interior-zero strict Jensen-term theorem — pass;
- **full interior-zero ⇒ strictly positive circle-average excess theorem — pass.**

Thus, under the exact hypotheses of the formal statements, the detector now has both useful directions:

\[
\text{zero-free disc}\Longrightarrow\text{excess}=0,
\qquad
\text{interior zero}\Longrightarrow\text{excess}>0.
\]

This is a genuine post-export strengthening of the formal instrument. It still does not produce a firing or a global RH bound.

### D. A partially formalized gapless zero counter

Late rounds integrated the Jensen excess over **disc centers**. A single enclosed zero contributes the location-independent planar weight

\[
\int_{|c-u|<r}\log\frac r{|c-u|}\,dc=\frac{\pi r^2}{2}.
\]

The epoch kernel-sealed the radial algebra in `rh-per-zero-weight-splits-211`, `rh-radial-weight-integral-212b`, and `rh-correction-vanishes-213`, yielding the radial factor `r²/4`. The remaining exported gap `GAP904` is the angular `2π` / polar-coordinate assembly. Numerically, planted-zero experiments approached the predicted count constant and gave the same value for two distinct zero placements as the grid refined.

This is therefore a **partially formalized zero-counting construction**, not a completed zeta theorem, and is preserved at that exact strength.

---

## 3. Numerical and certification infrastructure

`branchP_interval_zeta.py` supplies outward-rounded Euler–Maclaurin pointwise enclosures for `zeta(s)` and includes hostile/poison checks. The recorded calibration contains the library value at all six probes with certified radii from about `1.9e-34` to `9.5e-16`; deleting the remainder causes the poison check to refuse all three falsified claims. `branchP_certified_integral.py` certifies an easier integral subproblem.

The disc scanner is a different rigor tier: `branchQ_disc_detector.py` and the larger scan are high-precision ordinary quadrature, not proof-producing enclosures of the full Jensen excess. A poison disc returns the predicted `log 2` weight in two geometries; a 1001-disc blind scan over `[10,20]` produced only tiny positive numerical excess. None is a certified RH firing.

The run also cross-checked an explicit-formula branch to residuals around `1e-25` and computed Li-type coefficients through order **60** at two agreeing working precisions with no zero evaluations in that branch. Those are finite crosschecks/instruments: only the appropriate sign violation would carry decisive force.

No admissible disc has rigorously fired. The affordable scan region is inside territory already verified by other methods, so clean-disc null results do not add new universal information about zeta.

---

## 4. The negative results are part of the release

Epoch 31 records **eleven retractions** rather than silently pruning failed claims. Two are particularly diagnostic.

`DC903` was retracted because a purported “two-sided indicator” was counting an implication and its contrapositive as though they were independent directions. `K984`, a proposed blind-height stability law, was not finally adjudicated until the last scheduled measurement arrived: the error moved from about `1.056e-6` at `T=30` to `3.889e-7` at `T=60`, then jumped to about `4.207e-5` at `T=100`, roughly **108x** the `T=60` error. The retraction ledger therefore records the procedural rule that a verdict waits for the final scheduled measurement, not the final measurement seen so far.

Other kills exposed forbidden comparison worlds, quadrature-error masquerading as signal, zero-location leakage into a supposedly blind reader, a name-based capability census that missed Mathlib's Jensen machinery, and kill conditions signed or scaled against the wrong quantity.

These kills materially bound what may be cited from the estate. The release keeps them visible beside the positive theorems.

---

## 5. Strong auxiliary mathematics recovered from the wider estate

The 100-round checkpoint itself warned against making an estate-wide magnitude judgment from one local epoch. A parallel full-corpus pass had already traversed hundreds of RH source objects. This release therefore preserves the strongest exact auxiliary candidates found outside the Jensen-disc branch rather than pretending Epoch 31 is the whole program.

### Top-k angular budget theorem

`encirclement-ii-v-recovered/TOP-K-ANGULAR-BUDGET-THEOREM.md` proves a sharp phase-budget statement for rectangular Schur / Toeplitz-minor coordinates. For shape `(r^k)`, if the sorted absolute parameter angles are `vartheta_1 >= vartheta_2 >= ...`, every tableau monomial obeys

\[
|\arg M|\le r\sum_{j=1}^k\vartheta_j.
\]

Hence `r Σ_{j≤k} vartheta_j < π/2` forces positive real part of the Schur polynomial; with the explicit conjugation/reality hypothesis it gives positivity of the corresponding real Toeplitz minor. This is a genuine two-parameter refinement of the older all-angle phase budget. The public file states the reality hypothesis explicitly so the ordered positivity conclusion is not read outside its valid domain.

### Critical-value / adjacent-gap monotonicity

`ZERO-GAP-CRITICAL-VALUE-MONOTONICITY.md` gives an exact structural identity for

\[
R_j(t)=\frac{|H_t(c_j)|}{(x_{j+1}-x_j)^2}
\]

under the stated real-zero heat-flow / canonical-product identities.

The publication audit found and corrected an overstatement in the earlier prose. The exact general result is `R_j'(t) ≥ 0`, with strict increase when the interlacing critical point is asymmetric or an outer-zero contribution is present. A symmetric two-zero quadratic is the equality case. This correction is public and is part of the release record.

These auxiliary theorems are mathematically meaningful independently of whether they ultimately close RH. Targeted public prior-art searching did not reveal a direct match for these exact formulations, but this release does **not** promote that search result into a certified novelty claim. Specialist literature review remains appropriate before asserting priority.

---

## 6. Magnitude adjudication

The estate should not be described as either “RH solved” or “nothing happened.” The evidence supports a more exact hierarchy.

**Not present:** a proof or disproof of RH; a new off-line zeta zero; a new zeta inequality that forces the universal critical-line conclusion; a certified Jensen-disc numerical firing.

**Present and strong:** multiple zeta-bound formal falsification coordinates; exact finite-window displacement equivalences; a completed formal interior-zero/positive-excess detector theorem under exact hypotheses; quantitative off-line disc localization; a partially formalized gapless zero counter; a large source-and-receipt audit trail tied directly to Mathlib zeta objects; interval/certification infrastructure; exact auxiliary phase/heat-flow theorems; and a preserved retraction ledger that materially improves trust in what survived.

**Most important frontier:** the program now has several exact ways to *encode, detect, localize, or count the consequence of an off-line zero*. What it still lacks for an affirmative RH proof is the new inequality or structural obstruction that rules such zeros out globally without assuming the conclusion. That bottleneck is mathematical, not rhetorical.

The formal work is therefore best characterized as a **real formal-certificate and reduction advance inside an RH research program**, with potentially publishable auxiliary mathematics, not as a Millennium Problem closure.

---

## 7. Public navigation

The principal public entry points are:

- `epoch31-jensen-disc-refutation-2026-09-12/README.md` — full Epoch-31 mathematical release and post-export delta;
- `epoch31-jensen-disc-refutation-2026-09-12/SOURCE-PACKET.md` — complete raw Epoch-31 source/receipt packet;
- `formal-probes/epoch31-quantitative-disc/` — pinned-Mathlib post-export proof probes, including closed GAP905;
- `encirclement-ii-v-recovered/TOP-K-ANGULAR-BUDGET-THEOREM.md` — top-k phase theorem;
- `ZERO-GAP-CRITICAL-VALUE-MONOTONICITY.md` — corrected gap/critical-value theorem;
- `CURRENT-RELEASE-INDEX-2026-09-12.md` — wider RH theorem/release index.

Historical checkpoints and failed attempts remain public because provenance is part of the mathematical result. Later corrections or stronger proofs should be added as explicit deltas rather than silently rewriting the history.