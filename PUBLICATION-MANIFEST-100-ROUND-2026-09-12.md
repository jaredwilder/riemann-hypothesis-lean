# Publication manifest — 100-round RH release

**Author:** Jared Wilder  
**Date:** 2026-09-12  
**Purpose:** durable public map from the final 100-round source export to the canonical repository artifacts.

This manifest exists so the final session cannot be reduced to a prose summary or an opaque archive. It names the public source packet, theorem indices, formal probes, checkpoint, retraction ledger, numerical/certification programs, and post-export theorem delta.

## Canonical entry points

- `100-ROUND-FINAL-RELEASE-2026-09-12.md` — estate-level adjudication of the final ingest.
- `epoch31-jensen-disc-refutation-2026-09-12/README.md` — full Epoch-31 mathematical release.
- `epoch31-jensen-disc-refutation-2026-09-12/FORMAL-COVERAGE.md` — claim-by-claim status for all 85 exported Epoch-31 Lean attempts.
- `epoch31-jensen-disc-refutation-2026-09-12/RH-CHECKPOINT-EPOCH31.md` — immutable final checkpoint, including all eleven retractions.
- `epoch31-jensen-disc-refutation-2026-09-12/RH-EPOCH31-LEDGER.md` — detailed 436-line round ledger.
- `epoch31-jensen-disc-refutation-2026-09-12/SOURCE-PACKET.md` — source packet map and provenance.
- `epoch31-jensen-disc-refutation-2026-09-12/EPOCH31-SOURCE-PACKET-2026-09-12.tar.gz` — byte-preserved full exported source/receipt packet.
- `epoch31-jensen-disc-refutation-2026-09-12/SHA256SUMS` and `SOURCE-VERIFY.json` — source hashes and exporter verification state.
- `epoch31-jensen-disc-refutation-2026-09-12/POST-EXPORT-FORMAL-DELTA.md` — formal theorems proved after the immutable checkpoint.
- `epoch31-jensen-disc-refutation-2026-09-12/QUANTITATIVE-DISC-WITNESS.md` — quantitative off-line localization theorem.
- `formal-probes/epoch31-quantitative-disc/` — pinned-Mathlib live formal probes.

## Exact exported formal accounting

The final exported Epoch-31 cable directory contains:

- **85** Lean theorem attempts;
- **52 `KERNEL_CHECKED`**;
- **33 `KERNEL_FAILED`**;
- **22** attempt sources directly mentioning `riemannZeta`;
- **27** directly mentioning `completedRiemannZeta`;
- **17** directly mentioning `Real.circleAverage`.

The accumulated campaign close counted a different denominator: **265 receipts, 190 `KERNEL_CHECKED`, 74 `KERNEL_FAILED`**. The two counts must not be conflated.

## Strongest zeta-specific results of the 100-round run

### 1. Finite-window squared-displacement coordinate

The kernel-checked chain `192 / 199 / 200 / 201 / 203b / 204 / 205 / 207` binds to Mathlib's zeta objects and proves, for symmetric finite windows in the open strip, exact equivalences and quantitative consequences of the nonnegative squared horizontal displacement aggregate. In particular, RH is equivalent to vanishing of that aggregate in every such window, and one genuinely positive reading at one height refutes RH.

This is an exact zeta-specific reduction/coordinate. It is not itself a new bound forcing the aggregate to vanish.

### 2. Kernel-checked one-disc zeta falsification certificate

The terminal exported theorem `rh-full-refutation-criterion-restated-225` is bound to Mathlib's actual `completedRiemannZeta` / `riemannZeta` objects.

For an admissible disc lying strictly to the right of the critical line, if

`circleAverage (log ‖completedRiemannZeta ·‖) c R ≠ log ‖completedRiemannZeta c‖`,

then there **exists** a `riemannZeta` zero in the open critical strip whose real part is not `1/2`.

The theorem is existential. It proves the existence of an offending zero; it is not a numerical coordinate extractor.

### 3. Quantitative witness localization

Post-export formal probes strengthen the conclusion to

`a - R ≤ Re(z) - 1/2 ≤ a + R`,

so a rigorously fired admissible disc certifies horizontal displacement at least `a-R>0`.

### 4. GAP905 is closed post-export

The immutable checkpoint correctly records GAP905 as open at export time. The live pinned-Mathlib formal layer subsequently proves:

- zero-free closed disc ⇒ circle-average excess exactly `0`;
- interior zero, under the exact analytic/noncenter hypotheses ⇒ circle-average excess strictly `> 0`.

The second implication is the post-export completion. Boundary-zero cases are not silently folded into the strict theorem.

## Numerical and certification artifacts now public as ordinary files

The following source/output pairs are committed directly in the Epoch-31 directory in addition to their byte-preserved copies in the source packet:

- `branchP_interval_zeta.py` / `.out.txt` — outward-rounded Euler–Maclaurin pointwise zeta enclosure; calibration contains the library value on all tested probes;
- `branchP_poison_and_intervals.out.txt` — poison arm and interval-input dependency test;
- `branchP_certified_integral.py` / `.out.txt` — certified interval integration subproblem;
- `branchQ_disc_detector.py` / `.out.txt` — numerical Jensen-disc detector and poison controls;
- `branchL_blind_height.out.txt` — late blind-height measurement that kills K984.

The numerical disc scanner is not promoted to a proof-producing firing engine. The exact zero-free theorem proves that tiny nonzero readings on clean discs are numerical quadrature error.

## Retraction record

Epoch 31 ends with **eleven explicit retractions**. The final one kills `K984` after the third scheduled blind-height measurement arrives: the error jumps from about `3.889e-7` at `T=60` to about `4.207e-5` at `T=100`, roughly 108 times larger.

Retractions are part of the public mathematical record and are not deleted from the source packet.

## Source integrity

Source session-export SHA-256:

`19e82a27bc0f82d23618698c0552a7bf0a3c5080d90d4cfb6dc7cff1919146ce`

Published Epoch-31 source-packet SHA-256:

`c15ce1a45bc19a56aeaa67a3e59a8affd8a76d894597f18fe4fbc09b6c59a1f3`

The source export reports zero member-hash mismatches, zero missing members, archive-integrity pass, and artifact-closure pass. Its semantic-state projection fails registry/conformance checks because several emitted forms are not recognized by the reducer; raw theorem source plus kernel receipt controls formal status.

## Publication commits added during final recovery

- `51edba59bdc7def4d9789fbda6d22bdf4f6b2ad0` — immutable Epoch-31 checkpoint;
- `da85c909ec6ff1a0b38d5d19cc22258384f30fc2` — source-export integrity record;
- `89b9657babdb0f564ddcb9e675699f46007620eb` — detailed Epoch-31 ledger;
- `d6af133de3ca710c3065344871298cb0542cacf4` — source checksums;
- `de97fc2cabc798e5fa22dd6cbcc8d57ac7258f86` — source verification JSON;
- `85ee2b9d8e0f76fdbee3d75ea99945203835e56a` — interval-zeta source;
- `71deb7fc4c8cb66b232680cd275e0f2cd19393aa` — interval-zeta calibration output;
- `d6f65ce71e720247c364e3108774823812fcd7b7` — poison/control output;
- `4c497f5aff8755547de9f6245414a5dc38a61740` — certified-integral source;
- `a0b27d9403044d7685341b40a2d53bf46c580dd4` — certified-integral output;
- `dbc3136f6b0588da9650761c35ec31b613df2724` — disc-detector source;
- `fc01daf4900d1cfac3cbe23c78a9e1a63ee96b02` — disc-detector output;
- `18d55ac24511448dd0bafd119bfa694481dfdf4a` — blind-height falsifier output;
- `daddebdea08a0780801542fd7ede6bcf922cb835` — source-publication surfaces made explicit.

## Boundary of the release

The repository does **not** claim that RH has been proved or disproved, that an off-critical zeta zero has been found, or that a numerical Jensen-disc excess has been rigorously certified nonzero.

It **does** publish the exact zeta-specific formal reductions, the local kernel-checked falsification/detection architecture, the quantitative witness localization, the post-export completion of the interior-zero positive-excess theorem, the numerical/certification machinery, the full source provenance, and the negative/retraction record at their actual strength.
