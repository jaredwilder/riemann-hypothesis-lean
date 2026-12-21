# RH proof packet — 2026-10-27 → 2026-10-28 ("fearless" rounds)

Research by **Jared Wilder**. Private. **The Riemann Hypothesis remains open.** Everything here is a finite or
conditional formal result, labeled by its real evidence grade.

This packet adds **285 Lean 4 files** that the kernel reported CLEAN after the 2026-10-27 05:57 UTC freeze
(RH-L09/L11) and that were not yet in this repository. [`MANIFEST.tsv`](MANIFEST.tsv) lists every file with its
sha256, size, group and **evidence grade**:

| grade | count | meaning |
|---|---|---|
| `KERNEL-LOG` | 20 | the kernel's own output sits beside the file, including its `#print axioms` line (`propext, Classical.choice, Quot.sound`) |
| `KERNEL-VERDICT-ROW` | 14 | the checker logged a CLEAN verdict for this exact shot in [`VERDICTS.jsonl`](tools-and-ledgers/VERDICTS.jsonl) |
| `TWIN-ONLY` | 251 | a `.CLEAN.lean` twin from the estate's checker pipeline, with no per-file kernel log on disk (most are first-order DMSL tiles from 10-26/27) |

A `TWIN-ONLY` file is a candidate to re-check cold, not a certified receipt.

## Headline results

### 1. Lagarias's RH-equivalent inequality, kernel-checked for every n ≤ 20,000
Lagarias (2002) showed that RH is equivalent to σ(n) ≤ H_n + exp(H_n)·log(H_n) for **all** n ≥ 1. These files prove it
in Lean for every n up to 20,000:

| theorem | range | file | grade |
|---|---|---|---|
| `lagarias_upto_5040` | 1 … 5040 | [LagariasUpTo5040](lagarias/LagariasUpTo5040.CLEAN.lean) | TWIN-ONLY (re-read by the 10-27 session) |
| `lagarias_band_two` | 5041 … 9000 | [LagariasBandTwo](lagarias/LagariasBandTwo.CLEAN.lean) | KERNEL-LOG |
| `lagarias_bandthree` | 9001 … 20000 | [LagariasBandThree](lagarias/LagariasBandThree.CLEAN.lean) | KERNEL-LOG ([raw daemon output](lagarias/LagariasBandThree.raw-daemon.out)) |
| `lagarias_ctlband` | 5041 … 9000 (the generator's own re-proof) | [LagCtlBand](lagarias/LagCtlBand.CLEAN.lean) | KERNEL-LOG |

**Method:** monotone anchor stretches (σ(n) ≤ c on a block, and the right side increasing in n), degree-6 exp bounds,
and a √n divisor sum (`sqs`, `allOK2_spec`) checked with `decide +kernel`. The generator
[`lagarias_gen2.py`](tools-and-ledgers/lagarias_gen2.py) writes the proof for any range.
[`gen2_control.py`](tools-and-ledgers/gen2_control.py) re-derives every block of a kernel-CLEAN file from the generator's
math. It matched 5/5 on a known-CLEAN file, and a planted corruption was caught at the corrupted block.

**What it is not:** a finite range never implies RH. Numerically, Robin and Lagarias are checked far beyond 20,000. A
one-query search (Lean, Isabelle, Coq) found no prior *formal* Lagarias or Robin certificate. The best published
unconditional result covers *almost all* n (Assani–Chester–Paschal, arXiv 2503.03159).

### 2. ζ has no zeros on 1/2 ≤ Re s ≤ 1, 2 ≤ Im s ≤ 10, by kernel-checked order-2 tiles
- `EM.zeta_em2` (second-order Euler–Maclaurin for ζ), `EM.zeta_ne_zero_of_em2` (order-2 zero-free criterion),
  `crit2_of_bounds`, `bridge2`: [order2-zero-free/](order2-zero-free/)
- Tiles: `RB2_T0`, `RB2_T3`, `dm2_G1`, and the band [`dm2_G3s_c0 … c8`](order2-zero-free/) (Im 2 … 29/4, **all 9 KERNEL-LOG**)
  plus `dm2_G3_c3` (Im 29/4 … 10). Each chunk proves `a ≤ σ ≤ b, t₀ ≤ t ≤ t₁ → riemannZeta (σ + t·I) ≠ 0`.
- With the banked reflection lemmas (`strip_zero_reflect`, `rh_iff_none_left`), this covers the mirror band below the
  line too.

**What it is not:** RH is verified numerically to height ~3·10¹² (Platt–Trudgian 2021). The value here is a
kernel-checked certificate with a generator (`oracle/dmsl/rh_boxes.py --emit2`) that extends it. The next wall is the
first zero at Im ≈ 14.1347, where tiles must give way to a sign-change argument.

### 3. RH reduced to one named goal (shot, not a proof)
`rh_iff_none_left` (CLEAN, earlier packet) gives RH ⇔ "no zero of ζ with 0 < Re s < 1/2". A whole-RH shot standing on
it carries exactly one `sorry`: that statement. It sits in the estate's queue, and it is not included here as a result.

### 4. Supporting groups
- [creative-cowboy/](creative-cowboy/): the Lagarias transfer lemma, an IVT sign-change lemma, single instances
  n = 2, 3, 12, 60, 120, 360 (12 is the tightest case below 20,000), and the n=1 equality case.
- [zero-density/](zero-density/), [li-criterion/](li-criterion/), [other/](other/): Li λ₁ pieces, zero-density chain
  lemmas, the trig-reduction lemma.
- [order1-zero-free-tiles/](order1-zero-free-tiles/): 216 first-order DMSL tile chunks (T060…T120, a90 T6), all TWIN-ONLY.

## How to re-check
Each file is standalone Lean 4 against pinned Mathlib. `#print axioms <thm>` must print only
`[propext, Classical.choice, Quot.sound]`. [`kcheck.py`](tools-and-ledgers/kcheck.py) and
[`fire_queue.py`](tools-and-ledgers/fire_queue.py) are the estate's checker and queue runner, kept for provenance.
They need the estate's Lean daemon.
