# From finite arithmetic to certified zero-free geometry

**Jared Wilder · Historical RH-L07 evidence · 27 October 2026 · PRIVATE / NOT FOR PUBLICATION**

> **Supersession notice:** RH-L08 subsequently certified the **open** half-strip to height 2 in Lean and analytically derived an **inclusive** critical-line rectangle to height 17/5 (3.4) from a CLEAN fourth-order Euler–Maclaurin bound. That composite is not yet independently Lean-compiled. See [the RH-L08 deep audit](RH-L08-DEEP-MATH-AUDIT-2026-10-27.md). This file preserves the original RH-L07 theorem and its exact boundary hypotheses.

The latest RH archive advances two mathematical fronts in tandem: an explicit *two-term* Euler–Maclaurin nonvanishing test covering a continuous rectangle that touches the critical line, and a family of sharper one-term disc tests that carve a rising staircase through the right edge of the critical strip. These are **unconditional, source-backed Lean results** within the exact domains below. RH itself remains open.

## The result that belongs on the front page

Let \(s=\sigma+it\). The following four rectangles are proved zero-free in the recovered Lean sources; every row additionally requires \(\sigma<1\).

| Certified real range | Certified imaginary range | Lean theorem | Evidence |
|---|---|---|---|
| \(\tfrac12\le\sigma<1\) | \(\lvert t\rvert\le\tfrac{27}{50}=0.54\) | `EM.zeta_ne_zero_low2` | `ZetaLowStrip2.CLEAN.lean`, `ZetaLowStrip2.out.txt` |
| \(\tfrac35\le\sigma<1\) | \(\lvert t\rvert\le\tfrac7{10}=0.70\) | `KK.core_zero_free_35_710` | `kk_rhcarves5.CLEAN.lean`, `kk_r4.lean.out` |
| \(\tfrac34\le\sigma<1\) | \(\lvert t\rvert\le\tfrac{19}{20}=0.95\) | `KK.core_zero_free_34_1920` | `kk_rhcarves5.CLEAN.lean`, `kk_r7.lean.out` |
| \(\tfrac9{10}\le\sigma<1\) | \(\lvert t\rvert\le\tfrac{11}{10}=1.10\) | `KK.core_zero_free_910_1110` | `kk_rhcarves5.CLEAN.lean`, `kk_r6.lean.out` |

![Certified zero-free staircase](assets/rh-certified-staircase.svg)

Because the zero set is conjugation-symmetric, the low-strip theorem directly covers both signs of \(t\). The right-edge proofs likewise use \(|s.\mathrm{im}|\). The earlier `EM.zeta_ne_zero_low` first established \(\tfrac12\le\sigma<1\), \(\lvert t\rvert\le\tfrac12\); **the new theorem genuinely extends that height from 0.50 to 0.54** and preserves the inclusive \(\sigma=\tfrac12\) boundary. The four rectangles are overlapping; their union is one *staircase*, not four independent solutions of RH.

### The mirrored critical strip — a further mathematical consequence

**Symmetry bonus (mathematically derived, separate composite Lean check pending):** The completed-zeta functional equation and the zero-reflection lemmas already in the research source mirror a hypothetical critical-strip zero at Re(s)=σ to one at Re(s)=1−σ, preserving its imaginary height. Accordingly the 0.54 right-half rectangle implies **the entire critical strip 0<Re(s)<1 is zero-free for |Im(s)|≤0.54**. The three higher-height rungs also have left-edge mirrors (σ≤2/5 to height 0.70, σ≤1/4 to 0.95, σ≤1/10 to 1.10). This is an exact *deduced consequence*, **not** a newly compiled composite theorem or a proof of RH.

### Why 0.54 is mathematically interesting

The two-term zeta approximation is

\[
A_2(s)=1+2^{-s}+\frac{2^{1-s}}{s-1}
=\frac{(s-1)+2^{-s}(s+1)}{s-1}.
\]

The preceding Euler–Maclaurin theorem supplies a strict sufficient condition for nonvanishing:

\[
\bigl|A_2(s)\bigr|>\frac{|s|\,2^{-\sigma}}{\sigma}
\quad\Longrightarrow\quad\zeta(s)\ne0
\qquad (\sigma>0,\ s\ne1).
\]

In `ZetaLowStrip2.CLEAN.lean`, the definition `CN2` squares this inequality and expresses the complex power \(2^{-s}\) through \(\cos(t\log 2)\), \(\sin(t\log 2)\). The proof **does not evaluate one point at a time**. The lemmas `box2`, `box2n`, and `strip2_b0` through `strip2_b30` certify **31 rational subrectangles** by explicit rational bounds for powers, sine and cosine. The final theorem dispatches \(1/2\le\sigma\le3/4\) to `CN2` and \(\sigma>3/4\) to a pre-proved parabolic zero-free criterion.

The rational partitions establish a strict margin throughout a two-dimensional continuum. That reusable combination—analytic tail error + exact interval enclosures + a final Lean union proof—is the formal-computation contribution to examine for originality. The underlying fact that zeta has no zero at such tiny heights is already classical and much more broadly established.

### The right-edge method is distinct

`KK.zeta_ne_zero_of_disc`, `KK.zeta_ne_zero_of_disc2` and `KK.zeta_ne_zero_of_disc3` prove increasingly sharp **symbolic inequalities** that imply nonvanishing directly. For example, the third sufficient condition is

\[
|s-1|\left(1+2^{-(\sigma+1)}+3^{-(\sigma+1)}+\frac{3^{-\sigma}}{\sigma}\right)<2
\quad\Longrightarrow\quad \zeta(s)\ne0,
\]

provided \(\sigma>0\) and \(s\ne1\). Explicit rational majorants for \(2^{-\sigma}\), \(3^{-\sigma}\) and \(|s-1|\) turn this into the three quoted right-edge rectangles. These results require **no assumption of RH**. Their broad analytic ideas are familiar, but the concrete certified region arithmetic is inspectable.

The separately checked `rh_iff_core_outside_carves5` is a useful **reduction**: RH is equivalent to zero-exclusion in the *remaining* part of the upper-right core, after the three certified right-edge rectangles and the earlier low-height band are carved out. This is a mathematically valid iff, **not a proof of the remaining exclusion**. It makes the frontier legible without claiming the work is complete.

## Finite certificates: report upgraded from announcement to source + receipt

`rh_iff_finite_certificates` in `Certs.CLEAN.lean` now has a separately preserved `CertsMin.cowboy.out` success and standard-axiom report. Precisely, RH is equivalent to saying that **for each** \(s\) with \(1/2<\Re s<1\) and \(\Im s>0\), there **exists an** integer \(N\ge1\) such that

\[
\left|\sum_{n=1}^N n^{-s}+\frac{N^{1-s}}{s-1}\right|>
\frac{|s|N^{-\Re s}}{\Re s}.
\]

The sufficient direction applies the explicit tail bound. In the reverse direction, nonvanishing plus the tail tending to zero yields *some* finite witness. **The quantifiers matter:** this is \(\forall s\,\exists N\), not one globally fixed \(N\), and not an already terminating algorithm over the unbounded critical strip. As an exact bridge between an analytic nonzero statement and *finite arithmetic witnesses*, it is a compelling formal research interface.

## Historical proof status and originality boundary

- **Archive-verified:** New low-strip and staircase files contain no `sorry`, `admit`, `axiom` declaration or `native_decide` escape in the inspected sources. Their saved checker outputs start `CLEAN` and report only `[propext, Classical.choice, Quot.sound]` for the leading declarations. These are **recorded** checks; the frozen compiler and Mathlib commit are not yet pinned for an independent rerun. A later `ZetaLowStrip2.recheck.out` says `BUSY`; it does **not** invalidate the preserved earlier success, but must not be presented as another successful run.
- **DVP receipt restored:** `DVP.cowboy.out` also reports `CLEAN` with standard axioms for `landau_entire`, `zetaHyp1_proof`, `zetaHyp3b_proof`, `zetaHyp3_proof`, and the unconditional unbounded-height `zeta_zero_free_region`. This upgrades prior provenance, not the theorem's historical novelty.
- **Prior art, mathematical strength:** Platt–Trudgian rigorously verified RH numerically up to height \(3\times10^{12}\), vastly above these low rectangles ([paper](https://arxiv.org/abs/2004.09765)). [teal-sea/zeta-lab](https://github.com/teal-sea/zeta-lab) records a separate *Lean* theorem up to height 100 by October 2026. [OpenAI's quasi-RH formalization](https://github.com/openai/math/blob/main/lean/docs/003.md) gives a fixed half-plane \(\Re s>7/8\), unbounded in height. The comparisons are **not identical proof methods** and neither says Jared's explicit N=2 box construction was copied or previously formalized.
- **Novelty verdict:** The *numerical width* and underlying zero-free facts are not new world records. The precise Lean interfaces, rational box certificate machinery and compositional division between an Euler–Maclaurin region and right-edge disc regions are **candidate original formal engineering and reusable mathematics**. Targeted discovery searches found no identical `CN2`/31-box proof, but priority cannot be certified from those searches alone.
- **Open targets:** RH outside the certified staircase; a checked stand-alone `RH-151` all-height gluing bridge (mathematically derived in RH-L06 but not yet compiled); and Hardy's `HardyLimitInput` theta/cosine-transform boundary step. None is silently treated as solved.

## Audit trail

**Current pass:** RH-L07, indexed as RH-156–RH-163 in [`RH-NOVELTY-LEDGER-2026-10-27.md`](RH-NOVELTY-LEDGER-2026-10-27.md). New input SHA-256: `bcf448cc62e59587bca5cd7d2914fad3381d664e5021673ea88c262f6398761b` (`session-export-28ead096-20261026-204232.zip`). Exact source, receipts and hashes are in [`proof-packets/2026-10-27-staircase/`](proof-packets/2026-10-27-staircase/). The existing DVP packet keeps both its historical successful transcript and the newly preserved Cowboy receipt.

**Research credit:** Jared Wilder. **Distribution status:** private. This file is an internal evidence-led research presentation, not a public announcement or a claim that RH has been proved.
