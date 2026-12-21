# Epoch 31 — post-export formal delta

**Author:** Jared Wilder  
**Date:** 2026-09-12  
**Purpose:** record theorem-level changes proved after the immutable session checkpoint was exported.

The historical checkpoint `RH-CHECKPOINT-EPOCH31.md` is intentionally left unchanged. It records the state of the run at export time, including `GAP905` as open. The current repository state is stronger.

## Pinned environment

The live probes are compiled by `.github/workflows/epoch31-quantitative-disc.yml` against:

- Mathlib commit `55a449c5f283959116e88a56660d122ec4172f98`;
- Lean `v4.34.0-rc2`.

GitHub Actions run `34740781742` completed successfully with all four mathematical probe steps green.

## Delta 1 — completed-zeta quantitative witness

`formal-probes/epoch31-quantitative-disc/Epoch31QuantitativeDisc.lean`

A fired admissible disc for `completedRiemannZeta` yields a `riemannZeta` zero in the open strip and retains the disc's horizontal localization:

\[
a-R\le \Re z-\frac12\le a+R.
\]

Since `R<a`, this certifies displacement at least `a-R>0`.

## Delta 2 — direct `riemannZeta` quantitative witness

`formal-probes/epoch31-quantitative-disc/Epoch31QuantitativeZetaDisc.lean`

The same quantitative localization is now proved directly for Mathlib's `riemannZeta` circle-average expression, using `analyticOn_riemannZeta` on an admissible closed ball avoiding the pole at `1`.

The first public probe failed only because it attempted a stale API conversion from differentiability to analyticity. The theorem was repaired against the pinned Mathlib API and the corrected source is green in CI.

## Delta 3 — strict positive Jensen term at an interior zero

`formal-probes/epoch31-quantitative-disc/Epoch31Gap905.lean`

For `f` analytic on the closed disc, `f(c) ≠ 0`, and an interior zero `w`, the Jensen summand attached to `w` is strictly positive:

\[
0 < \operatorname{divisor}(f,w)\,\log\frac{R}{|c-w|}.
\]

The proof establishes positive analytic order at the zero and positive geometric logarithmic weight for a genuine interior noncenter zero.

## Delta 4 — GAP905 closed: interior zero forces positive circle-average excess

`formal-probes/epoch31-quantitative-disc/Epoch31Gap905Full.lean`

The full finite-support/finsum assembly now kernel-checks:

if

- `0<R`;
- `f` is analytic on the closed radius-`R` disc about `c`;
- `f(c) ≠ 0`;
- `w` lies in the open disc;
- `f(w)=0`;

then

\[
\boxed{
0<\operatorname{circleAverage}_{|z-c|=R}\log|f(z)|-\log|f(c)|.
}
\]

The proof combines nonnegativity of every Jensen term, strict positivity of the term at `w`, finiteness of divisor support on the compact closed ball, positivity of the resulting finsum, and Mathlib's exact circle-average Jensen formula.

Together with the exported zero-free theorem `220b`, this gives the useful detector dichotomy under the exact hypotheses:

\[
\text{zero-free closed disc}\Longrightarrow\text{excess}=0,
\]

and

\[
\text{interior zero}\Longrightarrow\text{excess}>0.
\]

Boundary-zero behavior is not being silently folded into the second implication: the strict theorem assumes an **interior** zero.

## What this delta does not do

It does not produce a certified positive numerical excess for zeta. It does not provide an off-line zero. It does not prove or disprove RH. It closes a formal completeness gap in the local detector and strengthens its quantitative zeta binding.

That distinction is preserved because the next load-bearing task is numerical/analytic: certify the entire circle-average excess tightly enough that a positive interval exclusion of zero, if one exists, is a proof-producing firing rather than ordinary quadrature noise.