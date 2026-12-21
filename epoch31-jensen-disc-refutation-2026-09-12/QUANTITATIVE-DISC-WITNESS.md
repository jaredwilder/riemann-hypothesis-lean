# Quantitative displacement certificate from one fired Jensen disc

**Author:** Jared Wilder  
**Date:** 2026-09-12  
**Status:** kernel-checked strengthening of the Epoch-31 disc refutation instrument; **not a firing and not an RH disproof**

## The theorem

Let `R,a : ℝ` and `c : ℂ` satisfy

\[
0<R,\qquad R<a,\qquad a+R<\frac12,
\qquad \Re c=\frac12+a.
\]

If

\[
\operatorname{circleAverage}_{|z-c|=R}\log|\Lambda(z)|
\ne \log|\Lambda(c)|,
\]

then there exists an actual Mathlib `riemannZeta` zero `z` such that

\[
0<\Re z<1
\]

and, more strongly,

\[
\boxed{
a-R\le \Re z-\frac12\le a+R.\ }
\]

In particular,

\[
\boxed{\Re z-\frac12\ge a-R>0.}
\]

So a rigorously fired disc would not merely prove that a zero is off the critical line. The disc geometry itself certifies a **minimum horizontal displacement** of at least `a-R`.

## Formal status

Source:

`formal/epoch31_quantitative_disc_witness.lean`

The theorem was compiled against pinned Mathlib commit

`55a449c5f283959116e88a56660d122ec4172f98`

using Lean

`v4.34.0-rc2`.

GitHub Actions run `34738275143`, step **Kernel check quantitative disc theorem**, completed successfully. Only deprecation warnings for the spelling `push_neg` were emitted; there were no proof errors or admissions.

## Why this is stronger than theorem 225

The exported terminal theorem `rh-full-refutation-criterion-restated-225` concludes

\[
\Re z\ne\frac12.
\]

The stronger theorem keeps the quantitative information already present in membership of the disc.

Since the center has real part `1/2+a` and every point of the closed radius-`R` disc satisfies

\[
|\Re z-(1/2+a)|\le R,
\]

the witness automatically lies in the horizontal strip

\[
\frac12+a-R\le\Re z\le\frac12+a+R.
\]

The condition `R<a` makes the entire disc strictly right of the critical line.

## What is not claimed

This theorem does **not** claim that any disc has fired. The present Epoch-31 numerical circle-average scanner is not yet a certified enclosure of the full excess. A genuine RH refutation would still require a rigorous disc reading whose enclosure excludes zero.

The underlying Jensen/mean-value mathematics is classical; no novelty claim is made for it. The contribution recorded here is the explicit formally checked quantitative certificate attached to the actual Mathlib zeta objects.
