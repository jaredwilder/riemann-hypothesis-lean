# Horizontal tent-kernel formal receipt

**Date:** 2026-09-12  
**Source:** `formal-probes/epoch31-quantitative-disc/Epoch31HorizontalTent.lean`  
**Workflow run:** `34743422330`  
**Job:** `103686870417`  
**Result:** **PASS**

The pinned-Mathlib workflow completed the step

`Kernel check horizontal tent tomography theorem`

with conclusion `success`.

The kernel-checked theorem proves that for the finite hinge potential

\[
H(a)=\sum_i (x_i-a)_+,
\]

and every `h>=0`,

\[
\boxed{
H(a-h)-2H(a)+H(a+h)
=\sum_i (h-|x_i-a|)_+.
}
\]

Thus the centered second finite difference is exactly the atomic horizontal measure convolved with the triangular tent kernel. This turns a paper-level corollary of `H''=\mu` into an exact finite, derivative-free, machine-checked identity suitable for certified computation.

The same workflow also rechecked successfully the completed-zeta quantitative disc theorem, direct `riemannZeta` quantitative disc theorem, both GAP905 positivity theorems, and the existing horizontal secant/slope-count theorem.
