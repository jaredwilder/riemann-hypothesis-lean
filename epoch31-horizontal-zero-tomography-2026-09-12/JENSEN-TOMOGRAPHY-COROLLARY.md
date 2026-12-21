# Jensen tomography corollary — the disc family also reconstructs the horizontal zero measure

**Author:** Jared Wilder  
**Date:** 2026-09-12  
**Status:** exact finite-divisor corollary of the published vertical Jensen kernel and its planar mass. Paper-proved; not yet a dedicated Lean theorem.  
**RH status:** representation / reconstruction result, not an RH proof.

## 1. Start from the vertical Jensen kernel

For `r>0`, the vertically integrated logarithmic disc kernel is

\[
K_r(x)=
\begin{cases}
2\left(\sqrt{r^2-x^2}-|x|\arccos(|x|/r)\right), & |x|<r,\\
0,& |x|\ge r.
\end{cases}
\]

For a finite horizontal zero divisor

\[
\mu=\sum_jm_j\delta_{x_j},
\]

the vertically integrated Jensen excess is

\[
V_r(x)=K_r*\mu(x).
\]

The kernel is nonnegative, compactly supported, and obeys the exact scaling law

\[
\boxed{K_r(x)=rK_1(x/r).}
\]

## 2. Its total mass is the same universal Jensen constant

Integrating in the horizontal coordinate as well as the vertical coordinate recovers the full planar logarithmic-disc integral:

\[
\int_{\mathbb R}K_r(x)\,dx
=
\int_{|z|<r}\log\frac r{|z|}\,dA(z)
=
\boxed{\frac{\pi r^2}{2}}.
\]

Therefore

\[
\boxed{
\Phi_r(x):=\frac{2}{\pi r^2}K_r(x)
}
\]

is a nonnegative probability kernel, and the scaling law becomes

\[
\Phi_r(x)=\frac1r\Phi_1(x/r).
\]

Thus `(Phi_r)` is an approximate identity.

## 3. Weak reconstruction of the horizontal zero measure

Normalize the vertical Jensen field by

\[
W_r(x)=\frac{2}{\pi r^2}V_r(x)
=\Phi_r*\mu(x).
\]

For every continuous compactly supported test function `phi`,

\[
\begin{aligned}
\int_{\mathbb R}\phi(x)W_r(x)\,dx
&=\int_{\mathbb R}(\phi*\Phi_r)(u)\,d\mu(u)\\
&\longrightarrow \int_{\mathbb R}\phi(u)\,d\mu(u)
\qquad (r\downarrow0).
\end{aligned}
\]

Hence, weakly as measures,

\[
\boxed{
\frac{2}{\pi r^2}V_r(x)\,dx
\;\Longrightarrow\;
\mu.
}
\]

So the full family of vertically integrated Jensen detectors at shrinking radii is itself a **horizontal tomography** of the divisor.

## 4. Exact multiplicity recovery at an isolated horizontal coordinate

The kernel has

\[
K_r(0)=2r.
\]

Fix a horizontal coordinate `x_0` and suppose `r` is smaller than the distance from `x_0` to every *other* horizontal coordinate in the finite divisor. Then only atoms sitting exactly at `x_0` contribute to `V_r(x_0)`, and therefore

\[
V_r(x_0)
=2r\,\mu(\{x_0\}).
\]

Thus

\[
\boxed{
\mu(\{x_0\})=\frac{V_r(x_0)}{2r}
}
\]

for every sufficiently small such radius — an exact finite-radius recovery, not merely a limit.

## 5. Relation to the Littlewood tomography

The moving-edge Littlewood potential satisfies

\[
H''=\mu,
\]

while the vertically integrated Jensen field satisfies

\[
V_r=K_r*\mu.
\]

Therefore the two principal successful branches of Epoch 31 reconstruct the same horizontal divisor in complementary ways:

- **Littlewood:** integrate the measure twice into a convex piecewise-linear potential, then recover it by slopes / second derivative;
- **Jensen:** smooth the measure by a positive compact logarithmic kernel, then recover it by shrinking the radius.

Their exact bridge is

\[
V_r=2\pi(\mathcal A_rH-H),
\]

with `A_r` the arcsine average.

This makes the post-export synthesis stronger than the claim that the branches are merely “two falsifiers.” They are two invertible representations of the same finite horizontal zero geometry.

## 6. What remains missing

Reconstructing the measure does not force its support. For RH, the unresolved step is still to prove that every finite-window horizontal zero measure is concentrated at `1/2` without assuming the critical-line conclusion.

The representation side is now essentially complete at the finite-window level; the missing object is a **new inequality / rigidity principle**, not another detector coordinate.
