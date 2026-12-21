# Horizontal fixed-radius corollaries and constructive inversion

**Author:** Jared Wilder  
**Date:** 2026-09-12  
**Status:** paper-proved corollaries of the Jensen–Littlewood synthesis; deterministic verifier included.

## 1. Vertical integration erases ordinates exactly

For the planar Jensen kernel, integrate the center vertically:

\[
K_r(x)=\int_{-\infty}^{\infty}
\log\frac r{\sqrt{x^2+y^2}}\,
\mathbf1_{x^2+y^2<r^2}\,dy.
\]

Then

\[
\boxed{
K_r(x)=2\left(\sqrt{r^2-x^2}-|x|\arccos\frac{|x|}{r}\right)
\mathbf1_{|x|<r}.
}
\]

For a finite planar divisor `w_j=x_j+i y_j`, the vertically integrated Jensen field is

\[
V_r(a)=\int_{-\infty}^{\infty}J_r(a+it)\,dt
=\sum_jm_jK_r(a-x_j).
\]

Thus the ordinates disappear and `V_r` is a one-dimensional convolution with the horizontal divisor

\[
\mu=\sum_jm_j\delta_{x_j}.
\]

## 2. One fixed radius determines the entire horizontal divisor

The one-dimensional Fourier transform of `K_r` is the same positive multiplier:

\[
\boxed{
\widehat{K_r}(\xi)
=\frac{2\pi(1-J_0(r|\xi|))}{\xi^2},
\qquad
\widehat{K_r}(0)=\frac{\pi r^2}{2}.
}
\]

Therefore

\[
V_r=K_r*\mu
\]

is injective on finite signed measures. A **single fixed-radius horizontal profile** reconstructs every horizontal coordinate and its total multiplicity.

## 3. Constructive atomic inversion by support-edge peeling

Suppose

\[
\mu=\sum_{j=1}^n m_j\delta_{x_j},
\qquad x_1<\cdots<x_n,
\qquad m_j>0.
\]

Because `K_r` is positive exactly on `(-r,r)`, the rightmost point of the support of `V_r` is

\[
b=x_n+r.
\]

Hence

\[
\boxed{x_n=b-r.}
\]

For every sufficiently small `\delta>0` (smaller than `x_n-x_{n-1}` if `n>1`), no earlier atom contributes at `b-\delta`, so

\[
V_r(b-\delta)=m_nK_r(r-\delta).
\]

Thus

\[
\boxed{
m_n=\frac{V_r(b-\delta)}{K_r(r-\delta)}.}
\]

Subtract `m_nK_r(\cdot-x_n)` and repeat. This gives a finite exact reconstruction algorithm for a positive atomic horizontal divisor from one fixed-radius profile, without Fourier inversion.

## 4. Exact support-width readout of the largest horizontal displacement

Let the horizontal divisor be reflection-symmetric about `c`, and nonempty. Then

\[
x_{\min}=2c-x_{\max}.
\]

The support of `V_r` runs from `x_{\min}-r` to `x_{\max}+r`, so

\[
\operatorname{diam}(\operatorname{supp}V_r)
=2r+x_{\max}-x_{\min}
=2r+2(x_{\max}-c).
\]

Therefore

\[
\boxed{
\max_j|x_j-c|
=\frac{\operatorname{diam}(\operatorname{supp}V_r)-2r}{2}.
}
\]

For a finite reflection-closed zeta-zero window (`c=1/2`), the largest horizontal violation is encoded **exactly by the support width** of one fixed-radius vertically integrated Jensen profile.

In particular,

\[
\boxed{
\operatorname{diam}(\operatorname{supp}V_r)=2r
\iff
x_j=c\ \text{for every }j.
}
\]

That is a one-profile finite-window RH criterion at the level of an isolated finite divisor.

## 5. Universal profile-shape criterion

Let `M=\mu(\mathbb R)` be the total multiplicity. If every horizontal coordinate equals `c`, then

\[
V_r(a)=M K_r(a-c).
\]

Conversely, fixed-radius injectivity gives

\[
\boxed{
V_r=M K_r(\cdot-c)
\iff
\mu=M\delta_c.
}
\]

The mass itself is recoverable from the profile:

\[
\boxed{
M=\frac{2}{\pi r^2}\int_{\mathbb R}V_r(a)\,da.
}
\]

So after normalization, “all zeros on the line” becomes a **universal one-dimensional shape condition** rather than an unknown parameter fit.

## 6. Exact edge-conditioning law

As `\delta\downarrow0`,

\[
\boxed{
K_r(r-\delta)
=\frac{4\sqrt2}{3\sqrt r}\,\delta^{3/2}
+\frac{\sqrt2}{15r^{3/2}}\,\delta^{5/2}
+O(\delta^{7/2}).
}
\]

Therefore the signal near an outer support edge dies with the universal `3/2` power. For an extreme atom of multiplicity `m`, once `\delta` is smaller than the gap to the next horizontal atom,

\[
V_r(x_{\max}+r-\delta)
\sim
m\frac{4\sqrt2}{3\sqrt r}\delta^{3/2}.
\]

This gives an analytic conditioning law for the “margin costs nodes, not capability” phenomenon observed empirically in Epoch 31. It also gives a multiplicity estimator from the leading edge coefficient.

## 7. Finite vertical bands: the honest zeta boundary

For an actual infinite zero set, integrating Jensen excess over the entire vertical line accumulates infinitely many zeros. A finite-height application therefore uses a vertical center band `[A,B]`.

For each zero, positivity gives the exact tube sandwich

\[
\sum_{A+r\le\gamma\le B-r}
 m_\rho K_r(a-\beta)
\le
\int_A^B J_r(a+it)\,dt
\le
\sum_{A-r<\gamma<B+r}
 m_\rho K_r(a-\beta).
\]

Thus the fixed-radius horizontal inversion is exact for a genuinely finite divisor or an isolated band whose halo is controlled. Without that halo control, a finite-band zeta scan is a rigorous tube detector/sandwich, not a magically isolated window.

This distinction prevents the new theorem from being overread as a blind high-height RH computation.
