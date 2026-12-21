# One radius suffices — fixed-radius Jensen tomography

**Author:** Jared Wilder  
**Date:** 2026-09-12  
**Status:** exact finite-measure Fourier theorem derived in the post-export mine; paper-proved + independent high-precision transform verifier. Not yet a dedicated Lean formalization.  
**RH status:** reconstruction theorem, not an RH proof.

## 1. The stronger question

The shrinking-radius Jensen tomography corollary shows that the normalized kernels recover the horizontal zero measure as `r -> 0`.

But the full family of radii is unnecessary.

For every single fixed `r>0`, the vertically integrated Jensen transform

\[
V_r=K_r*\mu
\]

already determines the finite horizontal measure `mu` uniquely.

## 2. Kernel

The vertical projection of the logarithmic disc kernel is

\[
K_r(x)=
\begin{cases}
2\left(\sqrt{r^2-x^2}-|x|\arccos(|x|/r)\right),& |x|<r,\\
0,& |x|\ge r.
\end{cases}
\]

Its distributional second derivative is

\[
K_r''(x)
=\frac{2\,\mathbf1_{|x|<r}}{\sqrt{r^2-x^2}}-2\pi\delta_0.
\]

Use the Fourier convention

\[
\widehat f(\xi)=\int_{\mathbb R}f(x)e^{-i\xi x}\,dx.
\]

The classical arcsine/Bessel identity is

\[
\int_{-r}^{r}\frac{e^{-i\xi x}}{\sqrt{r^2-x^2}}\,dx
=\pi J_0(r\xi).
\]

Therefore

\[
-\xi^2\widehat K_r(\xi)
=2\pi\bigl(J_0(r\xi)-1\bigr),
\]

so for `xi != 0`

\[
\boxed{
\widehat K_r(\xi)
=\frac{2\pi\bigl(1-J_0(r\xi)\bigr)}{\xi^2}.
}
\]

At zero the continuous value is

\[
\boxed{
\widehat K_r(0)=\int K_r(x)\,dx=\frac{\pi r^2}{2},
}
\]

consistent with `J_0(t)=1-t^2/4+O(t^4)`.

## 3. No Fourier blind spots

For real `t`,

\[
J_0(t)=\frac1\pi\int_0^\pi\cos(t\sin\theta)\,d\theta.
\]

If `t != 0`, the integrand is at most `1` everywhere and is strictly below `1` on a set of positive measure. Hence

\[
\boxed{J_0(t)<1\qquad(t\ne0).}
\]

Therefore

\[
\boxed{\widehat K_r(\xi)>0\quad\text{for every real }\xi.}
\]

## 4. Fixed-radius injectivity theorem

Let `mu` and `nu` be finite signed Borel measures on the real line. If

\[
K_r*\mu=K_r*\nu
\]

for one fixed `r>0`, then Fourier transformation gives

\[
\widehat K_r(\xi)\widehat\mu(\xi)
=\widehat K_r(\xi)\widehat\nu(\xi).
\]

The multiplier never vanishes, so

\[
\widehat\mu=\widehat\nu.
\]

Uniqueness of the Fourier transform of finite measures yields

\[
\boxed{\mu=\nu.}
\]

Thus:

> **One fixed-radius vertically integrated Jensen profile uniquely determines the entire finite horizontal zero divisor.**

No shrinking-radius limit is needed for injectivity.

## 5. Explicit Fourier inversion

Formally, for `xi != 0`,

\[
\boxed{
\widehat\mu(\xi)
=\widehat V_r(\xi)
\frac{\xi^2}{2\pi(1-J_0(r\xi))}.
}
\]

At `xi=0`, total mass is recovered from

\[
\widehat\mu(0)
=\frac{2}{\pi r^2}\widehat V_r(0).
\]

The inversion is therefore exact at the finite-measure level.

## 6. Conditioning

The transform is injective, but inversion is not uniformly benign at arbitrarily high frequency. Since `J_0(r xi)=O(|xi|^{-1/2})` oscillatory as `|xi| -> infinity`,

\[
\widehat K_r(\xi)\sim\frac{2\pi}{\xi^2}.
\]

So inversion amplifies high-frequency errors like a second derivative. This is a **conditioning cost, not an information-theoretic obstruction**.

That distinction matters for the campaign: the fixed-radius Jensen field contains the horizontal divisor in principle, while rigorous numerical recovery still requires sufficient precision and regularization.

## 7. Relation to the Littlewood representation

The Littlewood route gives

\[
H''=\mu,
\]

while one fixed Jensen radius gives

\[
V_r=K_r*\mu.
\]

The arcsine bridge

\[
V_r=2\pi(\mathcal A_rH-H)
\]

therefore connects two **individually injective** representations of the same finite horizontal divisor.

This is stronger than the original transcript's interpretation of the branches as separate detectors.

## 8. Verification

`verify_fixed_radius_fourier.py` independently quadratures the compact kernel and compares it with

\[
2\pi(1-J_0(r\xi))/\xi^2
\]

at several radii and frequencies, then hostile-checks positivity on a dense frequency grid. The committed 70-digit run reports maximum transform discrepancy about `3.6e-71` and no nonpositive multiplier.

## 9. Novelty boundary

The Bessel transform identity and uniqueness of Fourier transforms are classical. Targeted searches did not surface this exact fixed-radius Jensen-zero-tomography packaging in the RH context. This file therefore records the synthesis and provenance without making a certified historical-priority claim.
