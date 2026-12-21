# Bernstein / Pringsheim pole-removal barrier

**Author:** Jared Wilder  
**Date:** 2026-09-14  
**Status:** exact structural no-go for scalar positivity after removing the Euler main pole. **RH remains open.**

## 1. Positive Euler coordinate before pole removal

For every real `sigma0>1`, the absolutely convergent Dirichlet series gives

\[
-\frac{\zeta'}{\zeta}(\sigma_0-z)
=\sum_{n\ge2}\frac{\Lambda(n)}{n^{\sigma_0-z}}
=\sum_{k\ge0}
\left[
\sum_{n\ge2}\frac{\Lambda(n)(\log n)^k}{n^{\sigma_0}}
\right]\frac{z^k}{k!}.
\]

Every Taylor coefficient is strictly nonnegative. Equivalently,

\[
-\frac{\zeta'}{\zeta}(s)
=\int_0^\infty e^{-st}\,d\mu(t),
\qquad
\mu=\sum_{n\ge2}\Lambda(n)\,\delta_{\log n},
\]

for `Re s>1`.

Thus the unrenormalized Euler logarithmic derivative is a Laplace transform of a positive measure. The first real singularity at `s=1` is therefore perfectly consistent with Pringsheim/Bernstein positivity.

## 2. Exact signed measure after removing the pole

For `Re s>1`,

\[
\frac1{s-1}
=\int_0^\infty e^{-st}e^t\,dt.
\]

Hence the pole-subtracted function

\[
G(s):=-\frac{\zeta'}{\zeta}(s)-\frac1{s-1}
\]

has the exact inverse-Laplace representation

\[
\boxed{
G(s)=\int_0^\infty e^{-st}\,d\nu(t),
\qquad
\nu=\sum_{n\ge2}\Lambda(n)\delta_{\log n}-e^t\,dt.
}
\]

The measure `nu` has positive atoms at the arithmetic times `log n` and a strictly negative absolutely continuous part between them.

Therefore `nu` is not a positive measure, and `-nu` is not a positive measure either.

By uniqueness of the representing measure in Bernstein's theorem, neither

\[
G
\quad\text{nor}\quad
-G
\]

is completely monotone on `(1,infinity)`.

This is an exact no-go, not an asymptotic estimate.

## 3. Meaning for the RH program

The obstruction is structural:

- before main-term removal, scalar Euler positivity is automatic but the `s=1` pole dominates every RH-relevant off-line zero;
- after main-term removal, the inverse-Laplace object is necessarily signed, so scalar coefficient/completely-monotone positivity is destroyed;
- known critical-line zeros already demand oscillation in any scalar pole-removed coordinate.

Thus a scalar Pringsheim/Bernstein argument cannot simply replace the adaptive Toeplitz program.

The Toeplitz/Herglotz cone is exactly the more flexible positivity structure needed here: under RH it permits singularities on the unit-circle boundary while forbidding interior off-line poles.

## 4. Relation to Epoch 39

Epoch 39 rewrites the prime contribution of a PSD rank-one test as autocorrelation samples at

\[
t_m=c\log m.
\]

The signed measure above is the continuum version of the same main-term cancellation seen in the two-lobe experiment:

\[
\text{prime atoms}
\;\;\leftrightarrow\;\;
\sum\Lambda(n)\delta_{\log n},
\qquad
\text{arch/main term}
\;\;\leftrightarrow\;\;
e^t dt.
\]

An all-prime annihilator therefore cannot leave a positive scalar remainder after the pole is removed. Any successful separator must use matrix/Toeplitz positivity or additional zeta-specific structure.

## 5. Prior-art boundary

Bernstein's theorem, uniqueness of Laplace transforms of positive measures, Pringsheim's theorem, and the von Mangoldt Dirichlet series for `-zeta'/zeta` are classical. No novelty is claimed for those ingredients.

The purpose of this note is route adjudication inside the adaptive Cayley/Laguerre program.

\[
\boxed{\textbf{RH remains open.}}
\]
