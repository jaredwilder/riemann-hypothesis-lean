# Vertical-variance barrier and uniform floor for co-maximal quartet clusters

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact theorem for horizontally co-maximal positive packet measures. **RH remains open.**

## 1. Co-maximal packet measure

Fix `a>0` and `L>0`. Let `nu` be a finite positive measure of total mass one on the vertical-detuning parameter `xi`.

For a horizontally co-maximal packet at `(a,xi)`, the raw quartet kernel is

\[
2\cosh(a(u-v))e^{i\xi(u-v)}.
\]

Averaging against `nu` gives the continuous Hermitian kernel

\[
\boxed{
K_\nu(u,v)
=2\cosh(a(u-v))\,\widehat\nu(u-v),
}
\tag{1}
\]

where

\[
\widehat\nu(t)=\int e^{i\xi t}\,d\nu(\xi)
\]

is the characteristic function of the detuning distribution.

The corresponding integral operator is exactly the normalized co-maximal quartet-cluster operator.

## 2. PSD implies a characteristic-function inequality

Suppose the operator defined by (1) were positive semidefinite.

Because the kernel is continuous, positivity of the integral quadratic form implies positive definiteness of every finite point-evaluation matrix; this follows by approximating point masses with `L^1`-normalized `L^2` bump functions.

For two points separated by `t`, the `2 x 2` kernel matrix is

\[
2
\begin{pmatrix}
1 & \cosh(at)\widehat\nu(t)\\
\cosh(at)\overline{\widehat\nu(t)}&1
\end{pmatrix}.
\]

Its determinant must be nonnegative. Hence

\[
\boxed{
\cosh^2(at)|\widehat\nu(t)|^2\le1
\qquad(|t|\le2L).
}
\tag{2}
\]

## 3. Exact vertical-variance obstruction

Let

\[
\mu=\int\xi\,d\nu(\xi),
\qquad
\sigma^2=\operatorname{Var}_\nu(\xi).
\]

Since `nu` has bounded/local support in the applications here, its characteristic function is smooth at zero and

\[
|\widehat\nu(t)|^2
=1-\sigma^2t^2+O(t^4).
\]

Also

\[
\cosh^2(at)=1+a^2t^2+O(t^4).
\]

Therefore

\[
\cosh^2(at)|\widehat\nu(t)|^2
=
1+(a^2-\sigma^2)t^2+O(t^4).
\]

For (2) to hold in a neighborhood of zero it is necessary that

\[
\boxed{
\operatorname{Var}_\nu(\xi)\ge a^2.
}
\tag{3}
\]

Thus **complete co-maximal masking requires vertical variance at least the square of the horizontal displacement.**

## 4. Detuning-diameter corollary

If `nu` is supported in an interval of diameter `d`, Popoviciu's variance inequality gives

\[
\operatorname{Var}_\nu(\xi)\le\frac{d^2}{4}.
\]

Hence if

\[
\boxed{d<2a,}
\tag{4}
\]

condition (3) is impossible. Therefore the co-maximal quartet operator has a strictly negative eigenvalue for **every** positive detuning distribution supported in such an interval.

This statement allows arbitrary packet count, arbitrary positive multiplicities/weights, and arbitrarily close frequencies.

## 5. Compactness upgrades existence to a uniform negative floor

Fix a closed detuning interval `I` of diameter `d<2a`, and let `P(I)` denote the probability measures supported on `I`.

`P(I)` is weak-* compact. On the compact difference interval `[-2L,2L]`, weak-* convergence of measures supported on `I` implies uniform convergence of their characteristic functions: the family is uniformly Lipschitz and pointwise convergence upgrades to uniform convergence.

Consequently

\[
\nu\mapsto K_\nu
\]

is continuous in Hilbert--Schmidt, hence operator, norm. The bottom eigenvalue

\[
f(\nu)=\lambda_{\min}(K_\nu)
\]

is therefore continuous.

By (4), `f(nu)<0` for every `nu in P(I)`. Compactness implies the maximum is attained and is still negative. Thus there exists

\[
\boxed{c(a,L,I)>0}
\]

such that

\[
\boxed{
\lambda_{\min}(K_\nu)\le-c(a,L,I)
\quad\text{for every }\nu\in P(I).
}
\tag{5}
\]

For an empirical cluster of total positive mass/multiplicity `m`, the operator is `m K_nu`, so

\[
\boxed{
|\lambda_{\min}(Q)|\ge m\,c(a,L,I).
}
\tag{6}
\]

This is a genuine uniform-in-packet-count floor inside the co-maximal narrow-detuning regime.

The theorem is nonconstructive in the constant `c`; obtaining a sharp explicit value is a separate extremal problem.

## 6. Dimensionless form

Under the exact dilation to `[-1,1]`, put

\[
A=aL,\qquad X=\xi L.
\]

Then (3) becomes

\[
\boxed{\operatorname{Var}(X)\ge A^2}
\]

as a necessary condition for complete masking, and (4) becomes

\[
\boxed{\operatorname{diam}(X)\ge2A.}
\]

So for `A>=4`, a co-maximal cluster confined to a dimensionless vertical window narrower than `2A` cannot completely erase the signed defect, regardless of how many packets it contains.

## 7. Stability under small horizontal perturbations

The packet operator depends continuously in operator norm on both `b` and `xi`. Combine this with the uniform floor (5).

For every fixed `a,L,I` with `diam(I)<2a`, there exists `epsilon>0` such that every positive normalized packet measure supported in

\[
(a-\epsilon,a]\times I
\]

still has bottom eigenvalue bounded above by a strictly negative constant.

Thus the safe set is not restricted to the exact hyperplane `b=a`: it contains an open near-co-maximal neighborhood.

## 8. Frontier movement

The generic no-uniform-floor theorem remains correct because it allows partners with arbitrary horizontal displacements all the way down toward the line and arbitrary large complexity.

The present theorem shows that this generic pathology cannot be blamed on true co-maximal crowding alone.

A cluster capable of driving the principal signed defect arbitrarily weak must escape the safe region by doing at least one of the following:

- develop vertical detuning variance comparable to or larger than `a^2` (dimensionless spread at least `2A` in diameter);
- include a material horizontal spread away from the maximal displacement;
- or combine both effects.

This substantially narrows the local masking problem.

## 9. What is not claimed

This theorem does not give an explicit usable arithmetic constant for zeta, does not control mixed wide-spread clusters, and does not address the global all-height tail theorem. It proves a structured local spectral fact inside the adjudicated quartet model.
