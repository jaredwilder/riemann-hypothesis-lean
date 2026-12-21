# Finite endpoint-moment cancellation from vertical width

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact finite-compression theorem for the endpoint phase-moment hierarchy. **RH remains open.**

## 1. Setup

Let `nu` be a probability measure supported in a real interval of dimensionless diameter `d`, and let

\[
\phi(t)=\widehat\nu(t)=\int e^{iXt}\,d\nu(X).
\]

A common translation of the support multiplies `phi(t)` by a nonvanishing phase and therefore preserves the multiplicity of any zero. We may center the support interval and assume

\[
|X|\le d/2.
\]

The endpoint hierarchy of the companion note is controlled by the zero of `phi` at `t=2`.

## 2. Width barrier for a zero of order r

Suppose `phi` has a zero of order at least `r>=1` at `t=2`:

\[
\phi(2)=\phi'(2)=\cdots=\phi^{(r-1)}(2)=0.
\tag{1}
\]

For every real `t`,

\[
|\phi^{(r)}(t)|
=
\left|\int(iX)^r e^{iXt}\,d\nu(X)\right|
\le
\left(\frac d2\right)^r.
\tag{2}
\]

Taylor's theorem with integral remainder, applied from `t=2` to `t=0`, gives

\[
|\phi(0)|
\le
\frac{2^r}{r!}
\sup_{0\le t\le2}|\phi^{(r)}(t)|.
\]

Since `phi(0)=1`, (2) yields

\[
1\le\frac{d^r}{r!}.
\]

Therefore

\[
\boxed{
d\ge(r!)^{1/r}.
}
\tag{3}

Using the elementary Stirling lower bound

\[
r!\ge(r/e)^r,
\]
we obtain the transparent corollary

\[
\boxed{
r\le e\,d.
}
\tag{4}

Thus a bounded vertical window permits only finitely many exact endpoint phase-moment cancellations.

## 3. Approximate finite-jet version

The same Taylor identity gives a quantitative alternative when the first moments are merely small.

Without assuming (1),

\[
1=|\phi(0)|
\le
\sum_{k=0}^{r-1}
\frac{2^k}{k!}|\phi^{(k)}(2)|
+
\frac{d^r}{r!}.
\tag{5}

Hence whenever

\[
\frac{d^r}{r!}<1,
\]
not all of the first `r` endpoint derivatives can be arbitrarily small. For example,

\[
\boxed{
\max_{0\le k<r}|\phi^{(k)}(2)|
\ge
\frac{1-d^r/r!}
{\sum_{k=0}^{r-1}2^k/k!}.
}
\tag{6}

Equation (6) is intentionally crude but completely explicit.

In terms of endpoint moments

\[
M_k=\int X^k e^{2iX}\,d\nu(X),
\]
we have `|phi^(k)(2)|=|M_k|`. So a sufficiently narrow cluster must expose a nontrivial finite endpoint moment among the first `r` levels.

## 4. Compression interpretation

The endpoint hierarchy says that canceling the first `r` phase moments can suppress the full co-maximal signed defect to order `A^-r`.

The present theorem says the hierarchy cannot continue indefinitely inside a fixed dimensionless vertical window:

\[
\boxed{
\text{cancellation depth}
\lesssim
\text{vertical width}.
}
\]

Thus the infinite hierarchy has a finite geometric ceiling. To hide to higher algebraic order in `1/A`, the cluster must pay by spreading farther in vertical phase space.

This is a local finite-compression theorem in the exact sense sought by the noise-stripper mission: geometry bounds how many future cancellation orders are even available.

## 5. Physical-coordinate form

If the physical vertical detuning interval has width `Delta_gamma`, then

\[
d=L\Delta_\gamma.
\]

An order-`r` endpoint cancellation therefore requires

\[
\boxed{
L\Delta_\gamma
\ge(r!)^{1/r}
\ge r/e.
}
\tag{7}

Equivalently, a cluster confined to a physical resolution window `Delta_gamma=O(1/L)` can cancel only `O(1)` endpoint moments.

## 6. Relation to the explicit binomial adversaries

The companion hierarchy constructs a positive measure with a zero of order exactly `r` at `t=2` using the `r`-fold Bernoulli convolution

\[
\widehat\nu_r(t)=\cos^r(\pi t/4).
\]

Its support diameter is

\[
d_r=r\pi/2.
\]

So both the necessary bound (4) and the explicit construction have **linear** width cost in the cancellation order. The constants are not matched; optimizing the minimum support width for a prescribed endpoint-zero multiplicity is a separate extremal problem.

## 7. What remains

This theorem is geometric, not arithmetic. It does not prove that actual zeta zero clusters obey a narrow-width hypothesis, nor does it control the first nonzero endpoint moment sharply enough by itself to certify a zeta window.

It does identify a finite target: once the local vertical width is controlled, only finitely many endpoint moments can participate in exact high-order masking.
