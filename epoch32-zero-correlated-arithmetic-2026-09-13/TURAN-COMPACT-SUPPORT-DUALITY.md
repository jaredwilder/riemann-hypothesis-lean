# Turán / compact-support duality of the prime-side barrier

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact asymptotic comparison of two classical prime-side coordinates. **RH remains open.**

## 1. Purpose

The compact-support Weil stripper repeatedly produced the penalty

\[
e^{(1-2a)L}
\]

when one tries to dominate its off-line defect using only the absolute mass of the prime side.

The same penalty appears in the classical high-derivative / Turán coordinate. This note makes the equivalence explicit.

## 2. Logarithmic derivatives to the right of 1

Assume a hypothetical zero

\[
\rho=\beta+iY,
\qquad
\beta=\frac12+a,
\qquad
0<a<\frac12.
\]

Put

\[
c:=1-\beta=\frac12-a>0.
\]

Evaluate at

\[
s=1+\delta+iY,
\qquad \delta>0.
\]

The target zero contributes to the `k`-th derivative of the logarithmic derivative with magnitude

\[
\boxed{
T_k
=\frac{k!}{(\delta+c)^{k+1}}.
}
\tag{1}
\]

On the absolutely convergent prime side,

\[
(-1)^{k+1}\left(\frac{\zeta'}\zeta\right)^{(k)}(s)
=
\sum_{n\ge2}
\frac{\Lambda(n)(\log n)^k}{n^{1+\delta+iY}}.
\tag{2}
\]

The coefficientwise absolute majorant is

\[
A_k(\delta)
:=
\sum_{n\ge2}
\frac{\Lambda(n)(\log n)^k}{n^{1+\delta}}.
\]

As `delta -> 0+` with `k` fixed, and more generally on the classical Laplace scale relevant below,

\[
A_k(\delta)
\sim
\frac{k!}{\delta^{k+1}},
\tag{3}
\]

reflecting the pole of `-zeta'/zeta` at `1`.

Therefore the target-to-absolute-prime ratio is asymptotically

\[
\boxed{
\frac{T_k}{A_k(\delta)}
\sim
\left(\frac{\delta}{\delta+c}\right)^{k+1}.
}
\tag{4}
\]

It is always below one. Absolute coefficient control alone can never isolate the target.

## 3. Match the prime logarithmic scale to compact support

The Mangoldt-Laplace weight in (2) is, on logarithmic coordinate `x=log n`, proportional to

\[
x^k e^{-\delta x}.
\]

Its mass is concentrated near

\[
x\approx\frac{k}{\delta}.
\]

To compare with a compact explicit-formula probe whose prime support reaches

\[
\log n\lesssim2L,
\]
set

\[
\boxed{\delta=\frac{k}{2L}.}
\tag{5}
\]

Substituting (5) into (4) gives

\[
\frac{T_k}{A_k}
\sim
\left(1+\frac{2cL}{k}\right)^{-(k+1)}.
\]

Letting the derivative order resolve the Laplace packet increasingly sharply,

\[
\boxed{
\frac{T_k}{A_k}
\longrightarrow
 e^{-2cL}
=e^{-(1-2a)L}.
}
\tag{6}
\]

Equivalently, the absolute-prime compensation cost is

\[
\boxed{e^{(1-2a)L}.}
\tag{7}
\]

This is exactly the exponent found independently in the compact-support Weil calculation.

## 4. Interpretation

The two methods are dual views of the same obstacle:

- **compact support:** truncate prime logarithms at scale `2L` and pay `e^L` absolute prime mass against an `e^(2aL)` defect;
- **Turán/high derivative:** use the Gamma/Laplace packet `x^k e^-delta x` centered at `2L`, and the ratio between the target zero distance `delta+c` and the prime singularity distance `delta` reproduces the same exponent.

So changing from a compact Fourier window to high logarithmic derivatives does **not** remove the arithmetic wall. It only changes coordinates.

## 5. What can escape

Equation (6) is an `L1` / coefficientwise-absolute barrier. It does not rule out methods that prove genuine cancellation in (2), use arithmetic correlations at a zero height, or combine several prime-side quantities with a sign structure unavailable to the absolute majorant.

It does show that a proposed escape must do more than replace the compact-support test by a classical Turán derivative: the naive majorants are quantitatively the same.

## 6. Prior-art boundary

Turán power sums, logarithmic derivatives of zeta, and Laplace localization are classical. The claim here is the explicit cross-coordinate identification of the Epoch-32 compact-support penalty with the classical derivative-coordinate penalty. No historical priority claim is made.
