# Isolated `sinh` stripper — asymptotic theorem repaired

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** second adjudication repair of the qualitative K25/K26 scale. This is an isolated-defect theorem, not RH.

The first adjudication correctly rejected the source's replacement of a variable unit-interval zero count by one constant on an informal "effective frequency window." That invalidates the exact finite constant as filed.

It does **not** kill the asymptotic stripper scale.

## 1. Setup

Let

\[
\psi_{a,L}(u)=\sinh(au)\mathbf 1_{[-L,L]}(u),
\qquad
F(t)=\int_{-L}^{L}\psi_{a,L}(u)e^{-itu}\,du,
\]

and

\[
S=\|\psi_{a,L}\|_2^2
=\frac{\sinh(2aL)}{2a}-L.
\]

Let `Gamma` be any multiset of legal critical-line ordinates satisfying the standard unit-interval count

\[
M(x):=\#\{\gamma\in\Gamma:|\gamma-x|\le1/2\}
\le A\log(|x|+3)+B.
\tag{1}
\]

For zeta, such an unconditional bound follows from the classical Riemann-von Mangoldt zero count.

## 2. Weighted Gallagher bound

The exact cell inequality gives

\[
\sum_{\gamma\in\Gamma}|F(\gamma-Y)|^2
\le
\int_{\mathbb R}M(Y+t)
\left(|F(t)|^2+|F(t)F'(t)|\right)dt.
\tag{2}
\]

Since

\[
\log(|Y+t|+3)
\le\log(Y+3)+\log(|t|+3),
\]

(1)-(2) reduce the problem to two Fourier integrals.

By Plancherel and Cauchy-Schwarz,

\[
\int |F|^2=2\pi S,
\]

and

\[
\int |F F'|
\le2\pi L S.
\tag{3}
\]

For `|t|>=1`, integration by parts gives the elementary pointwise bounds

\[
|F(t)|\le\frac{4\sinh(aL)}{|t|},
\qquad
|F'(t)|\le\frac{4L\sinh(aL)}{|t|}.
\tag{4}
\]

When `aL>=1`, one may use the crude uniform inequality

\[
\sinh^2(aL)\le3aS.
\tag{5}
\]

Equations (3)-(5) imply

\[
\int \log(|t|+3)
\left(|F|^2+|F F'|\right)dt
\le C_a(1+L)S
\tag{6}
\]

for a constant depending only on `a` (and an absolute constant if `a` is restricted to the critical strip range).

Therefore

\[
\boxed{
E_{\rm legal}(Y)
:=\sum_{\gamma\in\Gamma}|F(\gamma-Y)|^2
\le C_{A,B,a}(1+L)S\,[\log(Y+3)+1].
}
\tag{7}
\]

## 3. Compare with the tuned defect

For the tuned odd window, the exact quartet sign law gives a negative contribution proportional to

\[
-S^2
\]

(with the source's full quartet normalization, `-4S^2`).

Hence a target quartet of fixed displacement `a>0`, in a model where all remaining zeros are legal line zeros, is exposed whenever

\[
S>C(1+L)\log(Y+3).
\tag{8}
\]

Since

\[
S\asymp_a e^{2aL},
\]

condition (8) is satisfied by

\[
\boxed{
L=
\frac{\log\log Y+O_a(\log\log\log Y)}{2a}.
}
\tag{9}
\]

Thus the qualitative Epoch-32 K26 scale survives adjudication:

\[
\boxed{L=\frac{1}{2a}\log\log Y+O_a(\log\log\log Y).}
\]

If the compact-support explicit-formula normalization uses the autocorrelation support `2L`, the required prime range is

\[
\boxed{e^{2L}=(\log Y)^{1/a+o(1)}.}
\tag{10}
\]

## 4. What is and is not repaired

This repairs the **asymptotic legal-background stripping theorem for an isolated off-line quartet**. It does not repair:

- cluster masking by other off-line zeros;
- K52's claim to be an independent finite prime-only certificate;
- the global tail/compression problem;
- RH.

It does show that the source's central `log log Y` support phenomenon was not an artifact of the faulty finite-window occupancy shortcut. The shortcut damaged the finite constant, not the asymptotic mechanism.
