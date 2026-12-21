# Endpoint phase-moment law for co-maximal quartet clusters

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact asymptotic operator theorem with explicit error bound. **RH remains open.**

## 1. Dimensionless co-maximal cluster

Work on `L^2([-1,1])`. Let

\[
A=aL>0
\]

be the dimensionless horizontal displacement and let `nu` be a probability measure of dimensionless vertical detunings `X=xi L`, supported in `[-R,R]`.

Define

\[
p_X(x)=e^{(A+iX)x},
\qquad
q_X(x)=e^{(-A+iX)x}.
\]

The normalized co-maximal quartet-cluster operator is

\[
\boxed{
Q_{A,\nu}
=
\int
\left(p_X\otimes q_X^*+q_X\otimes p_X^*\right)
\,d\nu(X).
}
\tag{1}
\]

Equivalently its continuous Hermitian kernel is

\[
K_{A,\nu}(x,y)
=2\cosh(A(x-y))\widehat\nu(x-y),
\]

where

\[
\widehat\nu(t)=\int e^{iXt}\,d\nu(X).
\]

Set

\[
N_A^2:=\|p_0\|^2=\|q_0\|^2
=\frac{\sinh(2A)}A,
\]

and note

\[
\langle p_0,q_0\rangle=2.
\]

The isolated raw quartet has bottom eigenvalue

\[
\lambda_{\rm iso}(A)=-(N_A^2-2).
\tag{2}
\]

## 2. Endpoint localization

Near the right endpoint, `p_X` differs from a scalar multiple of `p_0` only by the phase variation across the boundary layer:

\[
p_X(x)-e^{iX}p_0(x)
=e^{Ax}\left(e^{iXx}-e^{iX}\right).
\]

Hence

\[
\|p_X-e^{iX}p_0\|
\le |X|D_A,
\]

where

\[
D_A^2=\int_{-1}^1(1-x)^2e^{2Ax}\,dx.
\]

By reflection,

\[
\|q_X-e^{-iX}q_0\|
\le |X|D_A.
\]

Moreover

\[
\boxed{
\frac{D_A}{N_A}
\le
\frac1{\sqrt2\,A\sqrt{1-e^{-4A}}}.
}
\tag{3}
\]

Indeed, after `y=1-x`, extend the positive integral to infinity:

\[
D_A^2
=e^{2A}\int_0^2y^2e^{-2Ay}\,dy
\le\frac{e^{2A}}{4A^3}.
\]

## 3. The leading phase moment

Define

\[
\boxed{
\alpha:=\widehat\nu(2)=\int e^{2iX}\,d\nu(X).
}
\tag{4}
\]

The endpoint-localized leading operator is

\[
B_\alpha
=
\alpha p_0\otimes q_0^*
+\overline\alpha q_0\otimes p_0^*.
\tag{5}
\]

Using the rank-one perturbation inequality and the bounds above, each packet differs from its endpoint model by at most `4|X|D_A N_A`. Therefore

\[
\boxed{
\|Q_{A,\nu}-B_\alpha\|
\le4RD_AN_A.
}
\tag{6}
\]

This is the key reduction: to leading exponential order, the entire co-maximal cluster is controlled by the single characteristic-function value `widehat nu(2)`.

## 4. Exact spectrum of the leading operator

Let `c=2=<p_0,q_0>`. The two nonzero eigenvalues of (5) are

\[
\boxed{
\lambda_\pm(B_\alpha)
=
c\Re\alpha
\pm
\sqrt{N_A^4|\alpha|^2-c^2(\Im\alpha)^2}.
}
\tag{7}
\]

The product is

\[
-|\alpha|^2(N_A^4-c^2),
\]

so for `alpha != 0` there is one positive and one negative eigenvalue.

If

\[
m_\alpha:=-\lambda_-(B_\alpha),
\]

then

\[
|m_\alpha-N_A^2|\alpha||
\le 2+\frac4{N_A^2}.
\tag{8}
\]

## 5. Explicit phase-moment theorem

Let

\[
\Lambda_A=N_A^2-2=|\lambda_{\rm iso}(A)|.
\]

Weyl perturbation together with (3), (6), and (8) gives

\[
\boxed{
\left|
\frac{-\lambda_{\min}(Q_{A,\nu})}{\Lambda_A}
-|\widehat\nu(2)|
\right|
\le E(A,R),
}
\tag{9}
\]

where one explicit choice is

\[
\boxed{
E(A,R)
=
\frac{2\sqrt2\,R}{A\sqrt{1-e^{-4A}}}
\frac{N_A^2}{N_A^2-2}
+
\frac{4+4/N_A^2}{N_A^2-2}.
}
\tag{10}
\]

In particular, uniformly over probability measures supported in a fixed bounded interval,

\[
\boxed{
\frac{|\lambda_{\min}(Q_{A,\nu})|}
{|\lambda_{\rm iso}(A)|}
=
|\widehat\nu(2)|+O_R(A^{-1})
\qquad(A\to\infty).
}
\tag{11}
\]

The finite-rank empirical zero clusters are special cases of this measure formulation.

## 6. Sharp vertical-width corollary

A common vertical translation `X -> X-X_0` unitarily conjugates the cluster operator, so its spectrum is unchanged. We may therefore center any support interval at zero.

Suppose `nu` is supported in an interval of dimensionless diameter `d<pi/2`. After centering,

\[
|X|\le d/2.
\]

The phases `e^(2iX)` then lie on an arc of angular width `2d<pi`, so

\[
\Re(e^{2iX})\ge\cos d.
\]

Hence

\[
\boxed{
|\widehat\nu(2)|\ge\cos d.
}
\tag{12}
\]

Combining (9) and (12), with `R=d/2`, gives the explicit relative floor

\[
\boxed{
\frac{|\lambda_{\min}(Q_{A,\nu})|}
{|\lambda_{\rm iso}(A)|}
\ge
\cos d-E(A,d/2).
}
\tag{13}
\]

Therefore for every fixed

\[
d<\frac\pi2,
\]

the co-maximal cluster retains a positive asymptotic fraction of the isolated defect, **independent of packet count and weights**.

Returning to physical coordinates, a vertical detuning interval of width strictly below

\[
\boxed{\frac\pi{2L}}
\]

cannot cancel the leading co-maximal defect at large `aL`.

## 7. Sharpness of the leading threshold

At the critical diameter

\[
d=\frac\pi2,
\]

take the two-point probability measure

\[
\nu=\frac12\delta_{-\pi/4}
+\frac12\delta_{\pi/4}.
\]

Then

\[
\widehat\nu(2)
=\frac12(e^{-i\pi/2}+e^{i\pi/2})=0.
\]

Equation (9) gives

\[
\frac{|\lambda_{\min}(Q_{A,\nu})|}
{|\lambda_{\rm iso}(A)|}
=O(A^{-1}).
\]

Thus `pi/2` is the sharp leading-order vertical phase-cancellation threshold.

This does **not** contradict the fixed-`A` variance barrier: for every fixed `A` such a cluster still has negative spectrum. The point is that its relative floor may decay to zero as `A` grows.

## 8. Meaning

The local co-maximal masking problem has acquired a remarkably small sufficient statistic at large support:

\[
\boxed{
\widehat\nu(2).
}
\]

The cluster's leading exponential negative strength is the magnitude of one endpoint phase moment of its vertical detuning distribution.

The next question is forced: if `widehat nu(2)=0`, which higher endpoint moments control the residual `A^{-1},A^{-2},...` defect? That hierarchy is treated separately.

## 9. Prior-art boundary

Endpoint/Laplace localization, characteristic functions, and finite-rank perturbation theory are classical tools. This note does not claim those ingredients as new. The potentially distinctive content is their exact specialization to the adjudicated RH quartet defect operator and the resulting `widehat nu(2)` masking law / `pi/2` dimensionless threshold. Historical priority remains unverified.
