# Projection-angle retention bound for the arithmetic kernel reservoir

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact finite-dimensional theorem and frozen Epoch-34 calibration. **RH remains open.**

## 1. Setup

Let `K` be the exact rank-four Toeplitz block of one hypothetical off-line quartet from Epoch 35, acting on `C^(N+1)`, and let `A` be any Hermitian arithmetic matrix.

Write

\[
\mathcal R=\operatorname{ran}K,
\qquad
\mathcal Z=\ker K,
\]

with orthogonal projections `P_R` and `P_Z`. For `N>=3`,

\[
\dim\mathcal R=4,
\qquad
\dim\mathcal Z=N-3.
\]

The kernel-reservoir theorem in the Epoch-35 README shows that a negative target direction can be corrected to exact arithmetic null whenever `A|_Z` contains the opposite sign. The issue is therefore quantitative: how large an opposite-sign arithmetic direction survives projection away from the four-dimensional target range?

---

## 2. Exact projection identity

Let `y` be a unit eigenvector of `A`,

\[
Ay=\lambda y,
\qquad \lambda<0.
\]

Set

\[
r=P_{\mathcal R}y,
\qquad
z=P_{\mathcal Z}y=y-r,
\qquad
\delta=\|r\|^2.
\]

Then

\[
\|z\|^2=1-\delta.
\]

Because `Ay=lambda y`, one has exactly

\[
\begin{aligned}
z^*Az
&=(y-r)^*A(y-r)\\
&=\lambda-2\lambda\delta+r^*Ar.
\end{aligned}
\tag{1}
\]

Define the arithmetic top eigenvalue on the target range

\[
\alpha_{\mathcal R}
:=\lambda_{\max}(A|_{\mathcal R}).
\]

Then

\[
r^*Ar\le\alpha_{\mathcal R}\delta,
\]

so

\[
\boxed{
\frac{z^*Az}{\|z\|^2}
\le
\frac{\lambda+\delta(\alpha_{\mathcal R}-2\lambda)}{1-\delta}.
}
\tag{2}
\]

This is an exact finite-dimensional inequality. No asymptotic argument is used.

---

## 3. Opposite-sign reservoir lower bound

Define

\[
\beta_-:=-\lambda_{\min}(A|_{\mathcal Z}).
\]

If

\[
\lambda+\delta(\alpha_{\mathcal R}-2\lambda)<0,
\]

then (2) gives

\[
\boxed{
\beta_-
\ge
\frac{|\lambda|-\delta(\alpha_{\mathcal R}+2|\lambda|)}{1-\delta}
>0.
}
\tag{3}
\]

Thus one strong negative arithmetic eigenvector survives into the target kernel whenever its squared overlap with the four-dimensional target range is small enough.

The positive-sign statement is identical after replacing `A` by `-A`.

Equation (3) is materially sharper than pure codimension interlacing when the strong arithmetic eigendirection is nearly orthogonal to the target packet.

---

## 4. Quantitative target-retention corollary

Let `x in R` be a unit negative target direction,

\[
k=x^*Kx<0,
\qquad
a_x=x^*Ax>0.
\]

The kernel-reservoir correction theorem gives an exact arithmetic-null unit vector `d` satisfying

\[
\boxed{
d^*Ad=0,
\qquad
d^*Kd
\le
\frac{k}{1+a_x/\beta_-}.
}
\tag{4}
\]

Combining (3) and (4), define

\[
\beta_{\rm angle}
:=
\frac{|\lambda|-\delta(\alpha_{\mathcal R}+2|\lambda|)}{1-\delta}.
\]

Whenever `beta_angle>0`,

\[
\boxed{
d^*Kd
\le
\frac{k}{1+a_x/\beta_{\rm angle}}
<0.
}
\tag{5}
\]

So the quantitative arithmetic-null retention problem has been reduced to three finite quantities:

\[
\boxed{
\lambda,
\qquad
\delta=\|P_{\mathcal R}y\|^2,
\qquad
\alpha_{\mathcal R}.
}
\]

Only `delta` is genuinely an angle variable. The target range has dimension four exactly.

---

## 5. Comparison with codimension-four interlacing

Let the eigenvalues of `A` be

\[
\lambda_1\le\cdots\le\lambda_{N+1}.
\]

Since `Z` has codimension four, Cauchy interlacing gives

\[
\lambda_{\min}(A|_{\mathcal Z})\le\lambda_5(A).
\]

Hence, if `lambda_5(A)<0`,

\[
\boxed{
\beta_-\ge-\lambda_5(A).
}
\tag{6}
\]

This is a useful universal fallback, but it ignores the orientation of the target range. Equation (3) uses that orientation explicitly and can be vastly stronger.

---

## 6. Frozen Epoch-34 calibration

Use the frozen arithmetic matrix from Epoch 34:

\[
c=20,
\qquad a=0.49,
\qquad N=60,
\qquad X=403.
\]

The strongest negative eigenvalue of `A` is

\[
\lambda=-9.501352635213333\ldots
\]

and its normalized eigenvector has target-range overlap

\[
\boxed{
\delta=0.0671468627783057\ldots
}
\]

Only about `6.7%` of its squared norm lies in the four-dimensional quartet range.

The target-range arithmetic top eigenvalue is

\[
\alpha_{\mathcal R}=28.04377717327076\ldots
\]

Therefore (3) certifies

\[
\boxed{
\beta_-
\ge6.798850409887347\ldots
}
\]

without diagonalizing the 57-dimensional target kernel.

The actual kernel value is

\[
\beta_-^{\rm actual}=8.821322049025923\ldots
\]

For the most-negative target eigenvector,

\[
k=-13.36971673995544\ldots,
\qquad
a_x=15.48918034984145\ldots
\]

so the angle theorem alone gives the certified arithmetic-null retention

\[
\boxed{
d^*Kd\le-4.078364083280269\ldots<0.}
\]

The explicit one-vector kernel correction gives about `-5.378`, and the full Finsler optimum is about `-6.682766`.

For comparison, the purely interlacing-based fifth negative eigenvalue is only about

\[
-2.60\times10^{-7},
\]

so dimension counting alone loses roughly seven orders of magnitude in the reservoir strength.

---

## 7. KBK consequence

The load-bearing asymptotic variable is now exposed:

\[
\boxed{
\delta(c)
=\|P_{\mathcal R(c)}y_-(c)\|^2,
}
\]

where `y_-(c)` is a strong negative arithmetic direction and `R(c)` is the four-dimensional target geometric-mode space.

This is precisely an **angle problem** between:

- the four Cayley modes of a hypothetical off-line quartet; and
- the strong negative spectrum of the finite active arithmetic Toeplitz matrix.

Epoch 33 already developed exact Hardy/Gram angle machinery between target geometric modes and generalized-Laguerre prime filters. The next question is therefore no longer an opaque high-dimensional SDP problem. It is whether that angle technology can control `delta(c)` strongly enough at the self-consistent polylogarithmic scale.

That is the next mountain.

---

## 8. Scope

Projection identities, Cauchy interlacing, and Rayleigh bounds are classical linear algebra. No broad novelty claim is made for those ingredients.

The point recorded here is the exact specialization produced by the Epoch-35 rank-four collapse: the arithmetic retention problem is reduced to the angle between one strong arithmetic eigendirection and a **four-dimensional zeta quartet packet**.

\[
\boxed{\textbf{RH remains open.}}
\]
