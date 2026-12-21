# Prime-side Stieltjes peeling theorem

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact resolvent / dominant-shell theorem derived from the quotient coordinate. The underlying Stieltjes transform and xi logarithmic derivative are classical.

## 1. Genus-zero resolvent

Let `F` be the genus-zero quotient defined by

\[
\xi(s)=F(s(1-s)).
\]

Writing its zeros with multiplicity as `tau_k`, the canonical product gives

\[
-\frac{F'(t)}{F(t)}=\sum_k\frac1{\tau_k-t}.
\]

For `x>0`, set

\[
\boxed{h(x)=-\frac{F'(-x)}{F(-x)}=\sum_k\frac1{x+\tau_k}.}
\tag{1}
\]

Because `F` has order `1/2`, the zero reciprocal sum converges in the required genus-zero sense; for `x>0` the displayed resolvent and all higher derivative sums below converge absolutely.

The functional-equation quotient is arithmetically accessible through

\[
\boxed{
h(x)=\frac1{2\sigma-1}\frac{\xi'(\sigma)}{\xi(\sigma)},
\qquad
\sigma=\frac{1+\sqrt{1+4x}}2>1.}
\tag{2}
\]

## 2. Derivative moment identity

For every integer `n>=0`, termwise differentiation of (1) gives

\[
\boxed{
q_n(x):=\frac{(-1)^n}{n!}h^{(n)}(x)
=\sum_k\frac1{(x+\tau_k)^{n+1}}.}
\tag{3}
\]

Under RH every `tau_k` is positive real. Hence every term in (3) is positive and

\[
\boxed{q_n(x)>0\quad\forall x>0,\ n>=0.}
\tag{4}
\]

Thus a certified negative value is a one-number RH refutation certificate.

## 3. Off-line quotient geometry

Let

\[
\rho=\frac12-d+i\gamma,
\qquad0<d<\frac12.
\]

Then

\[
\begin{aligned}
\tau_\rho
&=\rho(1-\rho)\\
&=\gamma^2+\frac14-d^2+2id\gamma.
\end{aligned}
\]

Fix `x>0` and write

\[
x+\tau_\rho=re^{i\theta_x},
\qquad0<\theta_x<\frac\pi2.
\]

Exactly,

\[
\boxed{
\theta_x=\arctan
\left(
\frac{2d\gamma}
{x+\gamma^2+1/4-d^2}
\right).}
\tag{5}
\]

The conjugate transformed zero contributes

\[
\boxed{
2r^{-(n+1)}\cos((n+1)\theta_x)
}
\tag{6}
\]

to the real quantity `q_n(x)`.

For fixed `x,d` and `gamma->infinity`,

\[
\theta_x=\frac{2d}{\gamma}+O_{x,d}(\gamma^{-3}).
\tag{7}
\]

Therefore the first cosine sign reversal occurs at order

\[
\boxed{
n\asymp\frac{\pi\gamma}{4d}.}
\tag{8}
\]

The exact first index for the isolated pair is

\[
\boxed{
n_{\rm first}
=\left\lfloor\frac{\pi}{2\theta_x}\right\rfloor,}
\tag{9}
\]

up to the endpoint convention when `pi/(2 theta_x)` is an integer, because the contribution uses `(n+1)theta_x`.

## 4. Rigorous dominant-shell peeling theorem

Suppose a finite or absolutely summable set of already-known transformed zeros has been subtracted from (1), leaving a residual resolvent `h_res`.

Assume the residual zero set contains a conjugate pair

\[
\tau,\bar\tau,
\qquad |x+\tau|=r,
\]

and every other residual zero satisfies

\[
|x+\tau_k|\ge r_2>r.
\]

For an integer `n_0>=0`, define the finite tail constant

\[
S_{n_0}
=\sum_{k\ne\tau,\bar\tau}
|x+\tau_k|^{-(n_0+1)}.
\]

Then for every `n>=n_0`,

\[
q_n^{\rm res}(x)
=2r^{-(n+1)}\cos((n+1)\theta)
+E_n,
\]

with

\[
\boxed{
|E_n|
\le
S_{n_0}\,r_2^{-(n-n_0)}.}
\tag{10}
\]

Equivalently, relative to the single-pair amplitude,

\[
\boxed{
\frac{|E_n|}{2r^{-(n+1)}}
\le
\frac{S_{n_0}r^{n_0+1}}2
\left(\frac r{r_2}\right)^{n-n_0}.}
\tag{11}
\]

Since `r/r_2<1`, the right side decays exponentially.

Hence every index satisfying

\[
\cos((n+1)\theta)
<-
\frac{S_{n_0}r^{n_0+1}}2
\left(\frac r{r_2}\right)^{n-n_0}
\]

has

\[
\boxed{q_n^{\rm res}(x)<0.}
\tag{12}
\]

Because a nonzero angle has infinitely many negative cosine values along an infinite subsequence, a unique nonreal dominant residual pair is eventually detected.

This is the exact mathematical role of **peeling**: remove nearer positive-real poles until a hypothetical exceptional pair is the leading residual shell.

## 5. Why `x=2` is a useful arithmetic point

The coordinate relation

\[
x=\sigma(\sigma-1)
\]

gives

\[
\boxed{x=2\iff\sigma=2.}
\]

At `sigma=2`, the prime series for `zeta'/zeta` is absolutely convergent with comfortable margin. Meanwhile, for high zeros, adding `x=2` to the real part of `tau` does not alter the leading angular law `theta~2d/gamma`.

Thus `x=2` offers a clean compromise:

- direct absolutely convergent arithmetic evaluation;
- essentially optimal high-height phase sensitivity for this coordinate.

## 6. What remains unproved

The theorem above does not supply, by itself:

- a practical certified subtraction of all lower poles to arbitrary height;
- a sharp rigorous tail constant `S_n0` at the needed scale;
- numerically stable evaluation of extremely high derivative moments;
- a treatment of degenerate equal-modulus shells containing several transformed zeros.

Those are the actual next burdens. The conceptual route is now explicit: **prime-side resolvent -> verified pole peeling -> dominant-shell phase test.**
