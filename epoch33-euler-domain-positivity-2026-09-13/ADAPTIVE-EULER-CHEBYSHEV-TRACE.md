# Adaptive Euler-center Chebyshev trace

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact one-parameter synthesis of the Euler-point Hausdorff criterion with the half-plane Cayley coordinate. **RH remains open.**  
**Prior-art boundary:** Pick/Cayley/Chebyshev criteria for RH are classical or have close 2026 antecedents. This note records the exact direct family attached to `EULER-POINT-HAUSDORFF-CRITERION.md`; no broad priority claim is made.

## 1. Euler center

Fix

\[
c>\frac12,
\qquad
x=c^{-2},
\qquad
s_0=\frac12+c>1.
\]

The Euler-point resolvent is

\[
F(\lambda)=u\frac{\xi'}{\xi}\!\left(\frac12+u\right),
\qquad
\lambda=-u^{-2}.
\]

At `lambda=-x`, `u=c`. Under RH, the Taylor coefficients

\[
A_k(c)=\frac{x^k}{k!}F^{(k)}(-x)
\]
form a Hausdorff moment sequence

\[
A_k(c)=\int_0^1 y^k\,d\mu_c(y).
\]

Define its Chebyshev trace

\[
\boxed{
C_n(c)=\int_0^1T_n(1-2y)\,d\mu_c(y).
}
\tag{1}
\]

Under RH,

\[
\boxed{|C_n(c)|\le C_0(c)=A_0(c)}
\qquad(n\ge0).
\tag{2}
\]

## 2. Exact generating function

The standard moment-to-Chebyshev transform gives

\[
\sum_{n\ge0}C_n(c)r^n
=
\frac{A_0(c)}2
+
\frac{1+r}{2(1-r)}
F\!\left(
-x-x\frac{4r}{(1-r)^2}
\right).
\tag{3}
\]

The transformed spectral variable is

\[
\lambda
=-x\frac{(1+r)^2}{(1-r)^2}.
\]

Hence, on the branch agreeing with `u=c` at `r=0`,

\[
\boxed{
u=c\frac{1-r}{1+r}.}
\tag{4}
\]

The prefactor in (3) cancels the factor `u` in `F`, giving

\[
\boxed{
\sum_{n\ge0}C_n(c)r^n
=
\frac c2\left[
\frac{\xi'}{\xi}\!\left(\frac12+c\right)
+
\frac{\xi'}{\xi}\!\left(
\frac12+c\frac{1-r}{1+r}
\right)
\right].
}
\tag{5}
\]

At `c=1`, this reduces to `EULER-CENTER-CHEBYSHEV-LAGUERRE-TRACE.md`.

## 3. Geometry of a hypothetical off-line zero

Let

\[
u_\rho=\rho-\frac12=a+i\gamma,
\qquad a>0.
\]

Its pole in the `r`-disk is

\[
\boxed{
r_\rho(c)=\frac{c-u_\rho}{c+u_\rho}.}
\tag{6}
\]

Thus

\[
-\log|r_\rho(c)|
=
\frac12\log
\frac{(c+a)^2+\gamma^2}
{(c-a)^2+\gamma^2}.
\]

`CAYLEY-CENTER-ESCAPE-OPTIMIZATION.md` proves that the unique optimal center is

\[
\boxed{c=|u_\rho|=\sqrt{a^2+\gamma^2},}
\tag{7}
\]
where the Green escape is

\[
\boxed{
-\log|r_\rho|
=\operatorname{artanh}\!\left(
\frac a{\sqrt{a^2+\gamma^2}}
\right)
\sim\frac a\gamma.
}
\tag{8}
\]

The corresponding arithmetic evaluation point is

\[
\boxed{s_0=\frac12+\sqrt{a^2+\gamma^2},}
\tag{9}
\]
which lies deeper in the absolutely convergent Euler-product region as the hypothetical zero height grows.

## 4. Exact generalized-Laguerre prime filters

For `q=log m`, equation (4) gives

\[
m^{-s_c(r)}
=m^{-c-1/2}
\exp\!\left(\frac{2cqr}{1+r}\right).
\]

Using

\[
\exp\!\left(\frac{xr}{1+r}\right)
=\sum_{n\ge0}(-1)^nL_n^{(-1)}(x)r^n,
\]
the prime part of (5) is, for `n>=1`,

\[
\boxed{
C_n^{\rm prime}(c)
=-\frac c2(-1)^n
\sum_{m\ge2}
\frac{\Lambda(m)}{m^{c+1/2}}
L_n^{(-1)}(2c\log m).
}
\tag{10}
\]

All sums are absolutely convergent for every fixed `c>1/2` and finite `n`.

## 5. RH equivalence

If RH holds, (1)--(2) hold for every `c>1/2`.

Conversely, if RH fails, take a zero in `Re rho>1/2`. For every `c>1/2`, equation (5) has a genuine pole at the interior point (6). Hence its Taylor coefficients cannot remain bounded. In particular,

\[
\boxed{
RH
\iff
\sup_n|C_n(c)|<\infty
\quad\text{for one (equivalently every) fixed }c>\frac12.
}
\tag{11}
\]

Under RH the stronger canonical bound (2) holds.

## 6. Why the adaptive family matters

A fixed center `c=O(1)` sees a high off-line zero only at the quadratic resolution scale `n~gamma^2/a`. The adapted center (7) improves the Green exponent to the linear scale `n~gamma/a` while keeping the evaluation point in the Euler-product domain.

The apparent paradox that the prime series is then pointwise tiny is resolved by the high-order Laguerre filter. `ADAPTIVE-LAGUERRE-PRIME-PHASE-TRANSITION.md` proves that at order `n~tau c`, the exponential Euler damping is canceled for prime powers with

\[
\log m<2\tau,
\]
while the tail above every fixed `Q>2tau` is exponentially suppressed in `c`.

Thus the adaptive trace is the common object behind:

\[
\boxed{
\text{Euler-domain arithmetic}
\longleftrightarrow
\text{linear-height Cayley resolution}
\longleftrightarrow
\text{finite active prime sector at fixed amplification depth}.
}
\]

The unsolved step is to turn that exact compression into an all-height boundedness/positivity theorem.