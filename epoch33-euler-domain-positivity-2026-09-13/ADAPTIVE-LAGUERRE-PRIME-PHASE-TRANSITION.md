# Adaptive Laguerre prime-filter phase transition

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact prime-tail compression theorem plus classical Plancherel–Rotach calibration. **RH remains open.**  
**Prior-art boundary:** generalized-Laguerre asymptotics and their oscillatory/exterior transition are classical (Szegő; Frenzen--Wong; DLMF §18.15). Rouyea--Bourgeois (2026) also use exact Laguerre prime filters in a different cubic Chebyshev coordinate. The contribution recorded here is the exact adaptive-center specialization and the resulting height-independent finite-prime cutoff at fixed spectral amplification depth.

## 1. General Cayley center and exact prime filter

Let

\[
u=s-\frac12,
\qquad
r=\frac{c-u}{c+u},
\qquad c>\frac12.
\]

Then

\[
u=c\frac{1-r}{1+r},
\qquad
s_c(r)=\frac12+c\frac{1-r}{1+r}.
\tag{1}
\]

The direct Chebyshev trace centered at `s0=1/2+c` has generating function

\[
U_c(r)
=\frac c2\left[
\frac{\xi'}{\xi}\!\left(\frac12+c\right)
+
\frac{\xi'}{\xi}(s_c(r))
\right].
\tag{2}
\]

For `n>=1`, the prime contribution to its coefficient is

\[
\boxed{
C_n^{\rm prime}(c)
=-\frac c2(-1)^n
\sum_{m\ge2}
\frac{\Lambda(m)}{m^{c+1/2}}
L_n^{(-1)}(2c\log m).
}
\tag{3}
\]

Indeed, for `q=log m`,

\[
m^{-s_c(r)}
=m^{-c-1/2}
\exp\!\left(\frac{2cqr}{1+r}\right),
\]
and

\[
\boxed{
\exp\!\left(\frac{x r}{1+r}\right)
=\sum_{n\ge0}(-1)^nL_n^{(-1)}(x)r^n.
}
\tag{4}
\]

## 2. Rigorous Cauchy bound for one prime power

Define the normalized Laguerre factor

\[
P_{n,c}(q)
:=e^{-cq}(-1)^nL_n^{(-1)}(2cq).
\tag{5}
\]

Equation (4) says `P_(n,c)(q)` is the `r^n` coefficient of

\[
\exp\!\left(
-cq+\frac{2cqr}{1+r}
\right).
\]

For a Cauchy circle `|z|=r<1`,

\[
\Re\frac{z}{1+z}
\le\frac r{1+r}.
\]

Therefore

\[
\boxed{
|P_{n,c}(q)|
\le
\exp\!\left\{
c\left[
q\frac{r-1}{r+1}
-\tau_c\log r
\right]
\right\},
\qquad
\tau_c:=\frac nc.
}
\tag{6}
\]

This is exact and requires no asymptotic expansion.

## 3. Sharp exponential transition

Assume

\[
\tau_c\to\tau>0.
\]

For fixed `q`, minimize the exponent in (6). The stationarity equation is

\[
\frac{2qr}{(1+r)^2}=\tau.
\tag{7}
\]

An interior solution `0<r<1` exists exactly when

\[
\boxed{q>2\tau.}
\tag{8}
\]

Write `r=e^{-eta}`. Then (7) is equivalent to

\[
\boxed{
q=2\tau\cosh^2(\eta/2).
}
\tag{9}
\]

At this saddle the exponential rate is

\[
q\frac{r-1}{r+1}-\tau\log r
=
\tau(\eta-\sinh\eta)<0.
\]

Thus for every fixed

\[
q>2\tau,
\]

\[
\boxed{
|P_{n,c}(q)|
\le
\exp\left[-cI_\tau(q)+o(c)\right],
}
\tag{10}
\]
where

\[
\boxed{
I_\tau(q)
:=\tau(\sinh\eta-\eta)>0,
\quad
q=2\tau\cosh^2(\eta/2).
}
\tag{11}
\]

For `q<=2tau`, the minimum of the elementary Cauchy exponent is reached at the boundary `r->1-` and gives only the zero exponential rate.

Classical Plancherel--Rotach asymptotics for Laguerre polynomials show that this boundary is sharp: with `x=2cq`, `n~tau c`, the region `x<4n` (`q<2tau`) is oscillatory after the natural `e^{-x/2}` normalization, while `x>4n` (`q>2tau`) is the exterior exponentially-decaying region. For `alpha=-1` one may reduce to the standard `alpha=1` formulas through

\[
L_n^{(-1)}(x)=-\frac{x}{n}L_{n-1}^{(1)}(x).
\]

Reference: NIST DLMF §18.15(iv), citing Szegő and Frenzen--Wong.

## 4. Uniform finite-prime-power tail

The one-point statement upgrades to an aggregate prime-tail theorem.

Fix

\[
Q>2\tau.
\]

Let `r_Q in (0,1)` be the saddle obtained from (7) with `q=Q`, and put

\[
\alpha_Q:=\frac{1-r_Q}{1+r_Q}>0,
\qquad
\kappa_Q:=I_\tau(Q)>0.
\]

For `c` sufficiently large and every `q>=Q`, (6) at this single radius gives

\[
\boxed{
|P_{n,c}(q)|
\le
\exp[-c\kappa_Q/2]
\exp[-c\alpha_Q(q-Q)].
}
\tag{12}
\]

The harmless factor `1/2` in the first exponent absorbs `tau_c-tau`.

Insert (12) into (3). Since `Lambda(m)<=log m`, elementary comparison with

\[
\sum_{m\ge e^Q}(\log m)m^{-1/2-c\alpha_Q}
\]
shows

\[
\boxed{
\sum_{m\ge e^Q}
\frac{\Lambda(m)}{m^{1/2}}
|P_{n,c}(\log m)|
=O_{\tau,Q}\!\left(
\operatorname{poly}(c)e^{-c\kappa_Q/2}
\right).
}
\tag{13}
\]

Consequently the entire prime contribution outside the finite set

\[
\boxed{m<e^Q}
\tag{14}
\]
is exponentially small in the adaptive center.

Because `Q>2tau` is arbitrary, the exponential-scale transition sits at

\[
\boxed{m=e^{2\tau}.}
\tag{15}
\]

This includes prime powers, not only primes.

## 5. Collision with the optimal zero-resolution scale

For a hypothetical off-line zero

\[
u_\rho=a+i\gamma,
\qquad a>0,
\]
`CAYLEY-CENTER-ESCAPE-OPTIMIZATION.md` proves that the optimal center is

\[
c=|u_\rho|\sim\gamma
\]
and the Green escape is

\[
g_{\max}\sim a/c.
\]

At trace order

\[
 n\sim\tau c,
\]
the pole amplification is therefore

\[
\exp(ng_{\max})
\sim
\boxed{e^{\tau a}.}
\tag{16}
\]

To obtain a fixed amplification depth of `K` e-folds, take

\[
\boxed{\tau\approx K/a.}
\tag{17}
\]

Equations (15)--(17) give the adaptive arithmetic cutoff

\[
\boxed{
 m\lesssim e^{2K/a}.
}
\tag{18}

The striking point is that, for fixed horizontal displacement `a>0` and fixed desired amplification `K`, this finite prime-power range is **independent of the zero height** `gamma`.

Thus an arbitrarily high hypothetical zero does not force an arbitrarily long Euler product at fixed amplification depth once the Cayley center is adapted to its height.

## 6. Important limitation: defeating a growing background can make K grow

Equation (18) is a fixed-amplification theorem, not an RH proof.

For the unnormalized Chebyshev trace, the legal total mass at center `c` grows roughly like

\[
A_0(c)
=c\,\frac{\xi'}{\xi}\!\left(\frac12+c\right)
\asymp c\log c.
\]

If one insists on making a single pole contribution exceed this whole mass by raw coefficient growth, one may need

\[
K\asymp\log c.
\]

Then (18) becomes a polynomial-in-height cutoff rather than a height-independent one:

\[
 e^{2K/a}=c^{O(1/a)}.
\]

So the theorem identifies a genuine finite arithmetic compression but does not yet solve the background/masking problem in the adaptive trace.

The next target is therefore precise:

\[
\boxed{
\text{combine adaptive finite-prime compression with a normalized or localized positivity test
that does not require }K\sim\log c.
}
\]

## 7. Conceptual consequence

The pointwise Euler factors at `s0=1/2+c` are exponentially tiny when `c` is large. High trace order reverses that damping exactly at the Laguerre turning point.

The correct picture is not

> "the primes vanish at large Euler centers."

It is

\[
\boxed{
\text{Euler damping }m^{-c}
\quad\text{vs}\quad
\text{high-order Laguerre amplification},
}
\]

with the exact phase boundary `log m=2n/c`.

This supplies a concrete analytic mechanism for the prime--archimedean high-order compensation observed numerically in the Euler-domain Löwner experiments.