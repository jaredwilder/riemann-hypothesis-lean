# Exact singular-inner Hardy geometry of the adaptive prime filters

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact Hardy-space theorem for the growing active-prime sector. **RH remains open.**

## 1. The normalized Laguerre prime generating function is inner

The adaptive Euler trace has prime coefficients

\[
(-1)^n m^{-c}L_n^{(-1)}(2c\log m).
\]

Using

\[
\sum_{n\ge0}(-1)^nL_n^{(-1)}(x)z^n
=\exp\!\left(\frac{xz}{1+z}\right),
\]
define

\[
\boxed{
S_{m,c}(z)
:=m^{-c}
\sum_{n\ge0}(-1)^nL_n^{(-1)}(2c\log m)z^n.
}
\tag{1}
\]

Then exactly

\[
\boxed{
S_{m,c}(z)
=
\exp\!\left[
-c\log m\,\frac{1-z}{1+z}
\right].
}
\tag{2}
\]

For `|z|<1`, `(1-z)/(1+z)` has positive real part. On the unit circle away from `z=-1` it is purely imaginary. Therefore `S_(m,c)` is a singular inner function with singular mass `c log m` at `-1`.

In particular,

\[
\boxed{\|S_{m,c}\|_{H^2}=1.}
\tag{3}
\]

This is an exact functional model for the generalized-Laguerre prime row.

## 2. Multiplicative semigroup law

Equation (2) immediately gives

\[
\boxed{
S_{m,c}(z)S_{n,c}(z)=S_{mn,c}(z).
}
\tag{4}
\]

So multiplication of arithmetic arguments becomes multiplication of singular inner functions. Prime powers are literally the one-parameter singular-inner semigroup sampled at the arithmetic times `c log m`.

This is the direct Hardy-space form of multiplicativity inside the adaptive trace.

## 3. Exact full Hardy Gram matrix

For positive parameters `t,u`, write

\[
S_t(z)=\exp\!\left[-t\frac{1-z}{1+z}\right].
\]

Since `S_u` is inner, on the boundary

\[
\overline{S_u}=S_u^{-1}.
\]

If `t>=u`,

\[
S_t\overline{S_u}=S_{t-u}.
\]

The Hardy inner product is the zeroth Fourier coefficient, equivalently the value at zero. Hence

\[
\langle S_t,S_u\rangle
=S_{|t-u|}(0)
=e^{-|t-u|}.
\]

For the arithmetic family `t=c log m`,

\[
\boxed{
\langle S_{m,c},S_{n,c}\rangle_{H^2}
=
 e^{-c|\log m-\log n|}
=
\left(\frac{\min(m,n)}{\max(m,n)}\right)^c.
}
\tag{5}
\]

Thus distinct prime-power filters are exactly exponentially separated in the full Hardy geometry.

If `m,n<=X` are distinct integers,

\[
|\log m-\log n|\ge\log(1+1/X),
\]
so their coherence obeys

\[
\boxed{
\mu_X(c)
\le
\exp\!\left[-c\log(1+1/X)\right].
}
\tag{6}
\]

For every polylogarithmic `X=(log c)^B`,

\[
\mu_X(c)=\exp\!\left[-c^{1-o(1)}\right].
\]

## 4. Exact evaluation at a hypothetical zero

Let

\[
u_\rho=\rho-\frac12,
\qquad
r_\rho(c)=\frac{c-u_\rho}{c+u_\rho}.
\]

The Cayley inverse is

\[
\boxed{
\frac{1-r_\rho}{1+r_\rho}
=\frac{u_\rho}{c}.
}
\tag{7}
\]

Substituting (7) into (2) gives the exact identity

\[
\boxed{
S_{m,c}(r_\rho)=m^{-u_\rho}.
}
\tag{8}
\]

So the Hardy evaluation of the Laguerre prime filter at the zero's Cayley point is precisely the original Dirichlet phase attached to that zero.

## 5. Reproducing-kernel correlations

For `r in D`, let

\[
\widehat k_r(z)
=\frac{\sqrt{1-|r|^2}}{1-\overline r z}
\]
be the normalized Hardy reproducing kernel.

Then

\[
\langle S_{m,c},\widehat k_r\rangle
=\sqrt{1-|r|^2}\,S_{m,c}(r).
\]

For `r=r_rho` and `u_rho=a+i gamma`, (8) gives

\[
\boxed{
|\langle S_{m,c},\widehat k_{r_\rho}\rangle|^2
=(1-|r_\rho|^2)m^{-2a}.
}
\tag{9}
\]

At the exact optimal center

\[
c=|u_\rho|=\sqrt{a^2+\gamma^2},
\]
we have

\[
|r_\rho|^2=\frac{c-a}{c+a},
\]
therefore

\[
\boxed{
1-|r_\rho|^2=\frac{2a}{c+a}.
}
\tag{10}
\]

## 6. Exact growing-sector projection theorem

Let

\[
\mathcal S_X=\{m\le X:\Lambda(m)>0\},
\qquad
M=|\mathcal S_X|,
\]

and let

\[
\mathcal P_{X,c}
=\operatorname{span}\{S_{m,c}:m\in\mathcal S_X\}
\subset H^2.
\]

Let `G` be their Gram matrix and `b_m=<S_(m,c),khat_(r_rho)>`. By (6), Gershgorin gives

\[
\lambda_{\min}(G)
\ge
1-(M-1)\mu_X(c).
\]

Whenever the right side is positive,

\[
\|P_{\mathcal P_{X,c}}\widehat k_{r_\rho}\|^2
=b^*G^{-1}b
\le
\frac{\sum_m|b_m|^2}
{1-(M-1)\mu_X(c)}.
\]

Using (9)--(10),

\[
\boxed{
\|P_{\mathcal P_{X,c}}\widehat k_{r_\rho}\|^2
\le
\frac{
\frac{2a}{c+a}
\displaystyle\sum_{m\in\mathcal S_X}m^{-2a}
}
{
1-(M-1)e^{-c\log(1+1/X)}
}.
}
\tag{11}
\]

This is an exact, nonasymptotic Hardy-space upper bound.

## 7. Polylogarithmic prime sector becomes orthogonal to the forbidden point

For `0<a<1/2`, crudely

\[
\sum_{m\in\mathcal S_X}m^{-2a}
\le
\sum_{2\le n\le X}n^{-2a}
\ll_a X^{1-2a}.
\]

Take any fixed `B>0` and

\[
X(c)=(\log c)^B.
\]

Then

\[
\frac{2a}{c+a}X(c)^{1-2a}\to0,
\]
while

\[
M\,e^{-c\log(1+1/X(c))}\to0
\]
exponentially.

Therefore

\[
\boxed{
\|P_{\mathcal P_{X(c),c}}\widehat k_{r_\rho}\|_{H^2}
\to0,
}
\tag{12}
\]

and hence

\[
\boxed{
\operatorname{dist}_{H^2}
\left(
\widehat k_{r_\rho},
\mathcal P_{X(c),c}
\right)
\to1.
}
\tag{13}
\]

This holds in particular at the estate's self-consistent arithmetic range

\[
X(c)=(\log c)^{1/a+o(1)}.
\]

So the **growing polylogarithmic active-prime sector is rigorously asymptotically orthogonal to the normalized Hardy evaluation functional at an optimally centered off-line zero.**

No Plancherel--Rotach approximation or numerical conditioning hypothesis is required for (11)--(13).

## 8. Dual separator

Let

\[
N_{X,c}=\mathcal P_{X,c}^{\perp}.
\]

By (13),

\[
\|P_{N_{X,c}}\widehat k_{r_\rho}\|\to1.
\]

Normalize

\[
D_c=
\frac{P_{N_{X,c}}\widehat k_{r_\rho}}
{\|P_{N_{X,c}}\widehat k_{r_\rho}\|}.
\]

Then

\[
\boxed{
\langle D_c,S_{m,c}\rangle=0
\qquad(m\le X,\ \Lambda(m)>0),
}
\tag{14}
\]

while the reproducing property gives

\[
\boxed{
|D_c(r_\rho)|
=
\frac{\|P_{N_{X,c}}\widehat k_{r_\rho}\|}
{\sqrt{1-|r_\rho|^2}}
\sim
\sqrt{\frac{c}{2a}}.
}
\tag{15}
\]

Thus there exists a unit Hardy function which annihilates every active prime filter exactly yet has increasingly large evaluation at the forbidden Cayley point.

This is an exact analytic separation theorem between the finite/polylogarithmic arithmetic noise family and a hypothetical off-line point.

## 9. What remains

The theorem is a **dual Hardy-space separation**, not by itself an RH proof. To turn `D_c` into a completed trace contradiction one must still control:

1. truncation / coefficient localization so the inactive prime tail remains negligible for the chosen separator;
2. the deterministic archimedean component (handled separately by `ARCHIMEDEAN-GEOMETRIC-MODES.md` and `AUGMENTED-ARITHMETIC-NULL-CHANNEL.md` in finite blocks);
3. cancellation among the target pole and the remaining zero-side spectrum.

But the growing-prime-sector angle itself is now closed exactly in the natural Hardy geometry.
