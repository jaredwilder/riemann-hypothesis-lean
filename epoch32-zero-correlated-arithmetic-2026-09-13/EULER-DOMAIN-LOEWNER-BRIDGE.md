# Euler-domain Löwner bridge for the Riemann xi logarithmic derivative

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact corollary/synthesis of classical Pick criteria, Löwner theory, and the reciprocal-square Cauchy coordinate. **RH remains open.**

## 1. Coordinate

Write

\[
s=\frac12+u,
\qquad
\lambda=-u^{-2},
\qquad
u=(-\lambda)^{-1/2}>0
\]
for real negative `lambda`, and define

\[
\boxed{
F(\lambda)
:=u\,\frac{\xi'}{\xi}\!\left(\frac12+u\right).
}
\tag{1}
\]

The recent self-weighted Hamburger/Cauchy formulation of Rouyea--Bourgeois identifies the same function with the reciprocal-square zero transform

\[
F(\lambda)
=\sum_\rho\frac{v_\rho}{v_\rho-\lambda},
\qquad
v_\rho=-(\rho-1/2)^{-2},
\tag{2}
\]
with the standard symmetric interpretation of the zero sum.

Under RH every `v_rho` is positive real.

## 2. RH implies operator monotonicity

Assume RH. For `lambda<0`, each summand

\[
\lambda\mapsto\frac{v}{v-\lambda},
\qquad v>0,
\]
is operator-monotone increasing: if self-adjoint matrices `A<=B<0`, then

\[
vI-A\ge vI-B>0
\]
and inversion reverses order,

\[
(vI-A)^{-1}\le(vI-B)^{-1}.
\]
Multiplication by `v>0` and summation preserve the inequality.

Therefore

\[
\boxed{RH\Longrightarrow F\text{ is operator-monotone on }(-\infty,0).}
\tag{3}
\]

## 3. One Euler-product interval is enough

Conversely, suppose `F` is operator-monotone on any nonempty open interval `I` contained in `(-infinity,0)` on which (1) is analytic.

Löwner's theorem gives a holomorphic Pick extension of the real-analytic germ of `F` to the upper half-plane.

But (1), with the branch `u=(-lambda)^(-1/2)` continued from the negative axis, already has a unique meromorphic continuation into the upper half-plane. A hypothetical off-critical zero

\[
\rho=\frac12+a+i\gamma,
\qquad a\ne0,
\]
produces a nonreal pole at

\[
\lambda_\rho=-(a+i\gamma)^{-2}.
\]
By the xi symmetries one member of the corresponding pole set lies in the upper half-plane.

The Pick extension is holomorphic there. By uniqueness of analytic continuation it must agree with the meromorphic continuation of the same germ wherever both are defined, so such a nonreal pole is impossible.

Hence every xi zero lies on the critical line:

\[
\boxed{
F\text{ operator-monotone on one open negative interval}
\Longrightarrow RH.
}
\tag{4}
\]

Combining (3)--(4), one convenient choice is

\[
\boxed{
RH
\iff
F\text{ is operator-monotone on }(-1,0).
}
\tag{5}
\]

## 4. Why `(-1,0)` is arithmetically interesting

For

\[
-1<\lambda<0
\]
we have `u>1`, hence

\[
s=1/2+u>3/2.
\]
Thus the ordinary Euler product is absolutely convergent and

\[
\frac{\xi'}{\xi}(s)
=
\frac1s+\frac1{s-1}
-\frac12\log\pi
+\frac12\psi(s/2)
-\sum_{n\ge2}\frac{\Lambda(n)}{n^s}.
\tag{6}
\]

So every value in the operator-monotonicity criterion is obtained from **real, nonoscillatory, absolutely convergent prime data** plus explicit archimedean terms.

This is conceptually different from evaluating a tuned prime polynomial at an unknown zero height.

## 5. Löwner-matrix form

For distinct points

\[
\lambda_1,\ldots,\lambda_m\in(-1,0),
\]
define the Löwner matrix

\[
L_{ij}
=
\begin{cases}
\displaystyle
\frac{F(\lambda_i)-F(\lambda_j)}{\lambda_i-\lambda_j},&i\ne j,\\[1.2ex]
F'(\lambda_i),&i=j.
\end{cases}
\tag{7}
\]

Löwner's theorem gives the exact finite-battery hierarchy

\[
\boxed{
RH
\iff
L(\lambda_1,\ldots,\lambda_m)\succeq0
\text{ for every }m\text{ and every choice in }(-1,0).
}
\tag{8}
\]

Under RH, inserting (2) gives the Gram representation

\[
L_{ij}
=
\sum_\rho
\frac{v_\rho}
{(v_\rho-\lambda_i)(v_\rho-\lambda_j)},
\tag{9}
\]
which makes PSD immediate.

## 6. What this does and does not buy

Equation (8) is an RH-equivalent reformulation, not a proof.

Its potential value for the Epoch-32 program is that the entire testing interval lies in a region where the prime series is absolutely convergent and nonoscillatory. The missing arithmetic theorem becomes sharply stated:

\[
\boxed{
\text{prove all-order Löwner positivity from the real Euler-product representation (6).}
}
\]

There is no reason to expect termwise positivity. Indeed the individual prime contribution

\[
-\Lambda(n)n^{-1/2}\,u e^{-u\log n}
\]
is not itself operator-monotone; even small Löwner matrices can be indefinite. Any proof must therefore exploit compensation between prime and archimedean pieces, or a more global multiplicative structure.

## 7. Prior-art boundary

The global Pick/Nevanlinna criterion is classical. Lagarias proved that RH is equivalent to

\[
i\,\xi'/\xi(1/2-iz)
\]
belonging to the Pick/Nevanlinna class. Suzuki develops the same screw-function/Nevanlinna framework. The reciprocal-square Cauchy coordinate is also explicit in recent Rouyea--Bourgeois work, and 2026 Thorin/Stieltjes work of Polson occupies closely related territory.

Accordingly this note claims **no priority for the Pick criterion or Löwner theory**. The useful programmatic synthesis is the restriction to a real negative interval corresponding entirely to `s>1`, making the RH-equivalent matrix positivity problem readable from absolutely convergent Euler-product data.

References:

- J. C. Lagarias, positivity/Pick criterion for the Riemann xi logarithmic derivative.
- M. Suzuki, *Aspects of the screw function corresponding to the Riemann zeta-function*, J. London Math. Soc. (2023).
- B. Rouyea and C. Bourgeois, *Self-Weighted Hamburger Rigidity for the Riemann Xi Function* (2026 preprint).
