# Exact Cayley-center optimization for an off-line zero

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact geometric optimization / cross-coordinate synthesis. **RH remains open.**  
**Prior-art boundary:** Cayley/Hardy/Pick coordinates for RH are classical and active; the 2026 Rouyea–Bourgeois Chebyshev/Hardy program explicitly compares fixed-local and scale-adaptive coordinates. No priority claim is made for the broad mechanism. The point of this note is the exact one-parameter optimization and its quantitative fixed-center penalty.

## 1. Half-plane Cayley family

Write

\[
u=s-\frac12.
\]

For a real center `c>0`, define the half-plane Cayley coordinate

\[
\boxed{
r_c(u)=\frac{c-u}{c+u}.
}
\tag{1}
\]

The critical line `Re u=0` maps to the unit circle. An off-critical zero in the right half-plane has

\[
u_\rho=a+i\gamma,
\qquad a>0,
\]
so `|r_c(u_rho)|<1`.

Define its Green escape exponent

\[
\boxed{
g(c;a,\gamma):=-\log|r_c(a+i\gamma)|.
}
\tag{2}
\]

Directly,

\[
\boxed{
g(c;a,\gamma)
=\frac12\log
\frac{(c+a)^2+\gamma^2}
{(c-a)^2+\gamma^2}.
}
\tag{3}
\]

A coefficient or trace sensitive to the corresponding interior pole naturally amplifies at the rate `exp(n g)`.

## 2. Exact optimal center

Put

\[
R=\sqrt{a^2+\gamma^2}=|u_\rho|.
\]

Differentiate (3):

\[
\frac{\partial g}{\partial c}
=
\frac{c+a}{(c+a)^2+\gamma^2}
-
\frac{c-a}{(c-a)^2+\gamma^2}.
\]

The numerator after combining denominators is

\[
2a(R^2-c^2).
\]

Therefore `g` is strictly increasing for `0<c<R`, strictly decreasing for `c>R`, and has the unique maximum

\[
\boxed{c_{\rm opt}=R=\sqrt{a^2+\gamma^2}.}
\tag{4}
\]

At this center,

\[
\boxed{
g_{\max}
=\frac12\log\frac{R+a}{R-a}
=\operatorname{artanh}\!\left(\frac aR\right).
}
\tag{5}
\]

For `gamma >> a`,

\[
\boxed{
g_{\max}=\frac a\gamma+O\!\left(\frac{a^3}{\gamma^3}\right).}
\tag{6}
\]

Hence one e-fold of pole amplification requires order

\[
\boxed{n\asymp\frac\gamma a}
\tag{7}
\]

at the optimally adapted center.

## 3. Fixed-center penalty

For a fixed center `c=O(1)` and `gamma -> infinity`, expansion of (3) gives

\[
\boxed{
g(c;a,\gamma)
=\frac{2ac}{\gamma^2}
+O_{a,c}(\gamma^{-4}).}
\tag{8}
\]

Thus a fixed local coordinate has e-fold resolution

\[
\boxed{n\asymp\frac{\gamma^2}{2ac}.}
\tag{9}
\]

This is the same quadratic-height magnification scale already seen in fixed-center Li/reciprocal-spectrum coordinates.

The exact optimization therefore makes the tradeoff explicit:

\[
\boxed{
\text{fixed center: }\gamma^2/a
\qquad\longrightarrow\qquad
\text{adaptive center: }\gamma/a.
}
\tag{10}
\]

The improvement is geometric, not computational.

## 4. Constant-factor dyadic scan

Write

\[
t=\frac cR,
\qquad
\alpha=\frac aR\in(0,1).
\]

Then (3) becomes

\[
\boxed{
g(c;a,\gamma)
=\operatorname{artanh}\!\left(
\frac{2t}{1+t^2}\alpha
\right).}
\tag{11}
\]

If `c` is chosen within a factor two of the optimal radius,

\[
\frac12\le t\le2,
\]
then

\[
\frac{2t}{1+t^2}\ge\frac45.
\]

Therefore

\[
\boxed{
g(c;a,\gamma)
\ge
\operatorname{artanh}\!\left(\frac45\frac aR\right).}
\tag{12}
\]

For high zeros this is

\[
\boxed{g(c;a,\gamma)\ge
\left(\frac45+o(1)\right)\frac a\gamma.}
\tag{13}
\]

Consequently a dyadic set of centers

\[
1,2,4,8,\ldots,2^J
\]
contains, for every `R<=2^J`, a center attaining a constant fraction of the optimal asymptotic Green escape.

Thus up to height `T`, only `O(log T)` center scales are needed to recover the **linear-height** pole-amplification exponent within a fixed factor.

## 5. Correct arithmetic direction: adaptive centers go deeper into the Euler domain

For this Cayley family the real center `u=c` corresponds to

\[
\boxed{s_0=\frac12+c.}
\tag{14}
\]

Therefore increasing `c` does **not** move the evaluation point toward the critical line. It moves it farther to the right.

At the optimally adapted center

\[
c\sim\gamma,
\]
we have

\[
\boxed{s_0\sim\gamma+\frac12,}
\]
which lies extremely deep in the absolutely convergent Euler-product half-plane. The prime series

\[
-\frac{\zeta'}{\zeta}(s_0)
=\sum_{n\ge2}\frac{\Lambda(n)}{n^{s_0}}
\]
and all of its ordinary `s`-derivatives converge more strongly, not less strongly, as the center grows.

This correction materially changes the research seam. The real tradeoff is **not**

> spectral resolution versus Euler-product convergence.

Both improve when the center tracks the height. The real cost is instead **derivative/trace order**: although the center value is arithmetically ultra-local, the coefficient order needed to expose an off-line pole is `n~gamma/a`, and high derivatives of the tiny Euler-product tail can compensate the pointwise exponential damping.

That high-order compensation is analyzed in `ADAPTIVE-LAGUERRE-PRIME-PHASE-TRANSITION.md`.

## 6. Meaning for the estate

The theorem explains, in one coordinate, why several earlier criteria separate into two classes:

- fixed-center Li / reciprocal / local Euler derivatives naturally pay `gamma^2/a`;
- adaptive Möbius/Cayley scans can improve the spectral amplification to `gamma/a`, at the cost of scanning the center and taking high trace order.

Together with (14), this produces a sharper programmatic target:

\[
\boxed{
\text{high spectral resolution at }c\sim\gamma
\quad+\quad
\text{absolutely convergent Euler data at }s_0\sim\gamma
\quad\longrightarrow\quad
\text{understand the high-order filter compensation.}
}
\]

The exact formulas (4)--(14) quantify this route without zero-density or heuristic phase arguments.