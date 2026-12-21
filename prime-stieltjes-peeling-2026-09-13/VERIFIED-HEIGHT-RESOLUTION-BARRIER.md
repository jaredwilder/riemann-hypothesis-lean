# Verified-height resolution barrier — why brute-force all-order scans cannot outrun the known zero frontier

**Author of this calibration:** Jared Wilder  
**Date:** 2026-09-13  
**External input:** Dave Platt and Tim Trudgian, *The Riemann hypothesis is true up to 3·10^12*, Bull. London Math. Soc. 53 (2021), 792–797.  
**Status:** exact consequence of the published verified-height theorem plus the resolution laws in this repository. **Not an RH proof.**

## 1. External verified frontier

Platt–Trudgian rigorously verified using interval arithmetic that every nontrivial zeta zero

\[
0<\gamma\le H,
\qquad H=3\cdot10^{12},
\]

lies on the critical line. Their published paper additionally states that these zeros are simple.

Therefore any hypothetical first off-line zero must satisfy

\[
\boxed{\gamma>H.}
\tag{1}
\]

## 2. Reciprocal/Li coordinate: at least `1.8e25` orders for one e-fold

For a hypothetical

\[
\rho=\frac12-d+i\gamma,
\qquad0<d<\frac12,
\]

the reciprocal/Li packet proves

\[
\log R
\le
\frac{d}{\gamma^2+(1/2-d)^2}
<\frac1{2\gamma^2}.
\]

Hence its e-fold order satisfies

\[
\boxed{
n_e=\frac1{\log R}>2\gamma^2.}
\tag{2}
\]

Using (1),

\[
\boxed{
n_e>2H^2=1.8\times10^{25}.}
\tag{3}
\]

This is before the additional `gamma^{-4}` weight suppression in the estate's absolutely convergent reciprocal-moment criterion.

Thus no direct computation of Li/reciprocal powers to merely large finite order can plausibly overtake the already verified zero height. The order-60 Epoch-31 run was a software/crosscheck result, not support reach.

## 3. Prime-Stieltjes coordinate: linear is far better, but still trillions of orders

At a fixed arithmetic base point `x>0`, the quotient-zero angle is

\[
\theta_x
=\arctan
\frac{2d\gamma}
{x+\gamma^2+1/4-d^2}.
\]

Since `2d<1` and the denominator exceeds `gamma^2`,

\[
0<\theta_x
<\arctan\frac1\gamma
<\frac1\gamma.
\tag{4}
\]

For the isolated conjugate pair, a derivative-moment sign reversal cannot occur until

\[
(n+1)\theta_x>\frac\pi2.
\]

Combining with (4), every possible first sign reversal obeys

\[
\boxed{
n+1>\frac{\pi\gamma}{2}.}
\tag{5}
\]

Therefore any unseen off-line zero beyond the verified frontier requires

\[
\boxed{
n+1>\frac{\pi H}{2}
\approx4.712388980\times10^{12}.}
\tag{6}
\]

This assumes the mathematically best-case scenario for the route: all nearer poles have already been peeled perfectly and no equal-modulus shell complicates the residual.

The Stieltjes route improves the intrinsic height scaling from quadratic to linear, but the absolute verified frontier still puts naive order enumeration in the **trillions**.

## 4. Consequence for one-laptop research strategy

The verified-height theorem changes what counts as a serious route.

Direct strategies of the form

- “compute more Li coefficients”;
- “check more reciprocal moments”;
- “push derivative/finite-difference order higher”

cannot realistically bridge the current support frontier by raw order enumeration.

A viable route must instead prove a theorem that **propagates an infinite family from finite information** or amplifies a hypothetical exception without paying the raw order cost.

Examples of the required logical type are:

- recurrence/tail control proving all later signs from a finite certified seed;
- monotonicity or comparison that collapses the all-order hierarchy;
- a rank/inertia theorem whose finite compression counts exceptions without resolving them one order at a time;
- analytic continuation / unique continuation converting a finite-domain inequality into support confinement;
- a rigidity theorem making a single off-line pair contradict an arithmetic inequality at bounded complexity.

This is not merely a compute-budget judgment. Equations (3) and (6) are mathematical resolution barriers induced by the known verified zero height.

## 5. Magnitude

The post-export mine has therefore reached a useful negative conclusion:

> **The estate now contains exception-sensitive coordinates, but the known verified-height frontier proves that brute-force use of those coordinates is the wrong scaling regime. The remaining problem is theorem compression: replace trillions-to-10^25 orders by a finite structural argument.**
