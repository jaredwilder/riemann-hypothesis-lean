# Christoffel--Darboux reduction of the growing active-prime Gram matrix

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact algebraic reduction plus quantitative angle lemma. **RH remains open.**

## 1. Weighted coefficient coordinates

The prime-annihilation constraints are

\[
\sum_k d_k(-1)^kL_k^{(-1)}(x_m)=0.
\]

Introduce the invertible diagonal change of variables

\[
\boxed{e_k=d_k/\sqrt{k}.}
\tag{1}
\]

Then the same constraints become orthogonality to the weighted rows

\[
\boxed{w_m(k)=(-1)^k\sqrt{k}\,L_k^{(-1)}(x_m).}
\tag{2}
\]

The corresponding forbidden pole vector is simply reweighted to

\[
\boxed{p(k)=\sqrt{k}\,q^k.}
\tag{3}
\]

Thus the nullspace/signal-survival problem is unchanged algebraically; only the Hilbert-space metric has been chosen to expose the orthogonal-polynomial structure.

## 2. Exact alpha=-1 Christoffel--Darboux identity

For generalized Laguerre polynomials,

\[
h_k=\frac{\Gamma(k+\alpha+1)}{k!}.
\]

At the boundary value `alpha=-1` and `k>=1`,

\[
\boxed{h_k=\frac1k.}
\]

Taking the `alpha -> -1` limit of the classical Christoffel--Darboux formula gives, for `N>=1`,

\[
\boxed{
K_N(x,y)
:=\sum_{k=1}^{N}kL_k^{(-1)}(x)L_k^{(-1)}(y)
}
\tag{4}
\]

and, for `x!=y`,

\[
\boxed{
K_N(x,y)
=N(N+1)
\frac{
L_N^{(-1)}(x)L_{N+1}^{(-1)}(y)
-
L_{N+1}^{(-1)}(x)L_N^{(-1)}(y)
}{x-y}.
}
\tag{5}
\]

The confluent diagonal value is obtained by differentiation:

\[
\boxed{
K_N(x,x)
=N(N+1)
\left(
L_N^{(-1)}(x)(L_{N+1}^{(-1)})'(x)
-
(L_N^{(-1)})'(x)L_{N+1}^{(-1)}(x)
\right).
}
\tag{6}
\]

For a consecutive order block `n<=k<=N`, its weighted Gram kernel is exactly

\[
\boxed{
K_{[n,N]}(x,y)=K_N(x,y)-K_{n-1}(x,y).
}
\tag{7}
\]

So the entire active-prime row Gram matrix is determined by endpoint Laguerre values at only the four degrees

\[
n-1,\ n,\ N,\ N+1.
\]

No sum over the `N-n+1` order coordinates remains.

## 3. Prime-power node separation

In the adaptive Euler trace the nodes are

\[
\boxed{x_m=2c\log m.}
\tag{8}
\]

For distinct positive integers `m,m'<=X`,

\[
|\log m-\log m'|
\ge
\log\left(1+\frac1X\right).
\]

Therefore

\[
\boxed{
|x_m-x_{m'}|
\ge
2c\log\left(1+\frac1X\right)
\asymp \frac{2c}{X}.
}
\tag{9}
\]

For every polylogarithmic active range

\[
X(c)=(\log c)^B,
\]

we have

\[
\boxed{
\min_{m\ne m'}|x_m-x_{m'}|\to\infty.
}
\tag{10}
\]

This is the key feature hidden by the raw matrix formulation: although the number of active prime powers grows, their Laguerre nodes separate more and more strongly on the natural `x=2c log m` scale.

## 4. Exact coherence-to-angle lemma

Let `v_1,...,v_M` be unit row vectors in a Hilbert space, let

\[
\mu=\max_{r\ne s}|\langle v_r,v_s\rangle|,
\]

and let `p` be a unit signal vector satisfying

\[
\eta=\max_r|\langle v_r,p\rangle|.
\]

If

\[
(M-1)\mu<1,
\]
then the row Gram matrix `G` obeys, by Gershgorin,

\[
\lambda_{\min}(G)\ge1-(M-1)\mu.
\]

Writing `b_r=<v_r,p>`, the orthogonal projection onto the row span satisfies

\[
\|P_Vp\|^2=b^*G^{-1}b.
\]

Hence

\[
\boxed{
\|P_Vp\|^2
\le
\frac{M\eta^2}{1-(M-1)\mu}.
}
\tag{11}
\]

Consequently, if along a growing family

\[
\boxed{M\eta^2\to0,
\qquad M\mu\to0,}
\tag{12}
\]
then

\[
\boxed{
\operatorname{dist}(p,\operatorname{rowspan}V)\to1.
}
\tag{13}
\]

This is an exact finite-dimensional theorem. It converts the full growing-sector angle problem into two scalar estimates: one pole/row correlation bound and one prime/prime coherence bound.

## 5. Why the polylogarithmic sector is the natural next target

`SEMICLASSICAL-PRIME-POLE-ANGLE.md` gives, for each fixed prime node, stationary-phase decay

\[
\eta=O(c^{-1/2})
\]
away from a turning degeneracy, with `O(c^-1/3)` as a uniform Airy-safe scale.

The exact Christoffel--Darboux denominator (9) shows that the row/row coherence problem gains a factor on the order of

\[
X/c
\]
from node separation before the standard endpoint Plancherel--Rotach amplitudes are inserted.

The arithmetic cardinality in a polylog range is

\[
M(c)\ll X(c).
\]

Thus every fixed algebraic loss in `log c` is dominated by the powers of `c` available in (9), stationary phase, and Airy scaling. In particular the estate's efficient range

\[
\boxed{X(c)=(\log c)^{1/a+o(1)}}
\]
is qualitatively far below the geometric breakdown scale `X~c`.

A complete growing-sector theorem now requires only explicit **uniform** versions of the classical Laguerre endpoint and stationary-phase estimates sufficient to verify (12). The huge nullspace matrix itself is no longer the object to analyze.

## 6. Numerical growing-sector receipt

A second deterministic experiment lets the scaled order and the exact-active cutoff grow slowly with `c`. One representative schedule uses

\[
\tau(c)=0.8\log\log c,
\qquad
Q(c)=2(\tau(c)+0.25)+0.2,
\qquad
X(c)=e^{Q(c)}.
\]

The active prime-power count increases from 18 to 24 while the normalized pole projection falls:

```text
c      active M     projection      distance
400       18         0.428552       0.903517
800       20         0.347104       0.937826
1200      21         0.273653       0.961828
1600      23         0.159784       0.987152
2400      24         0.079881       0.996804
```

This is evidence, not the uniform proof. It is consistent with the exact reduction (11)--(12): the growing arithmetic span is not catching the forbidden pole mode.

## 7. Research meaning

The prime-nullspace/pole-survival question has now been compressed twice:

1. classical Laguerre semiclassics reduce each signal correlation to stationary phase;
2. Christoffel--Darboux reduces the entire growing prime Gram matrix to endpoint data and node separation.

The remaining proof obligation is therefore a controlled asymptotic estimate, not an unstructured high-dimensional search.

References:

- NIST DLMF §18.2(v), Christoffel--Darboux formula: https://dlmf.nist.gov/18.2
- NIST DLMF §18.15(iv), uniform Laguerre asymptotics: https://dlmf.nist.gov/18.15
