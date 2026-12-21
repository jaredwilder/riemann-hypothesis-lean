# Epoch 41 — Blaschke separation of off-line zeta evaluations

**Author:** Jared Wilder  
**Date:** 2026-09-14  
**Status:** exact Hardy/model-space compression of the off-line evaluation-angle problem. **RH remains open.**

## Executive result

Epoch 40 reduces the remaining zero-side obstruction to the actual near-dominant off-line zeta shell and proves that generic positive packet geometry alone cannot exclude masking. The next quantitative issue is conditioning: if one annihilates competing off-line evaluations, how much of a target evaluation survives?

For the **interior Cayley evaluation problem**, the answer is exact.

Fix `c>1/2`. For every right-half off-line zero

\[
u_\rho=\rho-\frac12=a_\rho+i\gamma_\rho,
\qquad a_\rho>0,
\]

put

\[
\boxed{
r_c(u)=\frac{c-u}{c+u}\in\mathbb D.}
\tag{1}
\]

The complete right-half off-line zero set satisfies the disk Blaschke condition. Hence, after deleting one target zero `u_0`, the competitors define a convergent Blaschke product `B_comp,c`.

For the normalized Hardy reproducing kernel `khat_(r_c(u_0))`, one has exactly

\[
\boxed{
\operatorname{dist}_{H^2}
\left(
\widehat k_{r_c(u_0)},
\overline{\operatorname{span}}
\{\widehat k_{r_c(v)}:v\ne u_0\}
\right)
=
|B_{\rm comp,c}(r_c(u_0))|.
}
\tag{2}
\]

Even better, the Cayley center cancels from every pseudohyperbolic factor:

\[
\boxed{
\left|
\frac{r_c(u)-r_c(v)}
{1-\overline{r_c(v)}r_c(u)}
\right|
=
\left|
\frac{u-v}{u+\bar v}
\right|.
}
\tag{3}
\]

Therefore the target separation constant

\[
\boxed{
\Delta(u_0)
:=
\prod_{v\ne u_0}
\left|
\frac{u_0-v}{u_0+\bar v}
\right|
}
\tag{4}
\]

is **independent of the Euler center `c`**.

For a fixed distinct target zero, the product converges and is strictly positive. Thus a fixed off-line target cannot be swallowed by the closed span of all other interior off-line evaluation kernels merely because the adaptive center tends to infinity.

This sharply separates two cases in the Epoch-40 program:

- if the supremal horizontal displacement `A` is attained and the adaptive target eventually freezes to a fixed zero, the interior-evaluation separation is a fixed positive constant;
- if `A` is not attained, the target moves through a sequence of zeros with displacement tending to `A`, and the corresponding separation product may collapse. That moving-target regime remains open.

**Claim ceiling.** Equation (2) is an exact statement about the interior Hardy evaluation mode. A full PSD Toeplitz quartet certificate also couples the reflected/outside Cayley mode. Epoch 41 does **not** prove that the complete rank-four quartet negative direction survives after competitor annihilation, and does not prove RH.

---

## 1. Blaschke condition for off-line zeta zeros

For `u=a+i gamma` with `a>0`,

\[
1-|r_c(u)|^2
=
\frac{4ac}{(c+a)^2+\gamma^2}.
\tag{5}
\]

For large `|gamma|`,

\[
1-|r_c(u)|
\asymp_c \frac{a}{\gamma^2}.
\]

Because `0<a<1/2` and the Riemann--von Mangoldt count is `O(T log T)`, partial summation gives

\[
\boxed{
\sum_{\Re\rho>1/2}
(1-|r_c(u_\rho)|)<\infty.
}
\tag{6}
\]

Equivalently, in the right-half-plane coordinate,

\[
\boxed{
\sum_{\Re u_\rho>0}
\frac{\Re u_\rho}{1+|u_\rho|^2}<\infty.
}
\tag{7}
\]

Thus the off-line right-half zero sequence is a Blaschke sequence at every fixed Euler center.

Multiplicity at the target point is treated as target multiplicity rather than as a distinct competing node. Distinct competitor zeros are used in the product below.

---

## 2. Exact center-free pseudohyperbolic distance

Let

\[
r_u=\frac{c-u}{c+u},
\qquad
r_v=\frac{c-v}{c+v}.
\]

Direct algebra gives

\[
r_u-r_v
=\frac{2c(v-u)}{(c+u)(c+v)},
\]

and

\[
1-\bar r_v r_u
=\frac{2c(u+\bar v)}{(c+u)(c+\bar v)}.
\]

Taking absolute values yields (3):

\[
\boxed{
\rho_{\mathbb D}(r_u,r_v)
=\left|\frac{u-v}{u+\bar v}\right|.
}
\tag{8}
\]

This is the half-plane pseudohyperbolic metric written in the centered-zero coordinate. Its independence of `c` is exact, not asymptotic.

---

## 3. Model-space distance theorem

For a finite competitor set `v_1,...,v_m`, let

\[
B_m(z)
=\prod_{j=1}^m
b_{r_c(v_j)}(z)
\]

be the finite Blaschke product, with arbitrary unimodular normalizations of the elementary factors.

The model space

\[
K_{B_m}:=H^2\ominus B_mH^2
\]

is exactly the span of the reproducing kernels at the simple zeros of `B_m` (with derivative kernels added in the repeated-node formulation).

For any `r in D`, the orthogonal projection of `k_r` onto `B_mH^2` is

\[
\overline{B_m(r)}\,B_m k_r.
\]

Therefore, after normalizing `k_r`,

\[
\boxed{
\operatorname{dist}
\left(
\widehat k_r,
K_{B_m}
\right)
=|B_m(r)|.
}
\tag{9}
\]

Taking `r=r_c(u_0)` and using (8),

\[
\boxed{
|B_m(r_c(u_0))|
=
\prod_{j=1}^m
\left|
\frac{u_0-v_j}{u_0+\bar v_j}
\right|.
}
\tag{10}
\]

---

## 4. Infinite competitor set

By the Blaschke condition, the competitor products converge locally uniformly to an inner function `B_comp,c`. Since `u_0` is not a distinct competitor node,

\[
B_{\rm comp,c}(r_c(u_0))\ne0.
\]

The increasing finite model spaces converge to the closed span of the competitor kernels. Passing to the limit in (9) gives

\[
\boxed{
\operatorname{dist}
\left(
\widehat k_{r_c(u_0)},
\overline{\operatorname{span}}
\{\widehat k_{r_c(v)}:v\ne u_0\}
\right)
=
\Delta(u_0)>0,
}
\tag{11}
\]

where `Delta` is the center-independent product (4).

Equivalently, if the full off-line Blaschke product is written

\[
B_c(z)=b_{r_c(u_0)}(z)B_{\rm comp,c}(z),
\]

then

\[
\boxed{
\Delta(u_0)
=(1-|r_c(u_0)|^2)|B_c'(r_c(u_0))|.
}
\tag{12}
\]

The right side looks center-dependent termwise, but the product identity proves the combination is not.

---

## 5. Supremal-displacement dichotomy

Let

\[
A=\sup_{\Re\rho>1/2}(\Re\rho-1/2).
\]

### Case I — `A` is attained

Suppose `u_0` has horizontal displacement `A` and minimal modulus among the `A`-zeros. If a lower-displacement zero `v=b+i eta` beats `u_0` in the exact Cayley score, then

\[
\frac{b}{c^2+|v|^2}
\ge
\frac{A}{c^2+|u_0|^2},
\]

so

\[
(A-b)c^2
\le
b|u_0|^2-A|v|^2.
\tag{13}
\]

In particular the right side must be positive, forcing

\[
|v|<|u_0|.
\]

There are only finitely many zeta zeros in that bounded region. Hence for all sufficiently large `c` no lower-displacement zero can beat `u_0`; among the `A`-zeros, minimal modulus wins exactly. Thus the adaptive target eventually freezes to a fixed supremal quartet (up to multiplicity/symmetry).

For that fixed target, (11) supplies a center-independent positive interior-evaluation separation `Delta(u_0)` from the complete distinct off-line competitor set.

### Case II — `A` is not attained

Then every adaptive maximizer must move through zeros whose displacements approach `A`. Epoch 40 proves `a_c->A` and `|u_c|/c->0`, but the target separation product

\[
\Delta(u_c)
=
\prod_{v\ne u_c}
\left|\frac{u_c-v}{u_c+\bar v}\right|
\]

may tend to zero. Controlling that moving-target product is a genuine zeta-specific problem involving local zero separation/clustering.

---

## 6. Relation to zero density

Classical zero-density results imply that for every fixed `sigma>1/2`, the number of zeros with real part at least `sigma` up to height `T` is sublinear in the full `T log T` zero count; modern results strengthen this in substantial regions. This makes exact finite-dimensional annihilation of a large off-line sector dimensionally plausible at the Epoch-40 degree `N asymp c log log c`.

But zero density alone does **not** lower-bound `Delta(u_c)`: a sparse set may still contain extremely close pairs or high multiplicities. Epoch 41 isolates this distinction explicitly.

---

## 7. What remains

Epoch 41 closes one conditioning question exactly:

\[
\boxed{
\text{interior target-evaluation angle to all off-line competitors}
=\text{one Blaschke separation product}.
}
\]

It does **not** close:

1. finite-degree transfer at `N asymp c log log c` uniformly for a moving target;
2. the reflected/outside Cayley evaluation required by a full rank-four PSD quartet-negative certificate;
3. an arithmetic lower bound on `Delta(u_c)` in the nonattained-supremum case;
4. active Euler/archimedean PSD retention;
5. RH.

The sharp next targets are therefore:

\[
\boxed{
\text{two-sided finite-degree interpolation}
\quad\text{or}\quad
\text{zeta-specific lower control of }\Delta(u_c).
}
\]

---

## 8. Prior-art boundary

Blaschke products, model spaces, reproducing-kernel geometry, inner/outer factorization, and pseudohyperbolic invariance are classical Hardy-space theory. Recent and classical work also studies zeta zero-free half-planes through Hardy and related analytic-function spaces. No novelty claim is made for those parent tools.

The estate-specific contribution recorded here is the exact application to the adaptive centered-zeta Cayley nodes, the center-free separation product (4), and its integration with the Epoch-40 attained/nonattained supremal-displacement split. Historical priority for this narrower packaging is unverified.

\[
\boxed{\textbf{RH remains open.}}
\]
