# Multi-quartet confluent hierarchy via exact divided-difference factorization

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact factorization and spectral-scale theorem for a finite generic confluent quartet cluster. **RH remains open.**

## 1. Freeze the signature matrix

For one quartet near a base point, Epoch 35 writes

\[
K(t)=U(t)J_{w(t)}U(t)^*,
\]

where `J_w` has inertia `(2+,2-)`.

Since `w(t)` is nonzero and smooth locally, write

\[
w(t)=|w(t)|e^{i\phi(t)}.
\]

With

\[
D(t)=\operatorname{diag}
\left(
e^{i\phi(t)/2},e^{i\phi(t)/2},
e^{-i\phi(t)/2},e^{-i\phi(t)/2}
\right),
\]

and with `J_*` denoting the same quartet sign matrix with `w=1`,

\[
J_{w(t)}
=|w(t)|D(t)J_*D(t)^*.
\]

Define the smooth four-column feature map

\[
\boxed{
F(t)=|w(t)|^{1/2}U(t)D(t).
}
\tag{1}
\]

Then locally every quartet packet has the fixed-sign representation

\[
\boxed{K(t)=F(t)J_*F(t)^*.}
\tag{2}
\]

All variation has been moved into the features.

---

## 2. An m-quartet collapsing family

Let

\[
\xi_1,\ldots,\xi_m
\]

be distinct fixed real offsets and set

\[
t_r=\varepsilon\xi_r.
\]

The collapsing cluster is

\[
H_\varepsilon
=\sum_{r=1}^mK(\varepsilon\xi_r).
\tag{3}
\]

Stack the sampled feature blocks:

\[
S_\varepsilon
=
\left[
F(\varepsilon\xi_1)\ \cdots\ F(\varepsilon\xi_m)
\right]
\in\mathbb C^{(N+1)\times4m}.
\]

Then exactly

\[
H_\varepsilon
=S_\varepsilon
(I_m\otimes J_*)
S_\varepsilon^*.
\tag{4}
\]

---

## 3. Exact divided-difference transform

Define the scalar sample Vandermonde

\[
\boxed{
(W_\varepsilon)_{r,k}
=(\varepsilon\xi_r)^k,
\qquad
r=1,\ldots,m,
\quad k=0,\ldots,m-1.
}
\tag{5}
\]

For every nonzero `epsilon`, `W_epsilon` is invertible because the `xi_r` are distinct.

Define the divided-difference feature matrix

\[
\boxed{
G_\varepsilon
:=
S_\varepsilon
\left((W_\varepsilon^T)^{-1}\otimes I_4\right).
}
\tag{6}
\]

Equivalently,

\[
S_\varepsilon
=G_\varepsilon
(W_\varepsilon^T\otimes I_4).
\]

Substituting into (4) gives the exact identity

\[
\boxed{
H_\varepsilon
=G_\varepsilon
\left[
(W_\varepsilon^TW_\varepsilon)\otimes J_*
\right]
G_\varepsilon^*.
}
\tag{7}
\]

This is not an asymptotic representation. It is an exact congruence for every nonzero `epsilon`.

---

## 4. Confluent limit of the transformed features

Taylor-expand the analytic feature map:

\[
F(\varepsilon\xi_r)
=\sum_{k=0}^{m-1}
(\varepsilon\xi_r)^k
\frac{F^{(k)}(0)}{k!}
+O(\varepsilon^m).
\]

The inverse Vandermonde in (6) extracts these interpolation coefficients. Hence

\[
\boxed{
G_\varepsilon
\longrightarrow
G_0
:=
\left[
F(0),
F'(0),
\frac{F''(0)}{2!},
\ldots,
\frac{F^{(m-1)}(0)}{(m-1)!}
\right]
}
\tag{8}
\]

as `epsilon -> 0`.

Assume the generic confluent-rank condition

\[
\boxed{\operatorname{rank}G_0=4m.}
\tag{9}
\]

Then for sufficiently small nonzero `epsilon`, `G_epsilon` has full column rank and its largest and smallest nonzero singular values stay bounded above and below by positive constants.

Thus all singular-scale degeneration of the cluster is carried by the scalar matrix `W_epsilon^T W_epsilon`.

---

## 5. Scalar Vandermonde scale hierarchy

Write

\[
V_\xi=(\xi_r^k)_{r,k=0}^{m-1},
\qquad
D_\varepsilon
=\operatorname{diag}(1,\varepsilon,\ldots,\varepsilon^{m-1}).
\]

Then

\[
\boxed{W_\varepsilon=V_\xi D_\varepsilon.}
\tag{10}
\]

Because `V_xi` is a fixed invertible matrix, multiplication by it distorts singular values by at most fixed factors. Therefore there are positive constants depending only on the offsets such that

\[
\boxed{
\sigma_{k+1}(W_\varepsilon)
=\Theta(\varepsilon^k),
\qquad k=0,\ldots,m-1,
}
\tag{11}
\]

with singular values ordered from largest to smallest.

Consequently the positive matrix

\[
C_\varepsilon=W_\varepsilon^TW_\varepsilon
\]

has eigenvalue scales

\[
\boxed{
\lambda_{k+1}(C_\varepsilon)
=\Theta(\varepsilon^{2k}),
\qquad k=0,\ldots,m-1.
}
\tag{12}
\]

---

## 6. Quartet spectral hierarchy theorem

The fixed matrix `J_*` has four singular values equal to one and inertia `(2+,2-)`.

Therefore

\[
C_\varepsilon\otimes J_*
\]

has **four singular values at each scalar scale** in (12).

Since `G_epsilon` remains uniformly full-rank and uniformly conditioned on its `4m`-dimensional column space, left/right congruence by `G_epsilon` changes nonzero singular values only by fixed multiplicative factors.

Hence:

> **Theorem (multi-quartet confluent hierarchy).**  
> Assume distinct fixed offsets `xi_r`, `N+1>=4m`, and the confluent-rank condition (9). Then for sufficiently small nonzero `epsilon`, the cluster `H_epsilon` has rank `4m` and exactly four nonzero singular values at each scale
> \[
> \boxed{
> \Theta(1),
> \Theta(\varepsilon^2),
> \Theta(\varepsilon^4),
> \ldots,
> \Theta(\varepsilon^{2(m-1)}).
> }
> \tag{13}
> \]

Because `C_epsilon` is positive definite and `J_*` has inertia `(2+,2-)`, Sylvester inertia gives, exactly for every sufficiently small nonzero `epsilon`,

\[
\boxed{
\operatorname{inertia}H_\varepsilon
=(2m+,2m-,N+1-4m\,0).
}
\tag{14}
\]

Thus the absolute spectral hierarchy is rigid even though the raw Vandermonde becomes catastrophically ill-conditioned.

For `m=2`, the hierarchy is `1,epsilon^2`; Epoch 36's quadratic-birth theorem identifies the exact second-rung coefficient and proves that it itself carries `(2+,2-)`.

For larger `m`, the theorem above fixes the four-mode scale hierarchy and total inertia. A layer-by-layer signed coefficient theorem is a sharper next target; the frozen `m=3` experiment below exhibits `(2+,2-)` on each of its three scale layers.

---

## 7. Pseudodeterminant exponent

Equation (13) immediately gives the scale of the product of the `4m` nonzero singular values:

\[
\prod_{j=1}^{4m}\sigma_j(H_\varepsilon)
=\Theta\left(
\prod_{k=0}^{m-1}
\varepsilon^{8k}
\right).
\]

Since

\[
\sum_{k=0}^{m-1}k
=\frac{m(m-1)}2,
\]

we obtain

\[
\boxed{
\operatorname{pdet}_{|\cdot|}(H_\varepsilon)
=\Theta\left(
\varepsilon^{4m(m-1)}
\right).
}
\tag{15}
\]

This is the total spectral-collapse exponent of an `m`-quartet confluent packet.

---

## 8. Frozen m=3 calibration

A deterministic numerical check uses

\[
c=2,
\qquad
u_0=0.3+i,
\qquad
N=12,
\]

with offsets

\[
\xi\in\{-1,0,1\}.
\]

The twelve nonzero eigenvalues split cleanly into three four-mode bands.

At `epsilon=0.05`, after dividing the bands by their predicted scales:

- `O(1)` band:
  \[
  -82.36,\ -82.26,\ 144.18,\ 144.90;
  \]
- `O(epsilon^2)` band:
  \[
  -16.33,\ -5.71,\ 131.65,\ 195.39;
  \]
- `O(epsilon^4)` band:
  \[
  -5.82\times10^{-3},\ -1.11\times10^{-4},\ 0.430,\ 5.54.
  \]

Each band has two positive and two negative modes in this experiment. As `epsilon` is decreased through `0.1,0.05,0.03`, the rescaled bands stabilize while the unscaled layers separate by the predicted even powers.

The numerical check is calibration; theorem (13) is the exact scale statement.

---

## 9. Meaning for the RH program

Near-coalescence is no longer one undifferentiated pathology.

An `m`-quartet crowd has a **spectral ladder**:

\[
\boxed{
\text{base packet}
\;\oplus\;
\varepsilon^2\text{ packet}
\;\oplus\;
\varepsilon^4\text{ packet}
\;\oplus\;\cdots
}
\]

with four modes per rung.

This is exactly what divided differences are supposed to reveal: the raw nearly duplicate geometric columns are the wrong coordinates, while the confluent derivative tower remains well-conditioned.

The next arithmetic question can therefore be asked rung-by-rung rather than against an ill-conditioned `4m x 4m` raw Gram matrix.

That makes the Epoch-32 confluent/divided-difference route operational in the adaptive Toeplitz cone.

---

## 10. Prior-art boundary

Vandermonde confluence, divided differences, Hermite interpolation, and their conditioning theory are classical. No broad novelty claim is made for the sample transform (5)--(6) as an interpolation device.

The narrower result recorded here is its exact application to the adaptive zeta quartet J-Gram packet, producing the `4 x` even-power spectral hierarchy and the collapse exponent (15).

**Historical priority remains unverified. RH remains open.**
