# Epoch 38 — Cayley-dominant cluster and collapse of the all-height quantifier

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact fixed-center dominant-cluster theorem for RH failure. **RH remains open.**

## Executive result

The previous release index still listed a separate global obligation: even after a local off-line quartet is exposed, one must somehow force every higher zero window clean.

For the adaptive Cayley/Toeplitz coordinate, that extra global obligation is unnecessary.

Fix any real Euler center

\[
c>\frac12.
\]

For a right-half off-line zero

\[
u=\rho-\frac12=a+i\gamma,
\qquad a>0,
\]

define its Cayley node and escape

\[
q_c(u)=\frac{c+u}{c-u},
\qquad
\boxed{
g_c(u):=\log|q_c(u)|
=\frac12\log
\frac{(c+a)^2+\gamma^2}{(c-a)^2+\gamma^2}.}
\tag{1}
\]

Every off-line right-half zero has `g_c(u)>0`, while every critical-line zero has `g_c=0`.

Moreover

\[
\boxed{g_c(a+i\gamma)=O_c(\gamma^{-2})\to0}
\tag{2}
\]

uniformly for `0<a<1/2` as `|gamma|->infinity`.

Therefore, if RH is false, the positive escape values have an **attained maximum**

\[
\boxed{g_*(c)>0.}
\tag{3}
\]

The set of off-line quartets attaining (3) is finite. Call it the **Cayley-dominant cluster** and put

\[
R_*=e^{g_*}>1.
\]

After all ties are included in that cluster, every other off-line zero satisfies a strict global gap

\[
\boxed{|q_c(u)|\le R_2<R_*.}
\tag{4}
\]

The complete degree-`N` zero-side Toeplitz matrix then decomposes as

\[
T_N^{\rm zero}(c)=K_{*,N}+E_N,
\]

where `K_(star,N)` is the finite dominant J-Gram cluster. If it contains `m` quartets, then for all sufficiently large `N`

\[
\boxed{
\operatorname{inertia}K_{*,N}
=(2m,2m,N+1-4m)
}
\tag{5}
\]

and, quantitatively, its nonzero positive and negative spectral scales are

\[
\boxed{\Theta(R_*^N).}
\tag{6}
\]

The rest of the complete zero spectrum obeys

\[
\boxed{
\|E_N\|_{\rm op}
=O(R_2^N)+O(N).
}
\tag{7}
\]

Hence

\[
\frac{\|E_N\|}{R_*^N}\to0.
\]

By Weyl perturbation, if RH is false then the full adaptive Toeplitz matrix has at least one strictly negative eigenvalue for **every sufficiently large `N`** at this one fixed center.

Thus no independent all-height sweep is needed. RH failure automatically selects a finite Cayley-dominant cluster at one center, and high Toeplitz order exponentially separates it from the entire remaining zero set.

This does **not** prove RH. It closes the separate zero-side global quantifier. The remaining burden is arithmetic: rule out the negative dominant-cluster signature from the Euler/archimedean side.

---

## 1. The maximum escape is attained

For fixed `c`, (1) is positive exactly when `a>0`. Expanding for large ordinate,

\[
\begin{aligned}
g_c(a+i\gamma)
&=\frac12\log\left(
1+\frac{4ac}{(c-a)^2+\gamma^2}
\right)\\
&=\frac{2ac}{\gamma^2}+O_c(\gamma^{-4}).
\end{aligned}
\tag{8}
\]

Because `0<a<1/2`, the estimate is uniform in the critical strip.

Assume at least one off-line zero exists. Pick one with escape `g_0>0`. Equation (8) gives `H<infinity` such that every zero with `|gamma|>H` has escape `<g_0/2`.

There are only finitely many zeta zeros in the bounded rectangle

\[
0\le\Re\rho\le1,
\qquad |\Im\rho|\le H.
\]

Therefore the positive maximum is attained by a finite nonempty set. This proves (3).

The same argument, after removing all maximizers, gives the strict second-radius gap (4): outside another bounded rectangle all escapes are below `g_*/2`, and inside the rectangle only finitely many values occur.

---

## 2. Absolute summability of zero weights

Epoch 35 writes the symmetric quartet moments as

\[
C_n^{(\rho)}
=2\Re\left[w_\rho(q_\rho^n+q_\rho^{-n})\right],
\]

with

\[
\boxed{
w_\rho=\frac{c^2}{c^2-u_\rho^2}.}
\tag{9}
\]

For large ordinate,

\[
|w_\rho|=O_c(\gamma^{-2}).
\]

The Riemann--von Mangoldt zero count is `O(T log T)`, so partial summation gives

\[
\boxed{
\sum_\rho |w_\rho|<\infty.
}
\tag{10}
\]

This absolute summability is what permits the entire non-dominant zero spectrum to be bounded uniformly by its second Cayley radius.

---

## 3. Dominant finite J-Gram packet

Let the dominant cluster contain `m` distinct right-half quartet representatives `u_1,...,u_m`. Every growing Cayley node

\[
q_r,\ \overline q_r
\]

has modulus `R_*`, and these `2m` nodes are distinct.

Reorder the exact Epoch-35 factorization into growing and decaying columns:

\[
K_{*,N}
=G_N W D_N^*+D_NW^*G_N^*,
\tag{11}
\]

where `W` is a fixed invertible `2m x 2m` weight/permutation matrix, the columns of `G_N` are

\[
(q_r^j)_{j=0}^N,
\quad(\overline q_r^j)_{j=0}^N,
\]

and the columns of `D_N` use the reciprocal nodes.

### Growing block

Write `q_r=R_*e^{i theta_r}`. Reverse the index `j=N-k` and divide by `R_*^N`. Up to harmless unitary column phases, the growing Gram matrix converges to

\[
\left[
\sum_{k\ge0}R_*^{-2k}e^{ik(\theta_r-\theta_s)}
\right]_{r,s}.
\tag{12}
\]

This is the Gram matrix of distinct geometric sequences in `ell^2` and is strictly positive definite. Hence

\[
\boxed{
\sigma_{\min}(G_N)=\Theta(R_*^N),
\qquad
\sigma_{\max}(G_N)=\Theta(R_*^N).
}
\tag{13}
\]

### Decaying block

The reciprocal columns converge in `ell^2`, with positive-definite limiting Gram matrix. Thus

\[
\boxed{
\sigma_{\min}(D_N)=\Theta(1),
\qquad
\sigma_{\max}(D_N)=\Theta(1).
}
\tag{14}
\]

The cross Gram `G_N^*D_N` grows at most polynomially in `N`, while `||G_N||=Theta(R_*^N)`. Therefore the growing and decaying feature subspaces become asymptotically orthogonal after the natural scaling.

Equation (11) is consequently an asymptotically off-diagonal Hermitian block with cross singular values `Theta(R_*^N)`. Its positive and negative eigenvalues occur in paired scales

\[
\boxed{
+c_jR_*^N(1+o(1)),
\qquad
-c_jR_*^N(1+o(1)),
\qquad c_j>0,
}
\tag{15}
\]

for `j=1,...,2m` after suitable ordering. In particular (5)--(6) follow.

No uniform cluster theorem over arbitrary moving configurations is being asserted here. The cluster is a **fixed finite set of actual zeros** once `c` is fixed.

---

## 4. The rest of the off-line zero spectrum is exponentially smaller

Every non-dominant off-line quartet satisfies `|q_rho|<=R_2`. The norm of its rank-four packet is bounded by a constant multiple of

\[
|w_\rho|(1+|q_\rho|^N).
\]

Using (10),

\[
\boxed{
\|E_N^{\rm off}\|_{\rm op}
\ll_c R_2^N+1.
}
\tag{16}
\]

---

## 5. Critical-line background is only polynomial

For a critical-line zero, `a=0` and the Cayley node lies on the unit circle. The corresponding evaluation vector has norm `sqrt(N+1)`.

Its zero weight is `O_c(gamma^-2)`, and these weights are absolutely summable by the same zero-count argument. Hence the complete critical-line contribution satisfies

\[
\boxed{
\|E_N^{\rm line}\|_{\rm op}=O_c(N+1).
}
\tag{17}
\]

Combining (16) and (17) gives (7).

---

## 6. Eventual strong indefiniteness under RH failure

Let `lambda_-^(*)` be the most weakly negative nonzero eigenvalue of the dominant cluster. Equation (15) gives a constant `c_*>0` such that

\[
\lambda_-^{(*)}(N)\le-c_*R_*^N
\]

for all sufficiently large `N`.

Weyl's inequality and (7) imply

\[
\lambda_{\min}(T_N^{\rm zero}(c))
\le
-c_*R_*^N+O(R_2^N)+O(N)<0
\]

for all sufficiently large `N`.

Therefore

\[
\boxed{
RH\text{ false}
\Longrightarrow
\forall c>\tfrac12,\ \exists N_0(c)\text{ such that }
T_N(c)\not\succeq0\text{ for all }N\ge N_0(c).
}
\tag{18}

The qualification `for every c>1/2` is legitimate because every off-line right-half zero has positive escape at every such center, and (2) holds for each fixed center.

This strengthens the bare Caratheodory--Toeplitz equivalence: under RH failure, negativity is not an isolated finite-order event. At each fixed center it becomes an **eventual high-order phenomenon controlled by a finite dominant cluster**.

---

## 7. Consequence for the research program

The previous research map separated:

1. a local target/cluster theorem; and
2. an additional all-height/global compression theorem.

Epoch 38 removes item 2 on the **zero side**.

If RH is false, one does not need to scan windows to infinity. Fix a center. The Cayley transform automatically converts the infinite zero set into:

\[
\boxed{
\text{finite exponentially dominant off-line cluster}
+\text{strictly subdominant off-line tail}
+\text{polynomial critical-line background}.
}
\]

The remaining theorem is therefore genuinely local/arithmetic:

> rule out the eventual negative signature forced by the finite dominant cluster using the Euler/Laguerre/archimedean representation of the same Toeplitz forms.

---

## 8. Prior-art boundary

The parent ingredients are classical: meromorphic singularity dominance, finite-rank Vandermonde geometry, Riemann--von Mangoldt zero counting, and Weyl eigenvalue perturbation. No broad priority claim is made for those tools.

The estate-specific statement is their exact synthesis in the adaptive zeta Cayley/Toeplitz coordinate, including the rank-four quartet/J-Gram packet and the conclusion that the previously separate all-height obstruction collapses to a finite fixed-center dominant cluster.

Historical priority for that narrower formulation remains unverified.

---

## 9. Status

\[
\boxed{\textbf{RH remains open.}}
\]

But the frontier is narrower again:

\[
\boxed{
\text{global zero-side quantifier: CLOSED}
}
\]

in the sense of (18).

The live obstruction is now the arithmetic exclusion of the finite Cayley-dominant cluster's eventual negative Toeplitz signature.