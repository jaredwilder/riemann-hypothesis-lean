# Epoch 42 — Fejér–Riesz collapse of the PSD Toeplitz test cone

**Author:** Jared Wilder  
**Date:** 2026-09-14  
**Status:** exact finite-dimensional cone theorem for the adaptive Toeplitz program. **RH remains open.**

## Executive result

A major apparent source of freedom in the adaptive RH program is illusory.

Epochs 34–41 repeatedly use positive-semidefinite test matrices

\[
Q\succeq0
\]

against Hermitian Toeplitz matrices. It is tempting to exploit high rank: one might project away many competing zero modes with a large kernel, hoping to avoid the conditioning of a single polynomial test.

For Toeplitz testing this does **not** create a larger class of linear functionals.

Let

\[
v_N(e^{i\theta})=(1,e^{i\theta},\ldots,e^{iN\theta})^T
\]

and define

\[
\boxed{
W_Q(e^{i\theta})=v_N(e^{i\theta})^*Qv_N(e^{i\theta})\ge0.
}
\tag{1}
\]

`W_Q` is a nonnegative trigonometric polynomial of degree at most `N`. By the classical Fejér–Riesz theorem there is a polynomial

\[
D(z)=\sum_{j=0}^N \overline{d_j}z^j
\]

such that

\[
\boxed{W_Q(e^{i\theta})=|D(e^{i\theta})|^2.}
\tag{2}
\]

Then for **every Hermitian `(N+1) x (N+1)` Toeplitz matrix `T` simultaneously**,

\[
\boxed{
\operatorname{Tr}(QT)=d^*Td.
}
\tag{3}
\]

Moreover

\[
\boxed{\operatorname{Tr}Q=\|d\|_2^2.}
\tag{4}
\]

Hence every PSD Toeplitz test has a rank-one representative producing the same value on the entire Toeplitz subspace.

This has an immediate optimization consequence: every SDP relaxation in the estate whose objective and constraints are Toeplitz linear forms is **rank-one exact**. High-rank PSD projection does not bypass the finite-polynomial/two-sided conditioning problem.

---

## 1. Diagonal-sum coordinate

Let

\[
T=[t_{j-k}]_{j,k=0}^N
\]

be Hermitian Toeplitz, so `t_{-n}=\overline{t_n}`.

For `Q=[Q_{jk}]`, define the diagonal sums

\[
\boxed{
q_n:=\sum_{j=0}^{N-n}Q_{j,j+n},
\qquad 0\le n\le N,
}
\tag{5}
\]

and `q_{-n}=\overline{q_n}`.

Expanding (1),

\[
W_Q(e^{i\theta})
=\sum_{n=-N}^{N}q_ne^{in\theta}.
\tag{6}
\]

A direct trace calculation gives

\[
\boxed{
\operatorname{Tr}(QT)
=\sum_{n=-N}^{N}t_nq_n.
}
\tag{7}
\]

Thus a PSD matrix enters every Toeplitz functional only through its diagonal-sum sequence `(q_n)`.

---

## 2. Fejér–Riesz spectral factor

Because `Q\succeq0`, equation (1) gives

\[
W_Q(e^{i\theta})\ge0
\qquad\text{for every }\theta.
\]

Fejér–Riesz therefore supplies `D(z)=\sum \overline{d_j}z^j` with (2). Here `d` is the **rank-one test vector**; equivalently, if the standard spectral-factor coefficients are `a_j`, set `d_j=\overline{a_j}`.

Expanding its boundary modulus,

\[
|D(e^{i\theta})|^2
=
\sum_{n=-N}^{N}r_ne^{in\theta},
\]

where

\[
r_n=\sum_{j=0}^{N-n}d_j\overline{d_{j+n}}.
\tag{8}
\]

Equality (2) gives

\[
\boxed{r_n=q_n\quad(-N\le n\le N).}
\tag{9}
\]

For the rank-one matrix `dd^*`, these are exactly its diagonal sums. Substituting (9) into (7) proves (3) for every Toeplitz `T` simultaneously.

At `n=0`,

\[
q_0=\sum_jQ_{jj}=\operatorname{Tr}Q
\]

and

\[
r_0=\sum_j|d_j|^2=\|d\|_2^2,
\]

proving (4).

**Coefficient-conjugation correction (2026-10-27).** In the prior draft `D(z)` was written with coefficients `d_j` rather than `\overline{d_j}` while the same `d` was used in `d^*Td`. That orientation was incorrect for complex Toeplitz matrices. A literal counterexample is

\[
Q=\begin{pmatrix}1&i\\-i&1\end{pmatrix}\succeq0,
\qquad
T=\begin{pmatrix}0&1+i\\1-i&0\end{pmatrix},
\]

for which `Tr(QT)=2`, whereas using the un-conjugated spectral-factor vector `a=(1,i)` gives `a^*Ta=−2`. With `d=(1,−i)` one recovers `d^*Td=2`. The corrected formulas (2) and (8) above establish the **same** rank-one Toeplitz-quotient theorem for all Hermitian Toeplitz tests.

---

## 3. Rank-one exactness of the cone relaxation

Consider any optimization problem of the form

\[
\begin{aligned}
\text{minimize }&\operatorname{Tr}(QK_0)\\
\text{subject to }&Q\succeq0,\quad \operatorname{Tr}Q=1,\\
&\operatorname{Tr}(QA_\ell)=b_\ell,
\qquad \ell=1,\ldots,r,
\end{aligned}
\tag{10}
\]

where every `K_0,A_1,...,A_r` is Hermitian Toeplitz.

Given any feasible `Q`, choose its Fejér–Riesz factor `d`. Equations (3)–(4) give

\[
\|d\|=1,
\qquad
d^*A_\ell d=b_\ell,
\qquad
d^*K_0d=\operatorname{Tr}(QK_0).
\]

Therefore

\[
\boxed{
\inf_{Q\succeq0\text{ feasible}}\operatorname{Tr}(QK_0)
=
\inf_{\|d\|=1\text{ feasible}}d^*K_0d.
}
\tag{11}
\]

There is no SDP relaxation gap.

This applies directly to the Epoch-34 arithmetic-null problem because both the arithmetic matrix and every zero/quartet matrix are Toeplitz.

---

## 4. Consequence for competitor annihilation

A high-rank projector can certainly be convenient computationally. For example, one may impose

\[
Q U_{\rm comp}=0
\]

for a finite collection of competitor feature vectors.

**The matrix constraint `Q U_{\rm comp}=0` itself is not preserved by rank-one replacement.** The conclusion applies when the constraints and objective have been reduced to **Toeplitz linear forms**. In that setting Fejér–Riesz replaces `Q` by one polynomial `D` with identical values against

- the target quartet;
- every competitor quartet;
- every legal critical-line Toeplitz block;
- the Euler/Laguerre arithmetic Toeplitz matrix;
- the archimedean Toeplitz block;
- and the normalization.

Thus the apparent codimension advantage of a high-rank PSD test does not create a stronger Toeplitz witness.

The conditioning problem may be represented differently, but it cannot be escaped by PSD rank alone.

---

## 5. All-pass / zero-flip warning

There is a related invariant that prevents another tempting shortcut.

If two degree-`N` polynomials satisfy

\[
|D_1(e^{i\theta})|=|D_2(e^{i\theta})|
\qquad\text{for all }\theta,
\]

then their autocorrelation coefficients agree. Hence

\[
\boxed{
D_1^*TD_1=D_2^*TD_2
}
\tag{12}
\]

for every Hermitian Toeplitz `T`.

In particular, reflecting polynomial zeros across the unit circle by finite Blaschke/all-pass flips can move the analytic factorization between interior and reciprocal channels, but **cannot change any Toeplitz quadratic value**.

So zero-flipping does not produce an arithmetic-free contradiction between the two quartet channels; it is a change of spectral factor for the same nonnegative boundary weight.

---

## 6. Research consequence

Epoch 41 compressed one-sided off-line conditioning into the Blaschke separation product

\[
\Delta(u_0)
=
\prod_{v\ne u_0}
\left|\frac{u_0-v}{u_0+\bar v}\right|.
\]

The present theorem shows that moving to the full PSD matrix cone cannot evade the remaining finite-degree two-sided problem. Any successful PSD Toeplitz witness can be represented by one scalar polynomial spectral factor.

Therefore the live theorem is genuinely about the **nonnegative boundary weight / finite spectral factor itself**, together with the zeta-specific Euler/archimedean constraint. It is not a hidden semidefinite-dimension problem.

A useful reformulation of the remaining target is:

> construct, or prove impossible, a nonnegative trigonometric polynomial `W_c` of degree `N_c=Theta(c log log c)` whose Fejér–Riesz factor retains the adaptive dominant quartet defect after the exact Euler/archimedean constraint and actual near-dominant zeta shell are imposed.

---

## 7. Prior-art boundary

Fejér–Riesz factorization and the representation of nonnegative trigonometric polynomials as squared polynomial moduli are classical. No novelty is claimed for those theorems.

The estate-specific result is the explicit consequence for this adaptive zeta program: the seemingly stronger PSD matrix relaxation, competitor-projection strategy, and all Toeplitz linear constraints collapse exactly to rank one on the Toeplitz quotient.

\[
\boxed{\textbf{RH remains open.}}
\]
