# Augmented arithmetic null channel: exact active-prime plus archimedean annihilation

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact finite-dimensional arithmetic cancellation theorem plus asymptotic signal-separation consequence. **RH remains open.**

## 1. Noise matrix

Fix a center `c>1/2` and an order block

\[
n,n+1,\ldots,n+J.
\]

Let

\[
\mathcal S_X=\{m\le X:\Lambda(m)>0\}
\]
contain the active prime powers, with cardinality `M`.

For each `m in S_X`, define the Laguerre prime row

\[
V_{m,j}=(-1)^{n+j}L_{n+j}^{(-1)}(2c\log m),
\qquad 0\le j\le J.
\]

Let the exact archimedean row be

\[
A_j=C_{n+j}^{\rm arch}(c),
\]
with `C_k^arch(c)` given explicitly by `ARCHIMEDEAN-GEOMETRIC-MODES.md`.

Form the augmented noise matrix

\[
\boxed{
W=
\begin{pmatrix}
V\\
A
\end{pmatrix}
\in\mathbb C^{(M+1)\times(J+1)}.
}
\tag{1}
\]

## 2. Exact null channel

If

\[
\boxed{J\ge M+1,}
\tag{2}
\]
then rank-nullity gives

\[
\dim\ker W\ge J-M\ge1.
\]

Choose any nonzero

\[
d=(d_0,\ldots,d_J)\in\ker W.
\]

Then simultaneously

\[
\boxed{
\sum_{j=0}^Jd_j
L_{n+j}^{(-1)}(2c\log m)(-1)^{n+j}=0
\qquad(m\in\mathcal S_X),
}
\tag{3}
\]

and

\[
\boxed{
\sum_{j=0}^Jd_jC_{n+j}^{\rm arch}(c)=0.
}
\tag{4}
\]

So every active prime-power contribution and the full deterministic archimedean coefficient vector are killed **exactly**.

## 3. What remains arithmetically

Using the exact adaptive trace decomposition

\[
C_k(c)=C_k^{\rm arch}(c)+C_k^{\rm prime}(c),
\]
we obtain

\[
\sum_{j=0}^Jd_jC_{n+j}(c)
=
-\frac c2
\sum_{m>X}
\frac{\Lambda(m)}{m^{c+1/2}}
\sum_{j=0}^Jd_j(-1)^{n+j}
L_{n+j}^{(-1)}(2c\log m).
\tag{5}
\]

If

\[
Q=\log X>2\frac{n+J}{c},
\]
then `ADAPTIVE-LAGUERRE-PRIME-PHASE-TRANSITION.md` puts the entire remaining prime tail in the exterior Laguerre region.

For `||d||_2=1`, Cauchy--Schwarz gives

\[
\|d\|_1\le\sqrt{J+1}.
\]

Therefore the exact tail theorem yields

\[
\boxed{
\sum_{j=0}^Jd_jC_{n+j}(c)
=O\!\left(
\sqrt{J+1}\,\operatorname{poly}(c)e^{-\kappa c}
\right).
}
\tag{6}
\]

For the semiclassical blocks `J=O(c)` this remains exponentially small.

Thus the augmented null channel strips the **entire known arithmetic side** of the trace down to an exponentially small remainder.

## 4. Forbidden-pole survival in the fixed-sector regime

Let a hypothetical off-line pole be centered optimally, and let

\[
p_c=(1,q_c,\ldots,q_c^J)
\]
be its geometric block mode.

`SEMICLASSICAL-PRIME-POLE-ANGLE.md` proves that for every fixed finite active prime sector,

\[
\operatorname{dist}(\widehat p_c,\operatorname{rowspan}V_c)\to1.
\]

`ARCHIMEDEAN-GEOMETRIC-MODES.md` proves

\[
|\langle\widehat A_c,\widehat p_c\rangle|=O(c^{-1}).
\]

The arch row has phase zero while the pole has exact quarter-turn phase. The prime rows and arch row are likewise asymptotically decoupled except for the classical Laguerre turning cases, where the Airy bounds still give vanishing normalized correlations.

Consequently the fixed-sector augmented noise span also satisfies

\[
\boxed{
\operatorname{dist}
\left(
\widehat p_c,
\operatorname{rowspan}W_c
\right)
\to1.
}
\tag{7}
\]

Equivalently,

\[
\boxed{
\|P_{\ker W_c}\widehat p_c\|_2\to1.
}
\tag{8}
\]

So, in the fixed-sector semiclassical limit, one can choose a unit arithmetic-null vector `d` for which the forbidden pole response retains asymptotically full `l2` strength while the known arithmetic side is exponentially small.

## 5. What this does and does not close

This is materially stronger than the original finite-prime stripper:

- active prime powers: **exactly zero**;
- deterministic archimedean trace: **exactly zero**;
- remaining prime tail: **exponentially small**;
- target off-line pole: **asymptotically full projection into the nullspace** for a fixed active sector.

It is still not an RH proof. Two obligations remain before contradiction:

1. extend the angle theorem uniformly to the self-consistent polylogarithmically growing active sector;
2. control cancellation on the **zero side** among the target pole, legal unit-circle modes, and any competing off-line poles in the chosen arithmetic-null direction.

The second obligation is where Epoch-32 cluster/Turan machinery should now be imported. The arithmetic noise itself is no longer the unresolved object in the fixed-sector model.
