# Fixed Hamburger prefixes are blind to sufficiently remote defects

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** generic finite-prefix no-go for the reciprocal-square Hamburger hierarchy. **RH remains open.**

## 1. Setup

Let `(v_j)` be a reciprocal-square zero sequence with

\[
\sum_j |v_j|<\infty,
\]
and define

\[
\tau_r=\sum_j v_j^r,
\qquad r\ge1.
\]

For fixed `N`, form the self-weighted Hamburger block

\[
H_N=[\tau_{i+j+1}]_{i,j=0}^{N}.
\tag{1}
\]

For the Riemann xi function the nodes are

\[
v_\rho=-(\rho-1/2)^{-2}.
\]

Under RH these nodes are positive real. The recent Rouyea--Bourgeois criterion says positivity of every block (1), for every `N`, is RH-equivalent.

The present note asks a different question: can one **fixed** finite block see an arbitrarily remote off-line defect?

## 2. Positive verified core

Suppose a finite set of distinct nodes

\[
v_1,\ldots,v_m>0,
\qquad m\ge N+1,
\]
is known to be positive real. Its contribution is

\[
A_N
=\sum_{j=1}^m
v_j\,u(v_j)u(v_j)^T,
\qquad
u(v)=(1,v,\ldots,v^N)^T.
\tag{2}
\]

For every nonzero real vector `c`,

\[
c^TA_Nc
=\sum_{j=1}^m v_j|P_c(v_j)|^2,
\qquad
P_c(x)=\sum_{k=0}^{N}c_kx^k.
\]

A nonzero polynomial of degree at most `N` cannot vanish at `N+1` distinct points. Hence

\[
\boxed{A_N>0.}
\tag{3}
\]

Let

\[
\lambda_N:=\lambda_{\min}(A_N)>0.
\]

This is a fixed positive number once the verified core has been chosen.

## 3. Norm of a remote tail

A tail node `v` contributes the rank-one matrix

\[
v\,u(v)u(v)^T.
\]

Its operator norm is at most

\[
|v|\sum_{k=0}^{N}|v|^{2k}.
\]

Therefore, if every tail node obeys `|v|<=R<1`, the total tail perturbation `E_N` satisfies

\[
\boxed{
\|E_N\|
\le
\frac{1}{1-R^2}
\sum_{\rm tail}|v_j|.
}
\tag{4}
\]

No sign or RH assumption is used for the tail.

For xi reciprocal-square nodes with ordinates `|gamma|>H`,

\[
|v_\rho|
\ll \gamma^{-2}.
\]

The Riemann--von Mangoldt zero count then gives

\[
\boxed{
\sum_{|\gamma|>H}|v_\rho|
=O\!\left(\frac{\log H}{H}\right).
}
\tag{5}
\]

Thus the tail perturbation of every **fixed** Hamburger block tends to zero as the first possible exceptional height tends to infinity.

## 4. Finite-prefix blindness theorem

Combining (3)--(5), once

\[
\|E_N\|<\lambda_N,
\]
Weyl's eigenvalue inequality gives

\[
H_N=A_N+E_N>0.
\]

Hence:

> **Theorem.** For every fixed Hamburger order `N`, there exists a height `H_N^*` such that any reciprocal-square zero configuration agreeing with a positive real verified core below `H_N^*` and having all remaining nodes above that height still has a positive `N`-th Hamburger block, regardless of whether some remote tail nodes are nonreal.

Equivalently,

\[
\boxed{
\text{a fixed finite Hamburger prefix cannot exclude arbitrarily high off-line defects.}
}
\tag{6}
\]

## 5. Meaning for the Riemann program

This does **not** weaken the full Rouyea--Bourgeois criterion. Their theorem uses every order `N`, and an off-line node must eventually force failure somewhere in the infinite tower.

It does kill a tempting finite-computation shortcut:

> certify the first few theta/Hamburger determinants and hope the rest are automatically safe.

They are not. A genuine RH proof through this hierarchy needs an **order-compression/tail theorem** forcing all remaining blocks from finite information, or an argument making the required order independent of the defect height.

This is exactly the same logical wall found independently in the Li, Stieltjes, and Weil/noise-stripper coordinates.

## 6. Relation to the verified-zero frontier

The theorem is qualitative in `N`. For a concrete verified height such as the published zeta verification frontier, one can combine explicit verified low zeros with an explicit zero-count tail bound to certify particular finite blocks.

Those certificates are useful receipts, but by (6) they are not a route to global closure unless accompanied by a theorem controlling the required order.

## 7. Prior-art boundary

The full self-weighted Hamburger RH criterion is external August-2026 work of Rouyea--Bourgeois. The finite-rank Gram argument and Weyl perturbation estimate used here are elementary. This note is published as a route-selection no-go, not as a broad novelty claim.
