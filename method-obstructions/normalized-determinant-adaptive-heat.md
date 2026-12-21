# Normalized determinant comparison and adaptive heat geometry

**Author:** Jared Wilder  
**Source status:** source-proved finite algebraic package recovered from the 1,476-object final court  
**Novelty status:** unresolved / high prior-art risk  
**RH status:** **not an RH theorem**; the global exhausting-boundary/no-escape step is open.

This note publishes the exact finite-domain mathematics as a coherent method package without claiming historical priority. The source court explicitly flags collision risk with Desnanot–Jacobi, Dodgson condensation, octahedron recurrences, T-systems, Toda/tau-function methods and discrete maximum-principle literature.

## 1. Normalized Desnanot equation

Let `D_(r,k)` and `B_(r,k)` be positive determinant arrays satisfying the same Desnanot identity. Define

\[
U_{r,k}=\log\frac{D_{r,k}}{B_{r,k}}.
\]

Write the background Desnanot weights as `R^B_(r,k)` and `A^B_(r,k)`. The normalized identity is

\[
\boxed{
R^B_{r,k}e^{\Delta_k^2U}
+
A^B_{r,k}e^{\Delta_r^2U}
=1.
}
\]

This equation is exact in the positive regime. The later source adjudication records the finite package as **SOURCE_PROVED under positive finite-domain hypotheses**, with verifier replay `PASS 5/5` for the comparison layer.

Because the left side is strictly increasing in each discrete second difference, the equation supplies a finite-domain comparison principle.

## 2. Boundary-homotopy positivity fill

Suppose:

- a finite determinant lattice domain is fixed;
- the relevant determinant ratios remain positive;
- the finite boundary remains positive throughout a homotopy.

Then the comparison principle fills the finite interior: positivity cannot first fail strictly inside that fixed domain while its boundary stays positive.

So the exact conclusion is

\[
\boxed{
\text{finite-domain homotopy fill is proved;}
\qquad
\text{global exhausting-boundary control is open.}
}
\]

This boundary hypothesis is load-bearing. The statement must **not** be shortened to “the homotopy proves determinant positivity globally.”

## 3. Adaptive harmonic velocity

Along the coefficient heat flow define

\[
V_{r,k}=\partial_tU_{r,k}.
\]

Differentiating the normalized determinant identity yields

\[
\boxed{
R^D_{r,k}\Delta_k^2V_{r,k}
+
A^D_{r,k}\Delta_r^2V_{r,k}
=0.
}
\]

While the neighboring determinant minors remain positive,

\[
R^D>0,
\qquad
A^D>0,
\qquad
R^D+A^D=1.
\]

Thus `V` is discrete harmonic in an **adaptive determinant metric** and obeys the associated finite-domain maximum principle.

The later claim-adjudication ledger records this algebraic layer as **SOURCE_PROVED in the positive region**, with verifier replay `PASS 6/6`.

## 4. Superharmonic acceleration

Differentiate once more and set

\[
W=\partial_t^2U.
\]

Then

\[
\boxed{
R^D\Delta_k^2W
+
A^D\Delta_r^2W
=
-R^D(\Delta_k^2V)^2
-A^D(\Delta_r^2V)^2
\le0.
}
\]

Hence the homotopy acceleration is superharmonic in the same adaptive metric, with an explicit nonpositive quadratic source. The source vanishes only when the homotopy velocity is separately affine in the two lattice directions.

The hierarchy is therefore

\[
\boxed{
\partial_tU:\ \text{adaptive harmonic},
\qquad
\partial_t^2U:\ \text{adaptive superharmonic with quadratic source}.
}
\]

## 5. “No bounded first nucleation” — exact scope

The finite comparison theorem implies:

> A first determinant zero cannot nucleate in the interior of a **fixed finite domain** while that domain's boundary remains positive throughout the homotopy.

This is the exact content behind the historical phrase **no bounded first nucleation**.

It does **not** exclude escape through a sequence with

\[
r,k\to\infty.
\]

The missing global step is an exhausting, homotopy-uniform boundary theorem—described elsewhere in the estate as a fixed-slope discrete Phragmén–Lindelöf / invariant-growth problem. That theorem is not part of the proved estate.

## 6. Authority and publication boundary

The canonical final court grades this package approximately as:

- finite algebraic truth: good / source-proved at the stated hypotheses;
- novelty: `N1–N2`, unresolved;
- magnitude: `M1` individually, potentially `M2` as a coherent method package.

Accordingly this page is a **source theorem extraction**, not a priority claim and not a paper-level novelty assertion. It exists so the exact mathematics and its finite-domain boundary are reader-visible instead of remaining diluted through route prose.

A hostile integrable-systems/discrete-PDE prior-art review remains required before any stronger novelty language.
