# Epoch 32 — local spectral mechanics and method obstructions

**Author:** Jared Wilder  
**Status:** exact auxiliary mathematics / adjudicated no-go theorems.  
**RH status:** **NO RH CLOSURE. NO NEW ZETA-ZERO INFORMATION.**

This package extracts the mathematics that survived the Epoch-32 adjudication from the much larger RH campaign. The ambient setting is adjacent to the classical Weil quadratic-functional framework; these results do not constitute a new Weil criterion and do not prove anything about the actual location of an unknown zeta zero.

## Package contents

### 1. Single-quartet local spectrum

For

\[
c(u)=\cosh(au),\qquad s(u)=\sinh(au),\qquad e(u)=1
\]

in `L^2([-L,L])`, consider

\[
D_a=2(c\otimes c-s\otimes s-e\otimes e),
\]

whose kernel is

\[
2(\cosh(a(u-v))-1).
\]

The odd vector `s(u)` is an exact eigenvector with

\[
\lambda_{\rm odd}
=-\left(\frac{\sinh(2aL)}a-2L\right).
\]

The full line-relative operator has rank exactly three and inertia

\[
(n_+,n_-,n_0)=(1,2,\infty).
\]

See `FULL-QUARTET-DEFECT-SPECTRUM.md`.

### 2. Repaired finite-analytic-information no-go

The source campaign originally multiplied an xi-like entire function by a rational factor with hidden poles. That proof was invalid.

The adjudication replaces it with the polynomial

\[
q_{a,Y}(w)=
\frac{(w^2-(a+iY)^2)(w^2-(a-iY)^2)}{(a^2+Y^2)^2}.
\]

This factor is entire, even, real on the real axis, normalized by `q(0)=1`, inserts the quartet

\[
\pm(a+iY),\quad\pm(a-iY),
\]

and converges to `1` on every fixed compact set in every fixed finite derivative order as `Y->infinity`.

Therefore a stable certificate depending only continuously on finitely many compact analytic data / finite jets, plus generic evenness, reality and order-one growth, cannot by itself exclude all sufficiently high inserted off-line quartets.

This is an **information-model no-go**, not a theorem saying RH has no finite proof.

See `FINITE-ANALYTIC-NOGO-REPAIR.md`.

### 3. No positive cluster floor uniform in partner count

The terminal Epoch-32 mission sought a positive constant lower bound, uniform in partner count and arrangement, on the relative size of the most negative finite-cluster defect eigenvalue.

That target is false in the unrestricted ambient family.

For fixed `a,L,r>0`, with a target quartet of displacement `a` and arbitrarily many finite partner quartets with displacements in `(0,a]` and vertical offsets in `[-r,r]`, the adjudication proves

\[
\inf_Q
\frac{|\lambda_{\min}(Q)|}{|\lambda_{\rm iso}(a,L)|}=0,
\]

including when `aL>=4`.

The proof combines:

- density of bounded-frequency exponentials on a finite interval;
- near-line partners whose positive features approximate the target negative direction;
- their own negative `sinh` features vanishing as displacement tends to zero;
- finite-dimensional spectral continuity.

Exact multiplicity is not essential: repeated partners may be perturbed into distinct nearby parameter pairs while preserving the strict spectral inequalities.

The correct next object is therefore a **complexity-dependent** floor

\[
\delta_m(aL,Lr,\text{separation},\text{multiplicity},\ldots),
\]

under zeta-compatible restrictions, not a uniform positive constant.

See `UNIFORM-CLUSTER-FLOOR-NOGO.md`.

## Literature / scope boundary

The broad fact that off-critical zeros generate negative directions in Weil-type quadratic forms is classical. Epoch 32's useful mathematical content is the explicit low-rank quartet coordinate system and the adjudicated limitations of two proposed proof architectures.

The original estate literature audit points to Bombieri's 2000 work on Weil's quadratic functional as essential prior context. Historical novelty of the exact auxiliary formulations remains a separate court.

## Publication rule

Nothing in this directory should be cited as:

- a proof of RH;
- a disproof of RH;
- discovery of an off-critical zeta zero;
- proof that an Euler product is the unique possible route to RH.

It is local spectral / functional-analytic mathematics extracted from an RH research program.
