# Epoch 32 adjudication — Pass 2

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Mode:** independent second correctness sweep against the raw 100-round export and first adjudication. **RH remains open.**

## Executive result

Pass 2 changes the adjudicated state in three upward directions.

### 1. The single-quartet line-relative defect has a complete closed spectrum

Epoch 32 promoted only the exact odd `sinh(au)` eigenpair. Returning to D14 shows more structure.

For

\[
D_a=2(c\otimes c-s\otimes s-1\otimes1),
\qquad c=\cosh(au),\ s=\sinh(au),
\]

the operator has rank exactly three and inertia

\[
\boxed{(n_+,n_-)=(1,2).}
\]

The odd negative eigenvalue is the previously sealed one,

\[
-\left(\frac{\sinh(2aL)}a-2L\right),
\]

and the other two eigenvalues are explicit closed forms on the even span. This resolves an ambiguity in the source: the raw quartet sector `2(c⊗c-s⊗s)` has one negative direction, while the **line-relative** defect has two.

See `FULL-QUARTET-DEFECT-SPECTRUM.md`.

### 2. The isolated stripper's asymptotic scale survives

Pass 1 correctly rejected K25's use of one constant local zero count over an informal finite "effective frequency window." However, the exact weighted Gallagher inequality plus the unconditional global estimate

\[
M(t)=O(\log(|t|+3))
\]

is enough to prove

\[
E_{\rm legal}(Y)
\ll_a (1+L)S\log(Y+3),
\qquad
S=\frac{\sinh(2aL)}{2a}-L,
\]

up to a lower-order `Y`-independent weighted Fourier term that has the same `(1+L)S` scale.

The tuned isolated quartet contributes a negative amount of order `S^2`, so line-background exposure occurs once

\[
S\gg (1+L)\log Y.
\]

Consequently the original qualitative support law is repaired:

\[
\boxed{
L=\frac{\log\log Y}{2a}+O_a(\log\log\log Y),
}
\]

with compact-support prime range

\[
\boxed{e^{2L}=(\log Y)^{1/a+o(1)}.}
\]

This remains only an **isolated-defect** theorem; clusters and the global height tail remain open.

See `ISOLATED-STRIPPER-ASYMPTOTIC-REPAIR.md`.

### 3. Simplicity does not rescue the generic cluster floor

The first adjudication used repeated near-line partners to prove the uniform cluster floor tends to zero. Exact multiplicity is unnecessary. Every finite repeated construction can be perturbed into a configuration of **distinct, unit-multiplicity** quartets, and finite-rank eigenvalues vary continuously.

Therefore the generic no-uniform-floor result survives a simplicity restriction unless one also imposes quantitative local separation/complexity constraints.

See `DISTINCT-SIMPLE-CLUSTER-NOGO.md`.

## Corrected research frontier after Pass 2

The local picture is now sharper:

1. An isolated off-line quartet is strongly exposed: its odd negative mode grows exponentially in support and legal critical-line energy can be stripped at `log log Y` support asymptotically.
2. The line-relative defect actually has a second negative mode, but that mode is polynomial-scale and does not beat the odd mode asymptotically.
3. Arbitrarily complicated near-line partner configurations can still drive the cluster's most negative raw-quartet direction arbitrarily close to zero, even with distinct simple partners.
4. Therefore the right cluster theorem is a **complexity/separation dependent quantitative floor**, not a universal constant.
5. Even a perfect window-local theorem still needs a separate zeta-specific tail/compression mechanism to become RH.

Pass 2 therefore restores part of the positive K25/K26 architecture while strengthening the negative cluster theorem. No contradiction exists: the isolated geometry is strong; the many-body conditioning is the local obstruction.

## Files

- `FULL-QUARTET-DEFECT-SPECTRUM.md`
- `ISOLATED-STRIPPER-ASYMPTOTIC-REPAIR.md`
- `DISTINCT-SIMPLE-CLUSTER-NOGO.md`
- `verify_pass2_spectrum.py`
- `VERIFIER-OUTPUT.txt`
