# Epoch 32 RH Noise-Stripper — Adjudicated Release

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Source:** 100-round MSL Epoch 32 export, rounds 1098–1197  
**Status:** theorem/falsifier adjudication after three raw mining passes. **RH remains open.**

## Executive result

Epoch 32 did not prove RH and did not produce a new off-critical zeta zero. It did, however, produce a coherent local spectral-mechanics package inside the classical Weil quadratic-form framework, and the adjudication found two important corrections that materially sharpen the program.

The strongest bankable local mathematics is:

1. **Line-rigidity no-go for additive entire weights.** An additive entire weight that annihilates every critical-line pair also annihilates every symmetric off-line quartet. This kills a broad linear-holomorphic null-channel architecture, but not nonlinear/quadratic Weil criteria.
2. **Exact Weil defect split.** The finite-orbit algebra separates a positive energy from a nonnegative sigma-pair defect.
3. **Exact single-quartet defect operator.** On `[-L,L]`,
   \[
   K_a(u,v)=2(\cosh(a(u-v))-1)
   \]
   has the exact odd eigenfunction `sinh(au)` with eigenvalue
   \[
   \boxed{-\left(\frac{\sinh(2aL)}a-2L\right)}.
   \]
   This theorem is kernel-checked in the source packet.
4. **Finite-cluster inertia and J-Gram reduction.** For linearly independent feature vectors, `m` off-line quartets produce exactly `m` negative directions. The nonzero spectrum reduces to a `2m x 2m` Gram/sign matrix.
5. **Schur-complement and small-radius lower bounds.** These give honest quantitative control for restricted cluster geometries.
6. **Trace blindness.** Multiplication-weighted diagonal traces cannot see the cluster geometry because `|cosh|^2-|sinh|^2=1` pointwise.

The broad existence of negative directions in Weil's quadratic functional is classical; Bombieri's 2000 memoir already studies its eigenvalues and proves that, if only finitely many zeros are off the critical line, the number of negative eigenvalues eventually equals half the number of exceptional zeros. The value of the Epoch-32 package is therefore **not** a new Weil criterion. Its strongest potentially distinctive content is the explicit low-rank quartet kernel/eigenpair, the compact J-Gram reduction, and the cluster-conditioning analysis.

## Adjudication corrections that move the frontier

### Correction 1 — the source K7 deformation is invalid; the no-go is repairable and stronger

The source used

\[
q(w)=\frac{(w^2-(a+iY)^2)(w^2-(a-iY)^2)}{(w^2+Y^2)^2}
\]

and called `xi*q` entire. It is not: `q` has double poles at `w=+/- iY`, and its numerator is nonzero there for `a>0`.

A cleaner polynomial replacement is

\[
\boxed{
q_{a,Y}(w)=
\frac{(w^2-(a+iY)^2)(w^2-(a-iY)^2)}{(a^2+Y^2)^2}.
}
\]

It is even, real on the real axis, satisfies `q(0)=1`, adds exactly the desired symmetric quartet, and

\[
q_{a,Y}(w)-1
=
\frac{2(Y^2-a^2)w^2+w^4}{(a^2+Y^2)^2}.
\]

Hence on every fixed compact set it converges to `1` in every fixed finite derivative order as `Y -> infinity`. Therefore no finite compact jet of an even real order-one entire function can, by itself, rule out a sufficiently high inserted quartet. This is a stronger and cleaner finite-analytic-information no-go than the source statement.

See `FINITE-ANALYTIC-NOGO-REPAIR.md`.

### Correction 2 — the terminal uniform cluster-floor mission is false

The source finished by recommending a theorem of the form

> for `aL >= 4`, the most negative J-Gram eigenvalue of every finite off-line cluster is at least a fixed positive fraction (target about `1e-2`) of the isolated-quartet eigenvalue, uniformly in partner count and arrangement.

That statement is **false in the unrestricted finite-multiset family**.

For any fixed `a,L,r>0` and every `epsilon>0`, one can add sufficiently many near-line partner quartets with vertical offsets in `[-r,r]` so that the cluster still has negative spectrum but

\[
-\epsilon < \lambda_{\min}(Q)<0.
\]

The mechanism is superposition/approximation: bounded-frequency exponentials are complete on a finite interval; partner `cosh(bu)e^{i\xi u}` vectors with tiny `b` can approximate the target negative vector while their own `sinh(bu)e^{i\xi u}` negative pieces are made arbitrarily small. Repetition, or arbitrarily close distinct copies, makes the positive frame arbitrarily strong.

A deterministic finite-dimensional falsifier at the source's own `aL=4`, `Lr=2` regime pushes the relative floor below the proposed `1e-2` target and then toward zero as partner multiplicity grows.

See `UNIFORM-CLUSTER-FLOOR-NOGO.md`, `verify_cluster_floor_nogo.py`, and `VERIFIER-OUTPUT.txt`.

## What survives from the isolated-stripper branch

The **architecture** survives; the source headline does not yet.

The exact quartet eigenpair is valid. The elementary Gallagher/Sobolev step can be written rigorously as a **weighted** legal-energy bound

\[
\sum_\gamma |F(\gamma-Y)|^2
\le
\int_{\mathbb R}M(Y+x)
\left(|F(x)|^2+|F(x)F'(x)|\right)dx,
\]

where `M(t)` is the number of ordinates in the centered unit interval at `t`.

But the source replaced the variable `M(Y+x)` by a constant over an informal "effective window" although `F` is not compactly supported in frequency. Its own authority object marked that transfer adapter `PENDING`. Therefore K25/K26 are not yet unconditional zeta theorems as filed.

Likewise K52 is **not prime-only**: its local occupancy value `M=3` was obtained from `mpmath.zetazero`, and its archimedean correction was numerical rather than interval-certified. It remains a useful positive-control computation, not a regulator-grade certificate.

The repair path is concrete: combine the weighted inequality with an explicit global `N(T)` bound, exact autocorrelation of the sinh window, and interval arithmetic. The 2022 Hasanalizade–Shen–Wong zero-count bound is a clean published input for this repair.

See `ISOLATED-STRIPPER-AUDIT.md`.

## Corrected terminal frontier

The program should **not** spend the next mission proving an `m`-uniform constant J-Gram floor. That route is dead generically.

The right local question is now quantitative:

\[
\boxed{
\delta_m(aL,Lr,\text{separation},\text{multiplicity},\ldots)
=
\inf\frac{|\lambda_{\min}(Q_{\rm cluster})|}{|\lambda_{\rm iso}|}.
}
\]

Determine its decay under **zeta-compatible** constraints.

This matters because zeta supplies local zero-count information. If one can prove, for the relevant local complexity `m`, a floor such as

\[
\delta_m \gtrsim m^{-p},
\]

then a modest increase in support may absorb the loss. If the best possible floor can instead decay exponentially in `m`, then a polylogarithmic-prime-range strategy is likely incapable of winning when `m` itself is of logarithmic size.

The separate global problem remains: even perfect window-local exclusion is not a theorem forcing all higher windows clean. Any such compression theorem must use genuinely zeta-specific arithmetic structure. Davenport–Heilbronn shows only that functional equation plus generic Dirichlet-series structure is insufficient; it does **not** prove that the Euler product is logically the unique or weakest possible escape.

## Magnitude verdict

**No RH closure. No new zeta-zero information. Real auxiliary mathematics.**

The strongest honest interpretation is:

- the mission found a useful explicit coordinate system for the local negative spectrum of hypothetical off-line quartets inside Weil's classical criterion;
- several algebraic pieces are genuinely exact and some are kernel-checked;
- the run's terminal constant-floor conjecture is false, but adjudication converted that failure into a stronger no-go theorem and a much sharper next target;
- the finite-analytic no-go survives after replacing the source's faulty meromorphic deformation by an entire polynomial one;
- the advertised "unconditional isolated stripper" and "prime-only exclusion" require repair before publication as theorems.

That is an upward revision in **clarity and reusable mathematics**, not a downward rewrite into "nothing happened."

## Files

- `CLAIM-ADJUDICATION.md` — claim-by-claim decisions.
- `UNIFORM-CLUSTER-FLOOR-NOGO.md` — new theorem killing the terminal generic floor target.
- `FINITE-ANALYTIC-NOGO-REPAIR.md` — corrected/strengthened finite-information no-go.
- `ISOLATED-STRIPPER-AUDIT.md` — exact surviving core and required repair.
- `PRIOR-ART-AND-MAGNITUDE.md` — literature boundary and magnitude calibration.
- `EPOCH32-CLAIM-ADJUDICATION.csv` — compact machine-readable ledger.
- `verify_cluster_floor_nogo.py`, `VERIFIER-OUTPUT.txt` — deterministic falsifier.

## Literature boundary

- Enrico Bombieri, *Remarks on Weil's quadratic functional in the theory of prime numbers, I*, Rend. Lincei Mat. Appl. 11 (2000), 183–233.
- André Voros, *Sharpenings of Li's criterion for the Riemann Hypothesis*, arXiv:math/0506326.
- E. P. Balanzario and J. Sánchez-Ortiz, *Zeros of the Davenport-Heilbronn counterexample*, Math. Comp. 76 (2007), 2045–2049, DOI 10.1090/S0025-5718-07-01999-0.
- E. Hasanalizade, Q. Shen, P.-J. Wong, *Counting zeros of the Riemann zeta function*, Math. Comp. 91 (2022), arXiv:2107.06506.
