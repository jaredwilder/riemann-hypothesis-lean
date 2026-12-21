# Epoch 32 novelty / prior-art audit

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Scope:** targeted literature and public-preprint search after three independent correctness adjudications.  
**Rule:** absence from these searches is **not** a priority certificate. Historical novelty remains unverified unless stated otherwise.

## Executive verdict

The broad operator program is **not novel**.

Three substantial pre-existing lines sit directly around Epoch 32:

1. **Weil/Bombieri spectral positivity.** Weil's quadratic functional is RH-equivalent; Bombieri studied support-restricted minimization, finite truncations and negative eigenvalues caused by off-line zeros.
2. **Modern truncated/operator Weil programs.** Suzuki, Connes–Consani–Moscovici and Groskin develop continuous/operator/Galerkin realizations and finite spectral certification.
3. **A very close May-2026 public defect-packet program.** Dean A. Kulik's *Half-Offset Carrier* explicitly decomposes off-line families into cosh/sinh channels, formulates local seam-defect packets, names a Riesz-sequence/uniform-lower-frame theorem as the global bottleneck, and numerically demonstrates severe Gram collapse for near-duplicate packets.

Classical nonharmonic Fourier/frame theory also already explains why arbitrarily close exponential frequencies destroy naive uniform Riesz lower bounds and why **divided differences** are the standard replacement for clustered frequencies.

Therefore Epoch 32 should **not** claim priority for:

- the idea that off-line zeros create negative Weil directions;
- use of finite Weil spectra/eigenvalues to detect RH failure;
- cosh/sinh decomposition of an off-line zero family;
- the broad "local defect packet + global frame lower bound" architecture;
- the observation that near-duplicate packets can destroy a uniform Gram floor;
- the general need for separation, orthogonalization or divided differences in clustered exponential families.

The strongest potentially distinctive results are narrower and exact:

- the closed finite-rank spectrum of the specific **line-relative quartet defect operator**;
- the exact `sinh(au)` eigenpair in that model;
- the explicit **softmax/Rayleigh masking bound** in terms of horizontal displacement gaps;
- the resulting **fixed-gap local polylogarithmic exposure theorem**;
- and, most importantly, the **tomography-to-masking bridge** identifying the masking budget with an exponentially tilted horizontal moment evaluated by the Epoch-31 Littlewood tomograph.

Targeted searches did not locate these exact statements or this last bridge. That is evidence for distinctive synthesis, **not** a claim of historical priority.

---

## 1. Classical parent: Weil and Bombieri

Enrico Bombieri's 2000 memoir, *Remarks on Weil's quadratic functional in the theory of prime numbers, I*, studies the same parent quadratic form. Its abstract states that the Weil functional is positive semidefinite iff RH, studies finite truncations/eigenvalues, and proves that if RH is false with only finitely many off-line zeros, then for large truncation the number of negative eigenvalues is exactly half the number of exceptional zeros.

Bombieri also numerically inserted a "fake zero" off the line, with its symmetric images, into finite zero sets and studied the resulting spectrum.

**Consequence:** the statements

> off-line zeros force negative Weil spectrum

and

> inspect finite/support-restricted Weil eigenvalues

are classical territory.

Epoch 32's correct positioning is an **explicit solvable local coordinate inside that framework**, not a new Weil criterion.

Reference:

- E. Bombieri, *Remarks on Weil's quadratic functional in the theory of prime numbers, I*, Rend. Lincei Mat. Appl. 11 (2000), 183–233. https://eudml.org/doc/252338

---

## 2. Modern Weil-operator neighborhood

The operator/truncation landscape is active in 2026.

### Suzuki

Masatoshi Suzuki's *Weil's quadratic form via the screw function* (arXiv:2606.09096) gives a continuous-function/operator framework unifying Yoshida, Bombieri, Connes–Consani and Connes–Consani–Moscovici.

### Groskin

Akiva Groskin's *A finite Guinand-Weil dictionary and archimedean tail order for the truncated Weil quadratic form* (arXiv:2607.02828) proves exact finite Galerkin-to-Guinand–Weil dictionaries and an explicit spectral tail budget for finite certification.

**Consequence:** "finite spectral instrument for Weil positivity" and "turn a finite operator vector into an explicit-formula test" are also occupied territory.

References:

- M. Suzuki, arXiv:2606.09096, https://arxiv.org/abs/2606.09096
- A. Groskin, arXiv:2607.02828, https://arxiv.org/abs/2607.02828

---

## 3. Closest conceptual prior found: Kulik, May 25 2026

Dean A. Kulik's public Zenodo report

> *The Half-Offset Carrier: A Runtime-Safety Framework for the Riemann Hypothesis via Involution-Symmetry Operator Theory*

was published **2026-05-25**, before Epoch 32.

It contains several ideas strikingly close to the mission prompt:

- exact fourfold zero-family decomposition;
- even/cosh and odd/sinh channels;
- a local seam-subtracted defect `D_(alpha,gamma)`;
- a positive local detector `Q_omega=||D||^2` vanishing on the seam;
- a proposed global prime-side quadratic norm;
- the explicit requirement that defect packets form a **Riesz sequence or have a uniform lower frame bound**;
- Gram-matrix diagnostics for cross-phase leakage;
- the statement that separated packets are nearly orthogonal while the hard problem is the full infinite Gram lower bound;
- numerical near-duplicate packets with normalized overlap about `0.998653` and smallest Gram eigenvalue about `3.48e-5`;
- exact duplicates producing a zero Gram eigenvalue;
- a roadmap asking either for a localized Gram lower bound or a no-go theorem if such a diagonalization fails.

This is too close to ignore.

**What it preempts conceptually:**

- "noise stripper" as a broad seam-defect architecture;
- cosh/sinh local defect packets;
- no-cross-phase-escape as a frame/Riesz problem;
- the broad warning that near-duplicate packets collapse a uniform Gram floor.

**What targeted comparison did not find there:**

- the exact kernel `2(cosh(a(u-v))-1)`;
- the closed `sinh(au)` eigenvalue `-(sinh(2aL)/a-2L)`;
- the full rank-3 line-relative spectrum;
- the J-Gram formula in Epoch 32's exact quartet cone;
- the explicit horizontal-gap softmax/Rayleigh theorem;
- the fixed-gap polylogarithmic exposure theorem;
- the Littlewood-tomography exponential-moment bridge.

Reference:

- D. A. Kulik, *The Half-Offset Carrier*, Zenodo 20370524, published 2026-05-25. https://zenodo.org/records/20370524

A related May-24-2026 Kulik report, *The Prime-Field Closure Functional*, also develops local hyperbolic defects and names a Riesz/lower-frame global obligation. Its global RH claims should not be treated as established mathematics, but its public existence matters for priority of the **architecture**.

- https://zenodo.org/records/20361705

---

## 4. Classical frame theory substantially anticipates the cluster obstruction

The no-uniform-floor theorem discovered during adjudication is mathematically useful for the **specific quartet defect family**, but its broad mechanism is classical.

For ordinary exponential systems on finite intervals, a uniform Riesz basis/sequence requires separation. When frequencies cluster, naive exponential lower bounds degenerate. Avdonin–Ivanov and Avdonin–Moran developed **exponential divided differences** precisely to handle arbitrarily close groups of frequencies and recover stable Riesz structures after renormalization.

References:

- S. A. Avdonin, S. A. Ivanov, *Exponential Riesz bases of subspaces and divided differences*, Algebra i Analiz 13:3 (2001), 1–17; St. Petersburg Math. J. 13:3 (2002), 339–351. arXiv:math/0103160.
- S. Avdonin, W. Moran, *Ingham-type inequalities and Riesz bases of divided differences*, Int. J. Appl. Math. Comput. Sci. 11 (2001), 803–820. https://eudml.org/doc/207532

**Novelty consequence:**

Do not sell

> near-duplicate packets destroy a uniform frame floor

as a new general functional-analysis principle.

The estate-specific theorem is instead:

> in the exact RH quartet-defect cone used here, the proposed constant J-Gram floor fails, and the floor can be driven to zero even with distinct simple partner quartets.

That is a useful application/regression theorem. Its mechanism has classical ancestry.

**KBK consequence:** divided-difference/cluster renormalization is now an obvious external tool worth importing for the near-co-maximal regime.

---

## 5. Result-by-result novelty adjudication

### A. Line-rigidity for additive entire weights

**Verdict:** exact and useful, probably elementary; no aggressive novelty claim.

It follows from the identity theorem/even-odd decomposition once stated. Publish as a clean no-go lemma, not a flagship novelty claim.

### B. Repaired finite-compact-jet no-go

**Verdict:** valid, useful regression theorem, but elementary enough that novelty should not be emphasized.

The polynomial insertion is a compact-convergence construction of a standard flavor in entire-function theory.

### C. Exact `sinh` quartet eigenpair

\[
K_a(u,v)=2(\cosh(a(u-v))-1),
\qquad
K_a\sinh(a\cdot)
=-\left(\frac{\sinh(2aL)}a-2L\right)\sinh(au).
\]

**Verdict:** potentially distinctive exact lemma; historical priority unverified.

Targeted searches for the exact kernel/eigenvalue in the RH/Weil literature did not return a direct match. However the identity is elementary once the kernel is written, and Bombieri's framework is close. Position it as an explicit closed-form local model.

### D. Full rank-3 line-relative quartet spectrum

**Verdict:** stronger potentially distinctive exact package; historical priority unverified.

Bombieri numerically observed negative modes after inserting a fake off-line zero, so "two negative modes" itself is not a novelty claim. The potentially distinctive content is the complete three-eigenvalue closed form and explicit inertia of this particular rank-3 operator.

### E. J-Gram finite reduction / Schur floor

**Verdict:** sharp application of standard finite-rank/Gram/Sylvester/Schur linear algebra. Do not claim the linear algebra itself as new.

### F. No-uniform-cluster-floor theorem

**Verdict:** useful specialized no-go; broad principle classical.

The theorem kills the MSL terminal target in the exact quartet family. But general frame theory and Kulik's public near-duplicate Gram experiment strongly anticipate the mechanism. Publish for exact scope/regression value, not as a new theorem about frames in general.

### G. Softmax/Rayleigh masking theorem

\[
\Theta_L=
\sum_j\left(\frac{P_{a,b_j}(L)}{S_a(L)}\right)^2,
\qquad
\frac{|\lambda_{\min}|}{|\lambda_{\rm iso}|}\ge1-\Theta_L,
\]

and for `b_j<=a-eta`,

\[
\Theta_L\le(4+o(1))m e^{-2\eta L}.
\]

**Verdict:** one of the strongest distinctive results of the adjudication. Targeted searches did not locate this exact horizontal-gap bound in the RH/Weil literature. Priority remains unverified.

Its value is not merely the inequality: it proves that the generic cluster no-go is a **near-degeneracy problem**, not a blanket death of the noise-stripper architecture.

### H. Fixed-gap local polylogarithmic exposure

For `m(Y)=O(log Y)` and a fixed horizontal displacement gap `eta`,

\[
L=\frac{1+\epsilon}{2\eta}\log\log Y+O(1)
\]

suffices locally, so the prime range remains polylogarithmic.

**Verdict:** potentially distinctive zeta/Weil corollary of the exact masking bound plus classical zero-counting. No direct match found in targeted search; priority unverified.

### I. Tomography-to-masking bridge

\[
\Theta_L
\lesssim e^{-2aL}
\int\cosh(2Lx)\,d\mu(x)
\]

and for the symmetric horizontal divisor with Littlewood potential `H`,

\[
\boxed{
\int(\cosh(2Lx)-1)\,d\mu(x)
=8L^2\int_0^\infty H(t)\cosh(2Lt)\,dt.
}
\]

**Verdict:** strongest distinctive cross-epoch synthesis found in the factory. Targeted searches did not locate an RH paper tying a local Weil packet-masking budget to the moving-edge Littlewood horizontal zero tomograph through this exponential convex functional. Historical priority is still unverified.

This is the cleanest candidate for a standalone research note because it connects two previously separate mechanisms and identifies a **specific new arithmetic target**: local exponentially tilted horizontal zero moments / exclusion of near-co-maximal horizontal crowding.

---

## 6. Safe publication language

### Safe

- "We derive an explicit closed-form quartet model inside the classical Weil quadratic-form framework."
- "A targeted literature search did not locate the exact rank-3 spectrum / softmax masking inequality / tomography-to-masking bridge stated here. Historical priority remains unverified."
- "The broad spectral and frame-theoretic architecture is classical or has close public antecedents; the contribution is the exact specialization and the cross-coordinate synthesis."
- "The generic constant-floor target fails; a horizontal-gap-dependent bound survives and isolates the near-co-maximal regime."

### Do not say

- "first noise stripper for RH";
- "first off-line defect detector";
- "first frame/Riesz formulation of the RH obstruction";
- "first proof that clusters can mask defects";
- "new Weil criterion";
- "new proof architecture for RH" without major qualification;
- "novel" as an unqualified historical claim.

---

## 7. Novelty verdict

The adjudication factory did **not** discover a wholly new RH architecture. It found something more defensible:

> **an exact, quantitatively sharpened local spectral-mechanics package inside a classical/occupied architecture, plus a cross-epoch bridge from Littlewood horizontal tomography to Weil cluster conditioning that targeted searches did not locate elsewhere.**

The best research-facing headline is therefore not "new route to RH." It is:

> **Horizontal zero geometry controls local Weil defect conditioning through an explicit exponential-moment law.**

That statement captures the strongest distinctive synthesis while respecting Bombieri, current operator-Weil work, Kulik's prior defect/frame program, and classical nonharmonic Fourier theory.
