# For mathematical referees — Wilder's RH research programme in independently testable statements

**Jared Wilder · private technical abstract · November 2, 2026.**  
**Research corpus:** 12,869 files on frozen main (5,525 Lean source files, 747 mathematical/administrative Markdown records), plus two unmerged research PRs. **This is not a claim to prove RH, nor a claim that every theorem in the archive is independently verified or historically new.**

## The mathematical question

A hypothetical off-critical zero of the Riemann xi function is a well-defined analytic spectral defect. Multiple transformations—Jensen/Littlewood potential, Cayley finite Toeplitz matrices, Hardy-space prime filters, Hausdorff moments, Newman heat flow and the Xi/theta Stieltjes transform—make that defect visible. The key distinction throughout the programme is:

1. **Representability:** exactly recoverable finite spectral information;
2. **Resolution/conditioning:** how much finite observation is needed to detect it;
3. **Arithmetic legality:** a positive explicit-formula test compatible with prime, pole and entire-zero contributions;
4. **Certification:** precise theorem/proposition identity and source/remainder checks.

The project establishes specific local, finite, conditional and formal results at different stages. It has not bridged all four stages to a global RH contradiction.

## Ten reviewable mathematical propositions / packages

**1. Fixed-radius Jensen inverse theorem (paper-level).** For \(r>0\), \(k_r(z)=\log(r/|z|)\mathbf1_{0<|z|<r}\) has \(\widehat{k_r}(\xi)=2\pi(1-J_0(r|\xi|))/|\xi|^2>0\) (continuous nonzero origin limit). Hence convolution with \(k_r\) is injective on **finite signed planar Borel measures**. The vertical version has a related arcsine/Littlewood inversion. This reconstructs a complete continuum field, *not* a finite sample or RH. [Proof](../../epoch31-horizontal-zero-tomography-2026-09-12/PLANAR-ONE-RADIUS-JENSEN-TOMOGRAPHY.md).

**2. Signed finite spectral quartet (paper-level under stated Cayley conditions).** A single off-line quartet gives a \(4\times4\)-signature factor \(K=UJ_wU^*\) with two positive and two negative modes. For a generic \(m\)-quartet confluent cluster, exactly four singular values occur at each scale \(1,\varepsilon^2,\ldots,\varepsilon^{2(m-1)}\); the full finite cluster has inertia \((2m+,2m-)\) under rank assumptions. [Proof](../../epoch36-confluent-quartet-crowding-2026-09-13/MULTI-QUARTET-CONFLUENT-HIERARCHY.md).

**3. Bounded-cell finite-jet floor (paper-level conditional model).** Under a co-maximal probability-mass packet supported in a bounded vertical cell, a finite jet of its characteristic transform cannot vanish uniformly: the source gives a packet-count-independent polynomial negative-mode floor through a positive-definite finite Hankel-operator Gram. Unrestricted near-line partners are an explicitly proved *different* counterexample class. [Proof](../../epoch32-cluster-renormalization-2026-09-13/UNIFORM-FINITE-JET-FLOOR.md) and [no-go](../../epoch32-noise-stripper-adjudication-2026-09-13/pass2/DISTINCT-SIMPLE-CLUSTER-NOGO.md).

**4. Arithmetic singular-inner Hardy semigroup (paper-level).** With \(S_{m,c}(z)=\exp[-c\log m(1-z)/(1+z)]\), the exact identities \(S_mS_n=S_{mn}\) and \(\langle S_m,S_n\rangle=e^{-c|\log(m/n)|}\) connect multiplicative integers to Hardy geometry. Under a specified finite/growing cutoff and fixed-positive-displacement asymptotic, normalized pole evaluation separates from the active prime span. This is not a simultaneous admissible Weil separator. [Proof](../../epoch33-euler-domain-positivity-2026-09-13/PRIME-SINGULAR-INNER-HARDY-GEOMETRY.md).

**5. Positive Toeplitz cone, tail and rank-one reductions (paper-level).** The Epoch 34 arithmetic Laguerre construction proves a super-polylog omitted-prime **operator norm** estimate within its compatible parameter range; Epoch 42 proves Fejér–Riesz rank-one exactness for **Toeplitz-linear** PSD functionals. These results do not cancel the archimedean pole or all zero competitors at once. [Sources](../../epoch34-cone-preserving-arithmetic-stripper-2026-09-13/README.md), [factor reduction](../../epoch42-fejer-riesz-toeplitz-cone-collapse-2026-09-14/README.md).

**6. Dynamic determinant Fisher identity (exact finite-dimensional algebra).** For any positive normalized Desnanot homotopy \(D\), with \(R+A=1\), \(U=\log(D/B)\), \(V=\partial_tU\), \(W=\partial_t^2U\), and \(\ell=\log(A/R)\), its adaptive difference operator obeys \(L_DV=0\) and \(L_DW=-RA(\partial_t\ell)^2\). The heat equation is not required for this generic identity; global positivity persistence *is* required to apply it globally. [Proof](../../desnanot-odds-fisher-source-2026-09-12/README.md).

**7. Newman/Hermite local collision laws (conditional analytic).** At a hypothetical positive finite-multiplicity Newman threshold collision, zeros split at scale \(\sqrt{\Lambda-t}\), and the transformed Schur/Hausdorff sign test has an order barrier of scale \((\Lambda-t)^{-1/2}\). The unique double-collision characteristic ray can have cubic or resonant fifth-order delay. No positive Newman threshold is claimed; smooth positive-kernel simultaneous-collision controls prevent an invalid uniqueness inference. [Manuscript](../../manuscripts/2026-10-27/01-newman-collision-conditioning.md).

**8. Kernel-reported classical analytic Lean results (archived K-R).** Individual archived source/log pairs for Hardy's infinitely-many-line-zeros proof within RM14c, Landau exclusion RM10j, arbitrarily-late two-sided Ingham-type ψ oscillations RM12, all-height classical zeta zero-free region \`AlchAllHeightsB\`, and conditional RH criteria RM54a/55c record named Lean axiom prints \`[propext, Classical.choice, Quot.sound]\`. The log statements have been spot-checked in this freeze. A referee should receive the actual \`.lean\`, its hash, frozen Lake/Mathlib version and a **fresh independent build**, not merely this index. [Indexed sources](../../RH-INDEX-2026-10-29.md) and [packet](../../proof-packets/2026-10-29-night/README.md).

**9. Exact finite analytic and Xi/Hankel certificates (computer-assisted, non-Lean).** 136 one-center rational continuum inequality certificates at height at most 14 are logged in [RH-L11](../../RH-L11-ONE-POINT-PER-BOX-2026-10-27.md). [Theta PR #1](https://github.com/jaredwilder/riemann-hypothesis/pull/1) reports dual Hankel rank 17 and unshifted rank 18 positive, shifted rank 18 inconclusive. The [rational Schur residual criterion](HANKEL-SCHUR-OBLIGATION.md) is a sound abstract finite-dimensional decision rule; it has not independently certified this outstanding actual theta pivot. No finite rank implies RH.

**10. New Nicolas Abel-tail interface (paper-level).** With \(E=\theta-x\), \(P=\prod_{p\le x}p/(p-1)\) and \(Q=\sum_{p>x,k\ge2}(kp^k)^{-1}\), Abel summation and the Mertens constant give
\[
\log P(x)-\gamma-\log\log\theta(x)
=-\int_x^\infty E(t)\frac{\log t+1}{t^2\log^2t}\,dt-Q(x)+D(x).
\]
For \(x\ge e,E(x)\ge0\), \(0\le D(x)\le [E(x)^2/(2x^2\log x)](1+1/\log x)\), with second-order optimality at fixed \(x\). The missing global result is selected nonlocal tail sign from \(\neg RH\); a pointwise θ excursion does **not** imply it. [Derivation and boundary](NICOLAS-ABEL-TAIL.md).

## Three particularly important negative controls

- Arbitrarily many finite signs and fixed-compact analytic jets can miss remote exceptional zeros in a generic entire-function class; the repaired countermodel preserves entire-ness, not zeta-specific arithmetic.
- Strict positivity of every consecutive Toeplitz minor for \((1+z)^2e^z\) does **not** imply positive-time simplicity of zeros.
- A smooth strictly positive Gaussian-mixture theta-like Fourier kernel can have infinitely many simultaneous double zero collisions while obeying the backward heat equation.

These controls delimit exactly which tempting generalizations cannot be submitted as proved universal statements.

## The requested review

Please select **one** numbered theorem or certificate matching your expertise. The aim is a check of (i) the exact hypotheses, (ii) proof/certificate correctness, (iii) the clean scope of the deduction, and (iv) whether an equivalent result or stronger published theorem already exists. The underlying 12k-file private estate is not the expected reading assignment; an isolated 1–4 page statement/proof plus its minimal source can be provided with consent.

**Evidence and distribution:** D=paper derivation; C=conditional; K-R=archived Lean named-axiom receipt; I=external rational certificate; OPEN=incomplete global mathematics. Neither a CI pass nor model assessment is peer review. Unpublished private research; no automatic license to redistribute.
