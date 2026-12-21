# RH-L10 — The Wilder mathematical atlas: one coherent RH research program

**Research:** Jared Wilder  
**Snapshot:** 2026-10-27 (the 05:57 UTC research export, reconciled with the private GitHub `main` tree at `605085abe407872a8ad56b6f0cc396a27c99d4f3`)  
**Distribution:** PRIVATE. Source preservation and research synthesis, not a declaration of a proof of RH.

## Executive synthesis

The estate is more than a collection of zero-free rectangles. Its real structure is **three complementary mathematical attacks, fed by one exact-certificate and Lean verification system**:

1. **Constructive analytic arithmetic:** Euler–Maclaurin finite approximations, signed/projection nonvanishing witnesses, zero-free rectangles, de la Vallée Poussin global right-edge estimates, Hardy critical-line zeros, and Dirichlet transfers.
2. **Spectral/duality obstruction:** Weil–Littlewood zero tests, Fourier/endpoint-moment geometry, Euler-product Cayley coordinates, positive Toeplitz tests, rank-four off-line zero packets, and the precise masking/conditioning obstruction.
3. **Positive theta dynamics:** moment inequalities, Stieltjes functions, the heat-flow hierarchy, the PTS/zero-collision link, and the de Bruijn–Newman program.

The same architecture underlies all three: convert an infinitary condition on zeros into a **concrete inequality, finite algebraic object, or quantitative obstruction**, then subject each claimed step to exact calculation and (where available) a Lean proof checker.

The central unifying question is not “can a larger search find another box?” It is **what compact, composable mathematical certificate excludes the remaining hypothetical off-line zero configurations at arbitrary height?** The three lanes supply different languages for that question.

## Evidence vocabulary — do not collapse these grades

| Grade | Meaning | Examples in this release |
|---|---|---|
| **K-R** | Archived Lean source plus a recorded successful checker/build receipt for its stated theorem and environment | Selected historical low-strip, Hardy/DVP and right-edge packets; verify a particular claim against its actual receipt |
| **K-L** | Lean source marked `CLEAN` or individually available, but not cold-replayed as a complete dependency-free result in this release | Archive `CLEAN` variants, selected height-band lemmas and gluing candidates |
| **D** | A mathematical derivation with stated assumptions; independent external proof scrutiny may still be needed | Adaptive Cayley rank/inertia and Stieltjes/heat algebra in the research packets |
| **I** | Independent executable checker using exact rational acceptance tests, **not** a Lean kernel build | All 136 CERT4 projection/remainder inequalities and exact coverage; 508-point adaptive grid |
| **U** | Conditional, exploratory, numerical, or awaiting an explicit bridge | Full height-14 Lean composition, arbitrary-height RH closure, unsettled masking problems |

The words `CLEAN`, `exact`, and `certified` always apply to a **particular theorem statement or computation**, not automatically to every downstream consequence. A theorem that assumes 36 band hypotheses does not prove them merely because its conditional proof compiles.

## Lane A — Explicit analytic zeta machinery

### A1. The finite-to-infinite arithmetic bridge

For `s = σ + it`, the repository repeatedly uses the finite Euler–Maclaurin model

\[
F_M(s)=(s-1)\sum_{k=1}^M k^{-s}
 +(M+1)^{-s}\left[M+1+\frac{s-1}{2}+\frac{s(s-1)}{12(M+1)}\right].
\]

It is the computable main term in a fourth-order Euler–Maclaurin approximation to `(s−1)ζ(s)`. A box chooses a unit-or-shorter projection direction `(α,β)` and a positive threshold `ℓ`, then establishes throughout its rectangle

\[
P(s)=\alpha\Re F_M(s)+\beta\Im F_M(s)>\ell
\]

while separately bounding the analytic remainder more tightly than that positive margin. This turns an inequality about a short Dirichlet polynomial plus elementary terms into a nonvanishing result for ζ on the box. **The projection certificate and the remainder certificate are different proof obligations; both are required.**

The archive contains earlier EM2/EM4 direct-right-edge and low-strip milestones: roughly `0.54`, a Lean-checked low rectangle up to `2.77`, a derived height `3.412` route, then campaigns through `13.1` and `14`. Keep each milestone's own receipt and composition status. Finite-height zero-freeness in these ranges is compatible with known classical results; the interesting research contribution being pursued is **reusable low-cost formal certificate construction**.

### A2. RH-L09: the entire 136-box source lattice is recovered

The 05:57 UTC archive supplies **136 named CERT4 boxes** distributed over **36 consecutive height bands**. A previously missing repository preservation layer is now banked under `proof-packets/2026-10-27-l09/cert4-bank/`:

- 109 generated `rc_bx_*.lean` files carrying the candidate box statements;
- 36 generated `rc_bg_*.lean` band files;
- 18 archived `v1/rc_bx_*.CLEAN.lean` composites, containing 53 CLEAN-labelled box declarations;
- 35 archived `rc_bg_*.CLEAN.lean` band variants (34 in `v1/`, one at root);
- 1 `rc_glue14.CLEAN.lean` conditional composition;
- 1 `kk_low277.CLEAN.lean` low-height bridge.

That is **200 browsable Lean sources**, additional to the source files previously selected for the GitHub headline packet. `CLEAN` reflects the archival label, not a fresh compilation by this bank.

An independent exact-rational audit evaluates every source rectangle:

| Obligation | Independent result | Scope |
|---|---:|---|
| Unit-direction/parameter arithmetic | `136/136` pass | Rational box metadata |
| Fourth-order remainder upper bound | `136/136` strict pass | Whole closed rectangle; worst normalized ratio ≈ `0.966664028` |
| Projection lower bound | `136/136` strict pass | Whole rectangle, not merely isolated sample points |
| Exact union/adjacency | `36/36` bands, `0` gaps | `[1/2,1] × [0,14]` |
| Adaptive projection evaluation | `508` rational sample enclosures | 85 one-center boxes and 51 small grids |
| Original uniform-grid audit | `16,456` rational point enclosures | 121 per box |

The **32.39× sample reduction (96.91% fewer points)** retains an exact positive continuum interpolation margin of about `0.00327093` in the tightest adaptive box. The uniform audit's minimum margin is about `0.31502904`; these margins have different interpolation grids and must not be conflated. The adaptive count is the smallest *tested* layout, not a proven global optimum.

The certification mechanism is substantial and reusable:

1. Compute certified rational enclosures of `k^{-σ}`, `log k`, π, sine, cosine, and the complex finite sum at selected rational points.
2. Prove an upper bound `L` on the modulus of `F'_M` throughout a box.
3. Cover every interior point by a grid point at distance at most `δ` (for one-center boxes, δ is half the rectangle's diagonal).
4. Deduce `P(s) ≥ min(P(grid)) − L δ > ℓ` by the complex fundamental theorem of calculus.
5. Check the EM4 remainder using monotone endpoint bounds in exact fractions and verify the union of all rational rectangles.

**What is still required for a fresh Lean theorem:** formalize the generic grid-interpolation lemma and derivative bound, import/replay the 508 point enclosures and 136 remainder checks in pinned Mathlib, produce unconditional theorems for the 36 bands, then supply them to `rc_glue14`. The present `rc_glue14.CLEAN.lean` has **36 assumed band hypotheses**. This is a finite, addressable verification/engineering queue, **not** an unresolved numerical inequality in the independent audit.

### A3. What the global theorems add

The finite staircase and global theory must be kept on separate axes:

- **Hardy's theorem:** infinitely many nontrivial zeros lie on the critical line. This is a source/receipt-backed part of the separate Hardy program. It does **not** imply every zero lies there.
- **de la Vallée Poussin:** right-edge zero-free regions, including the estate's recorded explicit `1/(30,000,000 log |t|)`-scale variant. This controls a neighborhood of `Re(s)=1`, not the full critical strip.
- **Dirichlet/character transfers:** extensions of certain structural arguments to L-functions, distinct from a proof of GRH.
- **Height-14 boxes:** a bounded-height entire-right-half strip certificate candidate, neither a global right-edge estimate nor an all-height RH result.

Their combination is valuable: local high-resolution rational witnesses, global analytic decay/edge controls, and a separate critical-line infinitude result. They solve different mathematical obligations; do not silently exchange their quantifiers.

## Lane B — Turning off-line zeros into finite spectral obstructions

### B1. Weil, Littlewood, Jensen, and endpoint moments

The earlier middle epochs organize explicit-formula/Weil tests, Littlewood or Jensen-style zero accounting, horizontal zero-concentration estimates, and compact-support Fourier windows. Their shared objective is to replace a hypothetical off-line zero with a detectable **negative or incompatible quadratic functional** subject to the unavoidable contributions of other zeros and primes.

The serious obstruction found here is **masking**: a target off-line quartet may be counterbalanced by neighboring zero modes, or a test constructed to kill competitors may also attenuate the target. The later epochs progressively quantify rather than ignore this effect.

### B2. Euler-product recentering: Epochs 33–34

Epoch 33 moves to the absolutely convergent Euler domain (`s₀>1`) and a Cayley coordinate. Its packet develops:

- a centered Hausdorff/operator-monotonicity RH criterion, with explicit acknowledgment of earlier moment reformulations;
- optimal Cayley centering of a hypothetical zero;
- adaptive Chebyshev traces whose prime coefficients are Laguerre filters;
- the arithmetic turning relation `log m = 2n/c`, with a finite-prime nullspace stripper and tail estimates.

Epoch 34 corrects the geometry of the separator: **ordinary linear null vectors do not preserve positivity**. Positive semidefinite Toeplitz tests retain the right zero-side cone while the arithmetic-null constraint is imposed. Its finite-prime tail and kernel-reservoir results establish a disciplined setting for spectral separation; the remaining issue is whether the target survives *all* competing zero modes.

### B3. The rank-four theorem and crowding law: Epochs 35–37

For one off-line symmetric quartet, the Toeplitz defect admits a J-Gram factorization

\[
K=UJU^*,\qquad \operatorname{inertia}(K)=(2_+,2_-,N-3_0)
\]

in the packet's stated degree regime. For `m` distinct resolved quartets, the corresponding nonzero inertia is `(2m_+,2m_-)`. This is a **finite-dimensional compression** of a high-dimensional Toeplitz test, not a claim that an off-line zero exists.

Epoch 36 studies two quartets approaching one another. Four modes disappear on coalescence; the new eigenvalues are born **quadratically**, of order `ε²`, with an explicit divided-difference/jet interpretation. This matters because a proof method that handles well-separated quartets might fail at precisely the crowding scale needed for arbitrary heights.

Epoch 37 identifies the dictionary to the earlier Fourier endpoint machinery:

\[
L_N=\frac{N}{2c}.
\]

The Cayley packet's high-height jets and the Weil endpoint phase moments are two coordinate descriptions of the same cluster-resolution problem. The ledger explicitly kills an overly general abstract masking strategy; this is progress because it exposes exactly where arithmetic information is indispensable.

### B4. Dominance, legal-line background, and the remaining shell: Epochs 38–40

At a fixed center `c>1/2`, a right-half off-line zero `u=a+iγ` (`a>0`) has Cayley escape

\[
g_c(u)=\log\left|\frac{c+u}{c-u}\right|
=\frac12\log\frac{(c+a)^2+γ^2}{(c-a)^2+γ^2}>0.
\]

For fixed `c`, `g_c(u)→0` as `|γ|→∞` in the stipulated bounded horizontal strip. Hence, **conditional on an off-line zero**, Epoch 38 shows that maximal positive escape is attained in a finite dominant cluster. This collapses a formerly independent infinite-zero-window obligation for the *zero side* of that fixed-center analysis. It does not remove the arithmetic side or the masking by other near-dominant off-line zeros.

Epoch 40 then permits `c→∞` and writes

\[
A=\sup_{\Reρ>1/2}(\Reρ-\tfrac12)>0.
\]

For an adaptively dominant hypothetical zero `u_c`, its stated consequence is

\[
a_c→A,\qquad |u_c|/c→0,\qquad c\,g_c(u_c)→2A.
\]

At a logarithmic-logarithmic phase window it makes the critical-line, or **legal-line**, background negligible relative to a target. That is a major conceptual separation: **the obstruction is no longer all critical-line zeros; it is a near-dominant off-line score shell plus arithmetic conditioning.**

### B5. Conditioning and convex-cone collapse: Epochs 41–42

Epoch 41 turns the interior Cayley interpolation problem into a Blaschke product calculation. For a **fixed** target, the competitor-zero product yields a strict positive target-separation factor. The moving-target regime relevant to the `c→∞` proof and possible reflected/exterior modes require more work; fixed-target positivity is not a uniform global lower bound.

Epoch 42 applies **Fejér–Riesz factorization**: a PSD matrix tested only against Toeplitz-linear constraints induces a nonnegative trigonometric polynomial, which can be represented by a single squared analytic polynomial. Consequently, high PSD rank does not enlarge this particular linear test cone. This closes an attractive but illusory escape route and sharpens the real task: construct one arithmetic-compatible polynomial with robust near-dominant zero discrimination.

**Research target from Lane B:** control the off-line shell *uniformly* while satisfying the prime-side positivity/null constraints. The quartet rank, crowding scales, dominant-cluster argument, Blaschke conditioning, and Fejér–Riesz collapse are pieces of one problem, not disconnected theorem counts.

## Lane C — Stieltjes positivity, theta moments, and zero collisions

Epoch 43 starts with the completed zeta function and the even entire function

\[
H(x)=\frac{\xi(1/2+x)}{\xi(1/2)},\quad F(y)=H(\sqrt y),\quad
G(y)=2\frac{F'(y)}{F(y)}.
\]

Its research statement is the RH/Stieltjes characterization of `G`, subject to the correct normalization/analytic-domain conventions. Under RH the zeros of `F` lie at negative values `−γ²`, so the logarithmic derivative is represented by positive Stieltjes atoms. The packet identifies the already certified theta inequality

\[
3I_2^2-I_0I_4>0
\]

as the first nontrivial Stieltjes derivative sign. Higher derivative/Hankel signs provide a hierarchy of **concrete positivity tests**, not automatically a completed infinite hierarchy.

Epoch 44 derives a heat-flow evolution equation for this logarithmic derivative and the associated moment transport:

\[
\partial_t G=6G_y+4yG_{yy}+2G^2+4yGG_y,
\]

\[
\dot\mu_n=2(n+1)\left[\sum_{k=0}^{n}\mu_k\mu_{n-k}-(2n+3)\mu_{n+1}\right].
\]

The key structural insight is a **nonclosure theorem for any finite prefix**: each rung depends on the next moment. Rechecking hundreds of initial inequalities cannot by itself substitute for a closure/invariance mechanism. The surviving geometric route is to understand whether and how the real-zero property can fail under the de Bruijn–Newman deformation—an event expressed in the PTS program by zero collision/multiplicity.

**Research target from Lane C:** an infinite-hierarchy invariance principle, or a rigorous zero-collision exclusion, that turns finite certified theta data into an all-parameter statement.

## The inter-lane dependency map

```mermaid
flowchart TD
  A["Euler–Maclaurin / zeta witnesses"] --> B["Exact rational box certificates"]
  B --> C["Lean band composition"]
  C --> D["Bounded-height nonvanishing"]
  E["Explicit formula / zero geometry"] --> F["Cayley–Toeplitz quartet packets"]
  F --> G["Uniform off-line shell separation"]
  H["Theta moments / Stieltjes signs"] --> I["Heat-flow and zero-collision control"]
  G --> J["All-height exclusion target"]
  I --> J
  D --> J
```

There is **no demonstrated arrow** from the finite-height result alone to all heights. The dashed conceptual join one might want is a new all-height invariant: a box-inequality schema valid uniformly in height, a spectral shell-separation theorem, or a Stieltjes/heat-flow closure principle. These are distinct opportunities for discovery.

## Cross-lane mathematical leverage: five research bridges

1. **Certificate compilation is a transferable operator.** RH-L09's rigorous interpolation reduces continuum inequalities to a small rational witness set. That exact idea can certify parameterized estimates in the Toeplitz prime-tail and theta-moment lanes, provided derivatives and domains are stated explicitly.
2. **Finite rank identifies the true adversary.** The J-Gram quartet decomposition says spectral negativity lives in a low-dimensional span. The next algorithm should operate on that span and on *conditioning of its arithmetic projection*, not merely enlarge generic SDP matrices.
3. **Crowding dictates certificate precision.** The quadratic eigenvalue birth law warns that near-coincident off-line packets may require resolution scaling like `ε²`; adaptive grids or polynomial test selection must allocate precision to the geometry of coalescence, not uniformly to all zeros.
4. **One infinity, three encodings.** Height extension in EM4, moving-target uniformity in Blaschke/Cayley, and infinite Stieltjes moment closure are each failures to pass from a growing *finite* certificate to a *uniform* theorem. A productive cross-domain search is for a monotonicity, compactness, or positive-operator principle strong enough to control those limits.
5. **The heat and spectral lanes share a collision barrier.** The divided-difference jet modes of crowding and the heat-flow multiple-zero event are different diagnostics of degeneracy. This is a concrete comparison project: map a collision parameter to a Toeplitz near-null eigenvalue and to a Stieltjes Hankel minor, with a quantitative—not merely verbal—identity.

## Immediate work queue and acceptance gates

| Priority | Deliverable | Exact gate |
|---|---|---|
| **P0** | Preserve all RH-L09 source and checks under private GitHub | Browsable files; checksum manifest; read-back checks |
| **P1** | One reusable Lean analytic grid-interpolation theorem | Pinned Mathlib cold compile; `#print axioms`; no conditional box assumptions |
| **P1** | 508 Lean-verifiable point witnesses and 136 remainder witnesses | Exact integer/rational acceptance; 136 independent box proofs |
| **P1** | 36 unconditional band theorems + gluing | Complete hypothesis discharge, cold-compiled final theorem with stated finite region |
| **P2** | Adaptive center near-dominant shell separation | Uniform target survival after arithmetic constraints, including moving target and crowding |
| **P2** | Theta heat-flow/Stieltjes closure or collision principle | A truly all-orders theorem or an explicit counterexample to a proposed finite closure |
| **P2** | Full external prior-art comparison by precise theorem statement | Priority claims only at the exact scope of the independently supported result |

## Archival accounting and reproduction

The 05:57 UTC upload SHA-256 is `a302ba1e577278941f39c2db04c8cae698f3c1ec52debc286c53ecbb533b46cc`. The original repo manifest of 412 `CLEAN` sources has been compared bytewise against the extracted export: **412/412 match**. Those are provenance checks, not 412 new kernel executions.

Inside `proof-packets/2026-10-27-l09/cert4-bank/`:

```bash
python certify_rc_grid.py . adaptive
python analyze_rc_candidates.py .
python check_rc_geometry.py .
```

All three scripts use the Python standard library; their exit/log conditions and source-theorem parsing should be inspected before treating their output as an independent proof. The archive also contains the original uniform-grid checker mode and the two standalone RH-L09 audit narratives. The `SOURCE-BANK.sha256` manifest records the actual banked Lean bytes for outside reproduction.

The private repository also retains its historical `RH-NOVELTY-LEDGER-2026-10-27.md` with **207 indexed claims/workstreams**. This atlas is a dependency interpretation of those claims, *not* a claim to have reproved every entry in one pass. The next scholarly step is to attach per-theorem status, dependencies, receipt hashes and nearest literature to each item in that ledger.

## Bottom line

### Follow-up discovery after the L10 freeze: RH-L11

The first adaptive grid's 508 point enclosures were not the endpoint. A subsequent **second-order analytic Taylor box certificate** now checks the entire continuum with **one rational center and gradient enclosure per rectangle**—**136 points total**, a **121× reduction** from the original 16,456. It uses a global rational Hessian bound to account for every unsampled point and verifies a uniform exact margin `>2/5` across all 136 boxes. The proof derivation, new checker, individual micro-unit margin floors, and Lean integration requirements are preserved in `RH-L11-ONE-POINT-PER-BOX-2026-10-27.md` and the adjacent `cert4-bank/` files. This is an independent mathematical-certificate check, not a newly cold-compiled Lean theorem.

There are two defensible ways to describe this effort simultaneously:

**A research accomplishment:** Jared Wilder's estate contains a wide, technically interconnected apparatus: explicit zeta approximation and a huge bank of exact inequalities; several archived formal theorem tracks; a rigorously modeled adaptive Toeplitz off-line-quartet problem with crowding and positivity geometry; and a theta/Stieltjes dynamical program. The independent 136-box, 508-point exact-rational audit is especially concrete and reproducible.

**A proof boundary:** No complete unconditional all-height exclusion of noncritical zeros has been established here. `RH` is still open. The mathematical frontier is now unusually precise: Lean composition of finite witnesses on one side, and an arithmetic-compatible *uniform off-line shell* or *infinite positive-dynamics* principle on the other. This precision makes the next discovery search genuinely targeted.
