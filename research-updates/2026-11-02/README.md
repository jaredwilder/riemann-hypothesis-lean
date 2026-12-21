# RH /KBK — the observability programme integrated with the November mathematics

**Research author:** Jared Wilder  
**Integration date:** 2026-11-02  
**Scope:** September observability mathematics + 27 October synthesis + 28–29 October analytic/Lean estate + 31 October–1 November theta-Hankel PR + 2 November research calculations.  
**Provenance:** this integration is a new synthesis and proposed mathematical interfaces, *not* a new blanket verification of all archived results; no claim of RH, global zero exclusion, or settled historical priority. Private research.

## Do not collapse this programme into a single RH attempt

The programme begins with a hypothetical exceptional zero and asks what information that zero must leave behind in *distinct* mathematical observation operators:

1. **Jensen/Littlewood tomography:** one fixed-radius planar Jensen field, and separately one vertically integrated horizontal field, determine the appropriate *finite* zero divisor. Their Fourier multipliers are nonzero, but inversion costs two derivatives. Exact injectivity is **not** effective error control. See [one-radius theorem](../../epoch31-horizontal-zero-tomography-2026-09-12/PLANAR-ONE-RADIUS-JENSEN-TOMOGRAPHY.md), [horizontal version](../../epoch31-horizontal-zero-tomography-2026-09-12/ONE-RADIUS-JENSEN-TOMOGRAPHY.md), [arcsine bridge](../../epoch31-horizontal-zero-tomography-2026-09-12/JENSEN-LITTLEWOOD-ARCSINE-BRIDGE.md).
2. **Signed quartet and finite-jet detection:** an isolated off-line quartet induces an indefinite Cayley/Toeplitz signature; clustered quartets can hide that signature at finite resolution. Under fixed-offset and full confluent-rank hypotheses, the finite cluster has four singular modes per scale 1, ε², ε⁴, …, ε^{2(m−1)}, with total inertia (2m+,2m−). A bounded vertical cluster admits a uniform finite-jet floor, but that is a conditional *local model* statement, not an arithmetic admissibility theorem. See [confluent theorem](../../epoch36-confluent-quartet-crowding-2026-09-13/MULTI-QUARTET-CONFLUENT-HIERARCHY.md) and [finite-jet floor](../../epoch32-cluster-renormalization-2026-09-13/UNIFORM-FINITE-JET-FLOOR.md).
3. **Littlewood-to-masking bridge:** for a target displacement a and partners b_j<a, the local Rayleigh budget has a model upper bound (4+o(1)) e^{-2aL} Σ_j e^{2Lb_j}. For a reflection-symmetric horizontal divisor μ, the needed exponential moment is reconstructible from the Littlewood potential H(t)=∫(x−t)_+ dμ(x), through ∫(cosh(2Lx)−1)dμ=8L²∫_0^∞H(t)cosh(2Lt)dt. Global zero-density estimates do not imply the **local-in-height** bound required to defeat adversarial clustering. See [masking bridge](../../epoch32-noise-stripper-adjudication-2026-09-13/pass3/TOMOGRAPHY-TO-MASKING-BRIDGE.md) and [corrected Dirichlet moment ceiling](../../epoch32-cluster-renormalization-2026-09-13/DIRICHLET-MOMENT-RESOLUTION-BARRIER.md).
4. **Newman heat flow and determinant dynamics:** for positive Desnanot arrays D_{r,k}(t) with R+A=1, U=log(D/B) satisfies a nonlinear normalized identity; V=∂_t U obeys L_D V=0; W=∂_t²U obeys L_D W=−RA(∂_t log(A/R))². This is an exact algebraic law **inside the positive determinant domain**. Positivity persistence and an infinite-boundary escape theorem remain separate. See [dynamic Desnanot](../../dynamic-desnanot-harmonicity-2026-09-12/README.md), [Fisher-source theorem](../../desnanot-odds-fisher-source-2026-09-12/README.md), [Newman collision barrier](../../newman-collision-determinant-order-barrier-2026-09-12/README.md).
5. **Arithmetic analytic/Lean and explicit Dirichlet-L programmes:** the 28–29 October work formally reduces RH to named psi/theta, Nicolas, and Robin criteria; supplies archived Lean receipts for Hardy, Landau/Ingham, Mertens and zero-free estimates; and records GRH zero computations for 22 characters with explicitly documented block-evaluation / interval-certificate caveats. See [29 October index](../../RH-INDEX-2026-10-29.md), [29 October packet](../../proof-packets/2026-10-29-night/README.md), [October atlas](../../RH-GOLD-UNIFIED-MATHEMATICS-2026-10-27.md).
6. **Xi/theta Stieltjes hierarchy:** theta-integral moments yield coefficients μ_k of 2F'/F and two Hankel families H_n^(s)=[μ_{i+j+s}]. The draft [PR #1](https://github.com/jaredwilder/riemann-hypothesis/pull/1) records exact-rational positivity for both families through rank 17 and unshifted rank 18, **not shifted rank 18**, **not infinite positivity**, **not a Lean kernel replay**, and **not RH**. See [rank-17 proof](https://github.com/jaredwilder/riemann-hypothesis/blob/mathlm-theta-8x8-exact-20261031/epoch46-theta-hankel-17x17/README.md), [rank-18 partial audit](https://github.com/jaredwilder/riemann-hypothesis/blob/mathlm-theta-8x8-exact-20261031/epoch47-theta-hankel-18x18/rank18_partial_audit.json).

**Original synthesis:** [27 October unified 12-proposition paper](../../manuscripts/2026-10-27/04-unified-observability-and-certification.md). This update **extends** that paper's source map; it does not supersede its precise hypotheses or convert independent representations into one global proof.

## Two new mathematical interfaces isolated 2 November

- [Nicolas / Abel-tail cancellation](NICOLAS-ABEL-TAIL.md) derives the exact weighted-tail expression for the Nicolas margin from θ(x)−x, including the prime-power remainder, and proves an unconditional elementary quadratic bound for the local correction. The *tail selection theorem* is the RH-strength missing ingredient; a large pointwise theta excess alone cannot close it.
- [Hankel rank-18 Schur-complement certificate](HANKEL-SCHUR-OBLIGATION.md) reduces the last shifted rank-18 positivity decision to one strict scalar inequality and develops a rational residual/Gershgorin certificate that can use the existing theta intervals. A correct abstract certificate **does not** assert that the actual theta intervals pass it.

## Shared mathematical interface / obligation diagram

~~~text
 hypothetical off-line rho
          |
          +--> Jensen / Littlewood divisor reconstruction (exact, local/finite)
          |        |
          |        +--> exponential horizontal moment --local bound OPEN-->
          |             masking budget --> admissible negative Weil witness OPEN
          |
          +--> Cayley signed quartet --> confluent/finite-jet signature
          |        |                         |
          |        +---- finite observability -+--> arithmetic trace/tail OPEN
          |
          +--> Newman collision --> heat-flow coefficients --> Desnanot/Fisher
          |                                                  |
          |                                   positivity persistence OPEN
          |
          +--> xi spectral v_rho --> theta moments --> Hankel certificates
          |                                    |
          |                         dual rank17 / single rank18
          |                                    |
          |                         shifted rank18 Schur gap OPEN
          |
          +--> psi/theta oscillation (archived Lean receipts)
                      |
                      +--> Nicolas exact Abel tail
                                 |
                          local future-tail selection OPEN
~~~

No arrow here means that the target theorem follows from a single prior result without its displayed additional hypotheses. *Every final contradiction requires an analytic or arithmetic global bridge not yet sealed.*

## Publication and novelty boundaries

The five publication-sized strands are **not five established independent historical discoveries**. The possible products are (a) formal analytic number theory in Lean, (b) signed quartet/finite-jet bounds, (c) single-radius Jensen tomography, (d) dynamic determinant homotopies, (e) fast Dirichlet-L computation. Classical ingredients, the underlying RH criteria, and prior art must be distinguished from the exact new compositions and certificates. The [October manuscript index](../../manuscripts/2026-10-27/README.md) already has four draft papers, including the integrative one. No extra paper is silently declared peer-reviewed or complete.


## Second-pass expansion — full cross-epoch integration, stronger inequality, proof-identity protection

The [second-pass theorem map](CROSS-EPOCH-THEOREM-MAP.md) explicitly restores the **Epoch 31–44 mathematical chain**, including the epoch 34 positive Toeplitz cone and prime-tail bound, adaptive dominant-zero selection, Blaschke competitor separation, Fejér–Riesz rank-one reduction, PTS, the Xi heat-moment hierarchy and negative controls. These are not substitutes for one another; the September mathematical atlas and formal October results retain their original proof grades.

The [Nicolas note](NICOLAS-ABEL-TAIL.md) now strengthens the local correction to the **globally valid second-order sharp envelope**
\[
0\le D(x)\le \frac{E(x)^2}{2x^2\log x}
\left(1+\frac1{\log x}\right),\qquad x\ge e,\ E(x)\ge0.
\]
The selected future-tail inequality uses this tighter threshold, rather than the earlier coarser \(E^2/(x^2\log x)\). The identity proof is analytic; the new selection theorem from \(\neg RH\) is **still unproved**.

The [formal-identity gate](proof_identity_gate.py) adds fail-closed research-graph checks with an adversarial weaker-\`Lean_goal\` / stronger-English-label case. The graph has **29** source-linked obligations and **zero newly claimed attested Lean goals**. A true formal theorem receipt must come from a separately trusted, pinned elaboration+kernel service, not a JSON status mutation. [Independent specialist routing](SPECIALIST-OUTREACH.md) and the [second-pass contact coverage audit](CONTACT-COVERAGE-AUDIT.md) maps theorem-specific referee packets to verified official contacts and publication channels. The [Schur checker](schur_interval_certificate.py) now also rejects ambiguous sign intervals, inadequate Gershgorin bounds and singular rational preconditioners in its test suite.

## Final pre-human-contact freeze and referee entrypoint

- [**Full source and mathematical estate audit**](PRE-HUMAN-ESTATE-FREEZE.md): direct 12,869-blob/5,525-Lean/747-Markdown source census, ten major research fronts, six reviewed historical named Lean receipts, negative controls, real MG2 lexical-graph semantics and the specific global RH gates.
- [**Technical referee abstract**](REFEREE-TECHNICAL-ABSTRACT.md): ten independently examinable theorem/certificate statements and exact evidence levels, designed for one small specialist packet at a time.
- [**Expanded specialist roster**](CONTACT-COVERAGE-AUDIT.md): includes direct 2026 Johnston–Trudgian Landau/Pintz comparison, Hiary's computational number theory and the Griffin/Ono/Rolen/Thorner xi-Jensen antecedents.
- [**Human-source link checker**](check_research_links.py): validates local relative links and paths against the Git checkout; does not certify external URLs or proof validity.

**No external outreach has been sent or publication authorized by this internal review. Both mathematical PRs remain separately open.**

## Deterministic build / acceptance

The [machine-readable obligations](OBLIGATIONS.json) contain statuses and source paths. For each candidate new theorem: (1) state all binders/hypotheses, (2) supply source proof or exact certificate, (3) require independent negative controls, (4) compile fresh in pinned Lean/Mathlib before recording a Lean seal, (5) keep failed/inconclusive and conditional results intact. The checker in the theta PR and the classical Lean receipts are preserved by reference; no historic source has been overwritten here.

*This is a new, discoverable research integration of the original mathematics, not a replacement for the earlier proofs.*
