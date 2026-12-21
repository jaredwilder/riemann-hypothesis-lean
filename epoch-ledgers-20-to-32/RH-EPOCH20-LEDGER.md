# RH campaign, epoch 20 ledger (final)

MSL v2.1, absolute rounds 448-496. **TARGET_VERDICT: OPEN.** RH is not proved here.

## The sealed chain

Receipt `rh-epoch20-chain-036`, EMPTY axiom footprint:

    GammaRow -> GammaMono -> RiemannHyp

Two statements about ONE family of integrals suffice for RH. Neither is proved.

    G_j = int_pi^inf (log t - log pi)^j * (2 t^(5/4) - 3 t^(1/4)) * e^(-t) dt
    g_k = G_(2k) / (2k)!

`GammaRow`: for all k>=1, (k+1) g_(k-1) g_(k+1) <= k g_k^2.
`GammaMono`: the lattice margin grows with the determinant order.

## What the epoch actually closed

**GammaRow reduces to its FIRST RUNG plus a monotonicity** (the clean margin rises
monotonically 0.1049 -> 0.4399 through rung 40, so rung 1 is the hardest).

**The first rung is a quadratic sign condition in one variable.** Chain, all
kernel-sealed:

| step | content | receipt |
|---|---|---|
| defect integrand | x^m y^m (y^2-x^2)^2 = cross terms - 2*central | `041` |
| factorial weight | f(2k+2) = (2k+2)(2k+1) f(2k) | `032` |
| bracket | k(2k+1)(2k+2) - (k+1)(2k)(2k-1) = 4k(k+1) | `040` |
| clean form | row <=> (2k-1) D_k <= 2 G_(2k)^2 | derived, bracket sealed |
| dispersion | G0 G4 <= 3 G2^2 <=> Var/E^2 <= 2 | `044` |
| quadratic | product form <=> 0 <= P(c) | `045` |

With  P(c) = (3B2^2 - B0B4)c^2 + (-6A2B2 + A0B4 + A4B0)c + (3A2^2 - A0A4),
A_j and B_j six convergent elementary integrals, and the theta function supplying c = 3.

Measured: P(c) > 0 exactly on (0.41493781550557, 17.792081538406); c = 3 sits inside.
P(3) = 4.4855796851329e-5, which is 70.0% of the largest term in its own sum.
Nine quadrature runs (3 precisions x 3 heights) agree to 22 digits; the analytic tail
beyond x=4 is below 3.22e-72. **Not proved**: nine runs of one method is not a
certified enclosure (BA119).

## The five links

1. **Laplace error bound** - SUPERSEDED by the first-rung reduction (no asymptotics left).
2. **Dominance of the first theta term at every order** - OPEN. Two bound attempts dead
   (entrywise INVALID at orders 4-5; condition-number valid but lossy by 1e34). The
   Desnanot-Jacobi recursion transmits the perturbation to 6+ figures; its scaling step
   is sealed (`037`). Needs the induction's base case and one-step monotonicity.
3. **GammaRow** - reduced to a certified enclosure of six integrals plus the rung-40
   monotonicity. The closest to finished of the five.
4. **GammaMono** - OPEN, no route. Six candidate carrying classes refuted.
5. **consecutive-minor positivity => RH** - cited since epoch 19. Supported: 42/42
   qualifying sequences gave full total positivity at minor sizes 2-3.

## Where the arithmetic enters

The bare doubly-exponential density at the theta decay constant gives dispersion
2.8522 and FAILS the threshold 2. The true theta term gives 1.7903 and passes. The
whole difference is the prefactor (2 pi e^x - 3), whose two constants come from the
second derivative of the Jacobi theta function. Superexponential decay alone is
necessary, not sufficient: 27 of 45 doubly-exponential parameter triples violate.

## Receipts: 30 accepted, 16 failed or refused

| id | status | axioms |
|---|---|---|
| rh-benchmark-shift-telescope-005 | KERNEL_FAILED | propext,sorryAx |
| rh-benchmark-shift-telescope-006 | KERNEL_CHECKED | Quot.sound,propext |
| rh-benchmark-telescope-001 | KERNEL_FAILED | (none) |
| rh-benchmark-telescope-core-002 | KERNEL_CHECKED | propext |
| rh-brascamp-lieb-kill-028 | KERNEL_FAILED | Quot.sound,propext,sorryAx |
| rh-brascamp-lieb-kill-029 | KERNEL_FAILED | Quot.sound,propext,sorryAx |
| rh-brascamp-lieb-kill-030 | KERNEL_CHECKED | Quot.sound,propext |
| rh-corner-condition-016 | KERNEL_CHECKED | Classical.choice,Quot.sound,propext |
| rh-criterion-reduction-034 | KERNEL_CHECKED | Quot.sound,propext |
| rh-desnanot-gate-converse-012 | KERNEL_CHECKED | Quot.sound,propext |
| rh-desnanot-perturbation-identity-037 | KERNEL_CHECKED | Quot.sound,propext |
| rh-desnanot-positivity-step-011 | KERNEL_CHECKED | Quot.sound,propext |
| rh-desnanot-rearrangement-009 | KERNEL_CHECKED | Quot.sound,propext |
| rh-determinant-does-not-imply-simplicity-003 | KERNEL_CHECKED | (none) |
| rh-dispersion-recasting-042 | KERNEL_FAILED | Classical.choice,Quot.sound,propext,sorryAx |
| rh-dispersion-recasting-043 | KERNEL_FAILED | Classical.choice,Quot.sound,propext,sorryAx |
| rh-dispersion-recasting-044 | KERNEL_CHECKED | Classical.choice,Quot.sound,propext |
| rh-epoch20-chain-036 | KERNEL_CHECKED | (none) |
| rh-first-rung-quadratic-045 | KERNEL_CHECKED | Classical.choice,Quot.sound,propext |
| rh-inductive-step-endpoints-023 | KERNEL_FAILED | propext,sorryAx |
| rh-inductive-step-endpoints-024 | KERNEL_FAILED | propext,sorryAx |
| rh-inductive-step-endpoints-025 | KERNEL_CHECKED | Quot.sound,propext |
| rh-link-three-bracket-038 | KERNEL_FAILED | sorryAx |
| rh-link-three-bracket-039 | KERNEL_FAILED | propext,sorryAx |
| rh-link-three-bracket-040 | KERNEL_CHECKED | propext |
| rh-multiplicative-telescope-010 | KERNEL_CHECKED | propext |
| rh-noncircular-route-and-conditionality-027 | KERNEL_CHECKED | (none) |
| rh-odds-bound-implies-criterion-017 | KERNEL_CHECKED | Quot.sound,propext |
| rh-order-one-normalization-identity-021 | KERNEL_FAILED | sorryAx |
| rh-order-one-normalization-identity-022 | KERNEL_CHECKED | Quot.sound,propext |
| rh-pointwise-coordinate-restates-001 | KERNEL_CHECKED | Classical.choice,Quot.sound,propext |
| rh-pts-chain-001 | KERNEL_CHECKED | Classical.choice,Quot.sound,propext |
| rh-remainder-common-factor-cancels-033 | KERNEL_CHECKED | Quot.sound,propext |
| rh-row-weight-normalization-031 | KERNEL_FAILED | Quot.sound,propext |
| rh-row-weight-normalization-032 | KERNEL_CHECKED | (none) |
| rh-scale-exponent-cancellation-018 | KERNEL_CHECKED | Quot.sound,propext |
| rh-sharpness-strict-and-monotone-019 | KERNEL_FAILED | Quot.sound,propext,sorryAx |
| rh-sharpness-strict-and-monotone-020 | KERNEL_CHECKED | Quot.sound,propext |
| rh-slack-to-odds-rearrangement-014 | KERNEL_FAILED | sorryAx |
| rh-slack-to-odds-rearrangement-015 | KERNEL_CHECKED | Classical.choice,Quot.sound,propext |
| rh-symmetrization-integrand-041 | KERNEL_CHECKED | Classical.choice,Quot.sound,propext |
| rh-transpose-reciprocal-core-008 | KERNEL_CHECKED | propext |
| rh-transpose-reciprocal-law-007 | NO_KERNEL_BACKEND | (none) |
| rh-two-obligations-independent-035 | KERNEL_CHECKED | (none) |
| rh-two-step-induction-013 | KERNEL_CHECKED | (none) |
| rh-zero-velocity-heat-form-004 | KERNEL_FAILED | (none) |

Five accepted receipts carry an EMPTY axiom footprint. No accepted receipt anywhere
carries a non-standard axiom.

## Routes killed, each by its own declared falsifier

- log-concavity as an entry to sub-Gaussianity (Laplace density has kurtosis 6)
- Brascamp-Lieb single-constant comparison (short by 2.310268, kernel-sealed in `030`)
- weighted-curvature comparison (recovers 15% of the 231% needed)
- the whole Poincare/Brascamp-Lieb family under every aggregation rule
- term-by-term proof over the theta series (term 2 has kurtosis 4.61)
- per-order peeling for monotonicity (ratio drifts 1.206 then 0.977, sign reverses)
- log-concavity as the carrying class (4709 violations in 1200 verified sequences)
- the order-one row as the carrying class (27 violations among 10 qualifying)
- the positive-measure construction (415 of 2185 violate)
- entrywise determinant perturbation bound (exceeded by the truth at orders 4,5)
- condition-number determinant bound (valid, lossy by up to 1e34)
- superexponential decay as sufficient (27 of 45 parameter triples violate)

## Self-retractions

RR19-RR34, sixteen, each of a claim this campaign had itself filed. Three probes were
declared VACUOUS rather than read as evidence. The kernel caught one arithmetic error
in the speaker's own state before it was banked (`028`/`029` -> `030`).

Notable: the 24-round narrative that GammaRow's margin 'tightens toward equality' was
retracted (RR33) once the exact margin identity showed the shrinkage was entirely a
normalization prefactor; in the natural coordinates the margin GROWS.
