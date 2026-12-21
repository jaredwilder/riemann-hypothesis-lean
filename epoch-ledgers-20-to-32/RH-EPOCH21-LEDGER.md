# RH campaign, epoch 21 ledger

MSL v2.1, absolute rounds 497-546. **TARGET_VERDICT: OPEN.** RH is not proved.

## What epoch 21 did

Epoch 20 left five links and a reduction. Epoch 21 attacked the computation side
and one link dissolved entirely.

### Certified, for the ACTUAL completed zeta coefficient sequence

Four rungs of the criterion's binding row, by exact rational interval arithmetic
with no library special functions, no quadrature algorithm, no peak location and
no shape hypothesis:

    k=1  [1.56335252e-03, 1.96426203e-03]
    k=2  [1.73415563e-03, 2.24619876e-03]
    k=3  [2.72502080e-03, 3.63976614e-03]
    k=4  [5.87924581e-03, 8.13406217e-03]

Machin pi (width 1.6e-42), Taylor exp with explicit remainders, theta series
truncated with a rational remainder bound, analytic truncation tail - ALL inside
the enclosures. Scripts and logs in `rh-first-rung/`.

### Link two removed

The 'dominance of the first theta term' link was an artifact of this campaign's own
decomposition. Enclosing the FULL kernel directly removes it. Five links -> four.

### The binding row, reduced six times

    lattice entry -> weighted Newton -> gamma race -> raw moment ratio
    -> threshold (2k+1)/(2k-1) -> monotonicity of I_2k+2/((2k+1)I_2k)
    -> VARIANCE COMPARISON

Terminal form: `d^2/dm^2 log I_m = Var(log u)` under the tilted measure, so

    row at shift k  <=>  Var_{m=2k}(log u) <= (1/4) psi'((m+1)/2)

the right side being the Gaussian's own value in closed form. Measured: theta below
Gaussian at every index, gap widening 7.7% -> 28.9%.

### The row's proof shape

HEAD k=1..4 certified. TAIL k>=5 by Brascamp-Lieb on the tilted measure, which
takes over at m=10 i.e. k=5 - exactly where the certification ends, and the two
boundaries were fixed independently three rounds apart.

**The tail hypothesis FAILED and was repaired.** The tilted density is log-CONVEX
for u < 0.000567 (curvature/u -> -0.0886 at the left end), so BL does not apply on
the whole support. The campaign retracted the tail coverage (RR40) and repaired it
by restriction: the log-convex region carries a tilted mass fraction of 1.2e-29 at
the join index and 8.6e-58 at m=20, and a log-concave density restricted to an
interval stays log-concave.

## Sixteen kernel-sealed results support this row

Every LOGICAL step is a proof term. Four numerical inputs remain: the head's
enclosure arithmetic, the curvature crossing's location, the light part's measure,
and the classical inequality's own bound.

## Receipts: 42 accepted, 23 failed or refused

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
| rh-factorwise-cell-bound-047 | KERNEL_CHECKED | Classical.choice,Quot.sound,propext |
| rh-finite-plus-tail-050 | KERNEL_CHECKED | Quot.sound,propext |
| rh-first-rung-quadratic-045 | KERNEL_CHECKED | Classical.choice,Quot.sound,propext |
| rh-head-meets-tail-063 | KERNEL_CHECKED | Quot.sound,propext |
| rh-inductive-step-endpoints-023 | KERNEL_FAILED | propext,sorryAx |
| rh-inductive-step-endpoints-024 | KERNEL_FAILED | propext,sorryAx |
| rh-inductive-step-endpoints-025 | KERNEL_CHECKED | Quot.sound,propext |
| rh-interval-rules-048 | KERNEL_CHECKED | Classical.choice,Quot.sound,propext |
| rh-link-three-bracket-038 | KERNEL_FAILED | sorryAx |
| rh-link-three-bracket-039 | KERNEL_FAILED | propext,sorryAx |
| rh-link-three-bracket-040 | KERNEL_CHECKED | propext |
| rh-log-concavity-terminal-059 | KERNEL_FAILED | Classical.choice,Quot.sound,propext,sorryAx |
| rh-log-concavity-terminal-060 | KERNEL_FAILED | Classical.choice,Quot.sound,propext,sorryAx |
| rh-log-concavity-terminal-061 | KERNEL_FAILED | Classical.choice,Quot.sound,propext,sorryAx |
| rh-log-concavity-terminal-062 | KERNEL_CHECKED | Classical.choice,Quot.sound,propext |
| rh-monotone-cell-bound-049 | KERNEL_CHECKED | Classical.choice,Quot.sound,propext |
| rh-multiplicative-telescope-010 | KERNEL_CHECKED | propext |
| rh-noncircular-route-and-conditionality-027 | KERNEL_CHECKED | (none) |
| rh-odds-bound-implies-criterion-017 | KERNEL_CHECKED | Quot.sound,propext |
| rh-order-one-normalization-identity-021 | KERNEL_FAILED | sorryAx |
| rh-order-one-normalization-identity-022 | KERNEL_CHECKED | Quot.sound,propext |
| rh-pointwise-coordinate-restates-001 | KERNEL_CHECKED | Classical.choice,Quot.sound,propext |
| rh-pts-chain-001 | KERNEL_CHECKED | Classical.choice,Quot.sound,propext |
| rh-remainder-common-factor-cancels-033 | KERNEL_CHECKED | Quot.sound,propext |
| rh-restriction-error-064 | KERNEL_CHECKED | Classical.choice,Quot.sound,propext |
| rh-row-as-monotonicity-052 | KERNEL_FAILED | Classical.choice,Quot.sound,propext,sorryAx |
| rh-row-as-monotonicity-053 | KERNEL_FAILED | Classical.choice,Quot.sound,propext,sorryAx |
| rh-row-as-monotonicity-054 | KERNEL_FAILED | Classical.choice,Quot.sound,propext,sorryAx |
| rh-row-as-monotonicity-055 | KERNEL_CHECKED | Classical.choice,Quot.sound,propext |
| rh-row-clean-form-logconcave-051 | KERNEL_CHECKED | Classical.choice,Quot.sound,propext |
| rh-row-monotone-chain-056 | KERNEL_FAILED | Classical.choice,Quot.sound,propext,sorryAx |
| rh-row-monotone-chain-057 | KERNEL_CHECKED | Classical.choice,Quot.sound,propext |
| rh-row-weight-normalization-031 | KERNEL_FAILED | Quot.sound,propext |
| rh-row-weight-normalization-032 | KERNEL_CHECKED | (none) |
| rh-scale-exponent-cancellation-018 | KERNEL_CHECKED | Quot.sound,propext |
| rh-sharpness-strict-and-monotone-019 | KERNEL_FAILED | Quot.sound,propext,sorryAx |
| rh-sharpness-strict-and-monotone-020 | KERNEL_CHECKED | Quot.sound,propext |
| rh-slack-to-odds-rearrangement-014 | KERNEL_FAILED | sorryAx |
| rh-slack-to-odds-rearrangement-015 | KERNEL_CHECKED | Classical.choice,Quot.sound,propext |
| rh-symmetrization-integrand-041 | KERNEL_CHECKED | Classical.choice,Quot.sound,propext |
| rh-tilt-reversal-058 | KERNEL_CHECKED | Classical.choice,Quot.sound,propext |
| rh-transpose-reciprocal-core-008 | KERNEL_CHECKED | propext |
| rh-transpose-reciprocal-law-007 | NO_KERNEL_BACKEND | (none) |
| rh-two-obligations-independent-035 | KERNEL_CHECKED | (none) |
| rh-two-step-induction-013 | KERNEL_CHECKED | (none) |
| rh-unimodality-logderiv-antitone-046 | KERNEL_CHECKED | Classical.choice,Quot.sound,propext |
| rh-zero-velocity-heat-form-004 | KERNEL_FAILED | (none) |

## Killed this epoch, each by a declared falsifier

- derivative-inflated step-sum enclosure (straddled zero)
- peak-based monotone bracket (declared peak cells did not contain the true peaks)
- absolute-value induction for the dominance link (amplification 21, margin passed at order 3)
- the y-coordinate reparametrization (every width 3-12x WORSE)
- the entrywise determinant perturbation bound (exceeded by the truth)
- the condition-number bound (valid, lossy by 1e34)
- log-concavity of the raw moment sequence (impossible: raw moments are log-CONVEX by Cauchy-Schwarz)
- the Gaussian normalization as 'bookkeeping' (its hypothesis fails at every index)
- the crude curvature domination (reduces to 4pi > 13; 4pi = 12.566)
- Brascamp-Lieb on the FULL support (density is log-convex at the left end)

## Retractions

RR35-RR40, six, each of a claim this campaign itself filed. Two certifications were
claimed and retracted within one round of being claimed.

## What is still missing

1. the four numerical inputs above, made rigorous
2. the ORDER axis - margin monotonicity in the determinant order. Measured rising
   toward 1 at every shift; no proof; six candidate carrying classes refuted.
3. consecutive-minor positivity => RH. Cited since epoch 19, never proved here.
4. the arithmetic is Python, not a proof object.

**RH is OPEN.** This epoch certified four rungs of one row and removed one of five
links. It did not close the target and does not claim to.
