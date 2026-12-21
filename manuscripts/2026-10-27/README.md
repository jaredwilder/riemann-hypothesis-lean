# Riemann research manuscripts — 27 October 2026

**Author:** Jared Wilder  
**Status:** unpublished research drafts; private vault record  
**Scope:** three focused manuscripts and one integrative mathematical research paper. **None claims to prove RH.**  
**Priority:** unverified; no claims of endorsement or peer review.

The first three papers extract self-contained propositions from the RH research archive. Each states its hypotheses, proves its finite or local mathematical assertions, separates conditional Riemann applications from unconditional functional identities, and names what remains unproved.

| Paper | Mathematical contribution | Precisely excluded claim |
|---|---|---|
| [01 — Heat-flow collisions and Schur/Hausdorff conditioning](01-newman-collision-conditioning.md) | Hermite collision scale; paired Schur phase budget; conditional inverse-square-root witness barrier; unique-site cubic ridge and fifth-order resonance; multi-site weighted minimax | No negative witness shown; no positive Newman constant asserted |
| [02 — Arithmetic singular-inner Hardy filters](02-arithmetic-hardy-separation.md) | Singular-inner prime semigroup; exact Gram matrix; quantitative growing-prime projection separation; finite prime-plus-archimedean null channel; prime shifts in time | No simultaneous control of every zero-side contribution; no RH conclusion |
| [03 — Finite-information obstructions](03-finite-information-obstructions.md) | Exact Stieltjes finite-difference falsifier; all-order fixed-base masking; finite value reconstruction and finite sign no-go; Schur distortion; smooth positive heat-kernel collision counterexample | Generic counterexamples are not zeta counterexamples |
| [04 — Zero geometry, spectral observability, and exact certification](04-unified-observability-and-certification.md) | Twelve source-traceable propositions joining fixed-radius Jensen tomography, density concentration, Littlewood-to-Weil masking, confluent quartet spectra, Euler-side Löwner matrices, arithmetic Hardy filters, Newman collision laws, Desnanot Fisher information, Schur angular positivity, and exact-rational/Lean evidence | No all-height zero-free theorem or RH proof; composed Lean closure still outstanding |

## Reading order

Read **04 first** for the coherent mathematical map, exact propositions, proof-status distinctions, literature pointers, and specific missing global interfaces. Then read **01** for conditional heat-flow geometry; **02** for the arithmetic/Hilbert-space route; and **03** for finite-information counterexamples.

## Evidence grades

- **Exact algebra / finite-dimensional proof:** These are proved in manuscript text and do not depend on RH, such as the Hardy Gram matrix, Gram projection estimate, finite-prime nullspace, Schur tableau inequality, moment inversion, masking and Gaussian-mixture counterexample.
- **Conditional local analytic proof:** The heat-collision statements require local real entire analyticity and the backward heat PDE, plus precise finite collision hypotheses.
- **Conditional global Riemann application:** Requires published positive-time global zero results and canonical-product/Schur convergence assumptions. Those inputs are named; they are not independently reproved here.
- **Independent kernel verification:** Not performed for these newly assembled papers. Existing Lean files and archival checker receipts are specifically distinguished from independent new compilation; the separate RH-L11 rational certificate does not by itself constitute Lean closure.

## Referee and release checklist

1. Verify the coefficient Toeplitz-minor convention against the specific generating-function normalization and check all $a_0$ powers.
2. Re-check the infinite-variable Schur limit and strict positivity argument, including the available real-atom subsum.
3. Re-check the cubic coefficient, zero-product logarithmic derivative, and fifth-order remainder uniformly in the joint $(M,\delta)$ regime.
4. Check the Hardy projection estimate for a growing polylogarithmic prime-power sector; do not confuse it with a statement about the full explicit formula.
5. Verify normal convergence of the folded-zero resolvent and precise xi logarithmic-derivative normalization.
6. Do an external mathematical-priority search for the *exact* combined statements. Classical ingredients already appear in the cited literature.
7. Submit only after a qualified referee has checked the stated theorems. The manuscripts are **not** described as peer reviewed.

## Reproducible rendering

The committed Markdown sources use GitHub-compatible mathematical notation. For a local typeset PDF using Pandoc and XeLaTeX:

    pandoc 01-newman-collision-conditioning.md -f markdown+tex_math_dollars --pdf-engine=xelatex -V geometry:margin=1in -V fontsize=11pt -o 01-newman-collision-conditioning.pdf

Use analogous commands for files 02, 03, and 04. The status of PDF rendering for paper 04 has not been checked.

All three PDF rendering commands completed successfully in the authoring workspace on 27 October 2026. This is a typesetting check, not a proof check.

## Research-source index

The source-vault filenames are linked beside individual propositions in paper 04 and at the end of the focused papers. The archival mathematical atlas at repository root, **RH-GOLD-UNIFIED-MATHEMATICS-2026-10-27.md**, and the 210-workstream novelty ledger provide wider context without merging unrelated proof levels.

This repository should remain private unless Jared explicitly chooses a release.



## 2 November continuation — the same mathematics, new connections

The [November /KBK integration](../../research-updates/2026-11-02/README.md) cross-links all four existing October manuscripts with the September theorem sources and the later October–November analytic and Xi/theta results. It does **not** replace these four documents or retroactively upgrade their evidence grades. New focused derivations: [Nicolas Abel tail](../../research-updates/2026-11-02/NICOLAS-ABEL-TAIL.md) and [rank-18 Hankel Schur certificate](../../research-updates/2026-11-02/HANKEL-SCHUR-OBLIGATION.md). The [obligations ledger](../../research-updates/2026-11-02/OBLIGATIONS.json) records the remaining global mathematical interfaces.
