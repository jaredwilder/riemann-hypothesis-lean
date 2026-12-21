# Riemann Hypothesis research in Lean 4: a zero-free region and five routes to RH

**Jared Wilder**

The Riemann Hypothesis says that every nontrivial zero of the zeta function lies on one vertical line. It controls how evenly the prime numbers are spread. This repository holds theorems about it that the Lean 4 kernel has checked, written so that other people can build on them.

The main results here date from 27 to 29 October 2026. On 20 November 2026, Levent Alpöge released a [Lean proof of the hypothesis itself](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/). The work here is separate from that proof and does not use it.

Every theorem in the tables below depends only on Lean's three standard axioms: `propext`, `Classical.choice` and `Quot.sound`. Each file imports only Mathlib, so you can check any one of them on its own.

## Main results

### The classical zero-free region, with no hypotheses

De la Vallée-Poussin proved in 1899 that zeta has no zeros in a thin region beside the line Re(s) = 1. That region is what gives the prime number theorem its classical error term. Here it is in Lean:

```lean
theorem zeta_zero_free_region :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 2 ≤ |t| → 1 - c / Real.log |t| < σ →
      riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0
```

Proof: [ZetaZeroFreeRegion_DVP.CLEAN.lean](proof-packets/2026-10-27-dvp/ZetaZeroFreeRegion_DVP.CLEAN.lean)

### Five routes to RH in one theorem

`RMA_rh_master` proves that any one of these five statements implies Mathlib's own `RiemannHypothesis`:

1. The prime-counting function ψ(x) never exceeds x by more than about √x.
2. ψ(x) never falls below x by more than about √x.
3. Chebyshev's function θ(x) never falls below x by more than about √x.
4. Nicolas' inequality holds for every x ≥ 3, and it would fail somewhere if RH were false.
5. Robin's inequality holds, and a stated product over primes would swing far enough if RH were false.

The same theorem says what the primes would do if RH were false: ψ(x) would stray from x, in both directions, by more than any constant times x^(1/2+ε), for some ε > 0.

Proof: [RM54a_rh_master.CLEAN.lean](proof-packets/2026-10-29-night/rh-reductions/RM54a_rh_master.CLEAN.lean)

### Exact certificates for the Xi function

RH would force an infinite family of matrices built from the Riemann Xi function to be positive. These computations check the first of them in exact rational arithmetic, with error bounds:

- **Size 17:** both 17 × 17 matrices are positive definite. [Certificate and replay](epoch46-theta-hankel-17x17)
- **Size 18:** the first of the two 18 × 18 matrices is positive definite. The second is undecided. [Certificate and replay](epoch47-theta-hankel-18x18)

These are Python computations that anyone can rerun. They have not been checked in Lean, and the error bounds behind them would benefit from an outside review.

## Theorems you can build on

| Result | What it says | Source |
|---|---|---|
| Mertens' first theorem | log N − 1 ≤ Σ Λ(d)/d ≤ log N + log 4 + 4 | [RM26](proof-packets/2026-10-29-night/mertens/RM26_mertens_first_sharp.CLEAN.lean) |
| Mertens' second constant | The constant in Σ 1/p = log log x + M + … exists | [RM47](proof-packets/2026-10-29-night/mertens/RM47_mertens2_constant.CLEAN.lean) |
| The same constant with a rate | An explicit speed of convergence and an interval containing M | [RM54a](proof-packets/2026-10-29-night/mertens/RM54a_mertens_two_constant.CLEAN.lean) |
| The Nicolas route | RH follows from Nicolas' inequality for every x ≥ 3, given that it fails somewhere if RH is false | [RM43](proof-packets/2026-10-29-night/rh-reductions/RM43_nicolas_split.CLEAN.lean) |
| Robin's inequality, converse step | For every c ≥ 20, a large enough swing in the prime product breaks Robin's bound | [RM40](proof-packets/2026-10-29-night/rh-reductions/RM40_part3_large_c.CLEAN.lean) |
| Zeta and Euler's constant | Pieces linking the Euler product to γ, including the logarithm of zeta as a Dirichlet series | [gamma-link](proof-packets/2026-10-29-night/gamma-link) |

## Written papers and notes

There are 44 candidate papers, on topics from zero-free regions to heat flow and prime-sum estimates. The [index](publication-ledger/publication-week-2026-11-24/PUBLICATION_INDEX.tsv) lists each one with its source file and what a referee should check. Four [manuscripts](manuscripts/2026-10-27) are the best place to start reading. These are drafts: they have not been refereed, and corrections are welcome.

## Where the work stands

Nothing here proves RH on its own. On the Nicolas route, the main missing step for the second input is named `MertensExcessSign` in [RM55c](proof-packets/2026-10-29-night/rh-reductions/RM55c_mertens_excess.CLEAN.lean). It needs Mertens' third theorem with the exact constant γ, and control of the error at well-chosen points. If you work on explicit prime estimates, that is the place to push.

## Finding your way around

| Folder | Contents |
|---|---|
| [`proof-packets/`](proof-packets) | The main results, grouped by night of work. Start here. |
| [`lean-seals-2026-09-11-to-13/`](lean-seals-2026-09-11-to-13) | Earlier theorems, sorted into `kernel-verified` and `not-verified` |
| [`manuscripts/`](manuscripts), `epoch…/` folders | Written proofs, notes, certificates and the scripts that check them |
| [`sealed-campaigns/`](sealed-campaigns) | The program's wider theorem bank |
| [`evidence/`](evidence) | Working files, including attempts that did not finish |

There are 5,525 Lean files in all, at the paths they have in the working repository. In `proof-packets`, a name ending in `.CLEAN.lean` marks a file recorded as accepted by the kernel, and the matching `.fire.log` is the saved Lean output. Some notes were written while this work was private and still say so.

## Credits

Jared Wilder directs the program. The proofs were written with AI agents and checked by Lean on top of Mathlib.

Contact: [github.com/jaredwilder](https://github.com/jaredwilder)
