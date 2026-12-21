# Lean seals from epochs 20–32 (September 11–13, 2026)

These are the small Lean theorems written during the last stretch of the RH campaign. The epoch ledgers in [`../epoch-ledgers-20-to-32/`](../epoch-ledgers-20-to-32/) refer to them by name.

**None of them proves or disproves the Riemann Hypothesis.** Most are the load-bearing steps inside an argument, or they pin down exactly why a line of attack fails. A few are statements about the real `riemannZeta` in Mathlib, and those are the ones worth reading first.

## Two folders, sorted by what the kernel said

| folder | count | meaning |
|---|---|---|
| `kernel-verified/` | 215 | The Lean kernel accepted the file. Only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`), no `sorry`. |
| `not-verified/` | 82 | Drafts that failed to compile, or were never run. Several have a later `b`/`c`/`d` version in `kernel-verified/` that fixed them. Kept so the corrections are visible. |

`receipts/` has one JSON per attempt (297 total), including the exact statement, the proof and the kernel's verdict.

## Worth reading first

These are all in `kernel-verified/` and are stated about Mathlib's actual `riemannZeta`, not a stand-in:

- **`rh-global-equivalence-205`**: RH holds if and only if, for every symmetric window of the critical strip, the squared distances of its zeros from the critical line add up to zero.
- **`rh-zeta-window-first-moment-unconditional-192`**: below any height T the zeros in the strip form a finite set, and their plain (unsquared) offsets from the line always sum to zero, whether or not RH is true. That's why the squared version above is the one that carries information.
- **`rh-one-positive-reading-kills-it-207`**: a single strictly positive value of that sum, at a single height, would refute RH.
- **`rh-quantitative-refutation-203b`** and **`rh-zeta-aggregate-bound-localises-zeros-199`**: the two directions made quantitative. A sum of at least ε forces a zero at distance at least √(ε/N) from the line, and a sum of at most ε keeps every zero within √ε of it.
- **`rh-refutation-criterion-219b`**: a Jensen-formula test. If the average of log|ξ| around a small circle just to the right of the critical line differs from its value at the centre, RH is false.

## The one `sorry`

`not-verified/msl_rh-zero-forces-a-positive-term-224.lean` has a `sorry` in the step saying that a zero has positive multiplicity. The repaired version, `rh-interior-zero-log-factor-is-positive-224b`, is in `kernel-verified/`.

Everything here needs Mathlib (tested on Lean 4 v4.31.0-rc1). Each file is a single theorem and can be checked on its own.
