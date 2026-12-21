# New kernel-checked results — 2026-10-28 (afternoon)

Every theorem below printed `depends on axioms: [propext, Classical.choice, Quot.sound]` in the Lean 4 kernel (Mathlib).
Proof files and raw kernel logs are under `evidence/rh-core-full/rh-core/fabric/`.

| theorem | what it says | file |
|---|---|---|
| `alch_zero_free_all_heights` | ζ(σ+it) ≠ 0 whenever 1 − (1/30000000)/log(\|t\|+2) < σ, for **every** real t (one explicit zero-free region covering all heights) | `AlchAllHeightsB.CLEAN.lean` |
| `alch_rh_verified_ten` | given the band [1/2,1]×[2,10] zero-free (proved: `BandGlueTen.CLEAN.lean`), no zero of ζ off the critical line with \|Im s\| ≤ 10 | `AlchRHOffline` |
| `alch_rh_iff_offline_above_ten` | RH ⇔ no off-line zero with \|Im s\| > 10 (same band hypothesis) | `AlchRHOffline` |
| `alch_core_upper_ten`, `alch_core_abs_ten`, `alch_rh_of_right_core`, `alch_rh_iff_right_core_with_low` | core-strip reductions used by the folds | `AlchRHUpper` |
| `alch_first_zero_of_signs` | if Ξ(14.13) < 0 < Ξ(14.14) then ζ has a zero on Re s = 1/2 with 14.13 < t < 14.14 (existence half of the first-zero certificate) | `AlchFirstZero.CLEAN.lean` |
| `zero_on_line_of_unique` | in a mirror-closed region (s ↦ 1 − s̄) holding at most one zero of ζ, every zero there lies on Re s = 1/2 (core of the per-zero certificate) | `ZeroOnLineCore.lean` |
| `band_glue_shard{a..e}` | glue shards for the zero-free band at heights 10–13.875 (5 of 7) | `GlueThirteen_{a..e}` |

## Measured, not yet in Lean
- Hardy Z(14.13) = −0.0037463, Z(14.14) = +0.0041856 (mpmath). Euler–Maclaurin order 2, N = 10, error 0.0013 at 1/2+14.13i < 0.0037 margin — the sign proof needs only that enclosure and the Riemann–Siegel phase to ≈1 rad.
- Jensen count on the disk centred 0.8+iγ₁, R = 1, r = 0.35: n ≤ 1.281 (so at most one zero) — the uniqueness input for `zero_on_line_of_unique`.

## Open (honest)
- RH itself: `RHWholeSmall.lean` holds exactly one intended `sorry` (the core). Nothing here proves RH.
- Heights 10–13.875: 65 tile files not yet kernel-judged; the fold at 13.875 is conditional until they pass.
- Sharper all-heights constant 1/353458 (`AlchAllHeightsMb.lean`) submitted, verdict pending.
