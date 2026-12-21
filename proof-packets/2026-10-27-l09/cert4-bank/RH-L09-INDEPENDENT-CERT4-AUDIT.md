# RH-L09: independent CERT4 box audit (2026-10-27)

Input: `session-export-28ead096-20261027-055733.zip` (the `(1)` upload is byte-identical), SHA-256 `a302ba1e577278941f39c2db04c8cae698f3c1ec52debc286c53ecbb533b46cc`.

**Purpose:** Recheck the *statements* of all generated `rc_bx_*.lean` CERT4 boxes independently of their archived Lean receipts. This is a custom exact-arithmetic mathematical checker, **not a Lean-kernel check** and **not a proof of RH**.

## Results

- 136 distinct `rcbox_<band>_<cell>` theorem candidates parsed; 36 height bands.
- 136/136 satisfy `alpha^2+beta^2 <= 1` and interval/order assumptions with exact rationals.
- 136/136 satisfy the entire rectangle's strict EM4 remainder bound using monotonic rational upper enclosures. Worst normalized upper bound: `0.966664028...` in box `(25,2)`, strictly below 1.
- 136/136 satisfy the entire rectangle's projection lower bound using **exact-rational point enclosures** on an 11 x 11 grid per box plus a **global analytic derivative bound**. Minimum rigorous margin over the prescribed threshold, after subtracting the Lipschitz interpolation allowance: `0.315029042...`, in box `(0,0)`. No negatives.
- Exact-rational union check: all 136 rectangles tile `[1/2,1] x [0,14]` with no uncovered strips; all 36 bands meet continuously.

### Core idea behind the projection result

With `n=M+1` and `s=sigma+i*t`, define the analytic finite approximation

```
F_M(s) = (s-1) * sum_{k=1}^M k^(-s)
       + n^(-s) * [n + (s-1)/2 + s*(s-1)/(12*n)]
P(s) = alpha*Re(F_M(s)) + beta*Im(F_M(s)).
```

This `P(s)` is exactly the projection in the `CERT4` definition. Each box supplies rational `alpha,beta,ell,a,b,t0,t1`. We verify `alpha^2 + beta^2 <= 1` exactly. For `s` in the box, `|s| <= b+t1`, `|s-1| <= 1-a+t1`, `|k^(-s)| <= 1`, and `log k < 2` since the generated boxes all have `M+1 <= 6`. Thus, by differentiating `F_M` termwise, `|F'_M(s)|` is bounded above by the exact rational

```
L = 1 + (M-1)*(1+2*(1-a+t1))
  + [1/2 + (2*(b+t1)+1)/(12*n)
     + 2*(n+(1-a+t1)/2 + (b+t1)*(1-a+t1)/(12*n))].
```

The nearest 11x11 grid point is at complex distance at most `sqrt((b-a)^2+(t1-t0)^2)/20`; the checker bounds that square root *from above using only integer arithmetic*. Therefore, for the entire rectangle,

```
P(s) >= min_grid(P) - L * delta,
```

and the checker verifies the right side exceeds `ell` by an exact positive rational in every box.

For grid-point enclosures, the checker uses:

1. Exact integer comparison to bound `k^(-sigma)` above and below by rational fractions.
2. Positive artanh-series and explicit geometric tail for `log k`.
3. Machin's pi identity with alternating arctan-series error bounds.
4. Range reduction followed by rational Taylor polynomials and explicit factorial remainder bounds for sine and cosine.
5. Outward rounding to rational grids and exact rational interval arithmetic throughout.

For the remainder inequality, every box's `K(s)/(518400*ell^2)` is enclosed by taking monotone endpoint bounds on the five quadratic factors and on `n^(-sigma-4)+n^(-sigma-3)/(sigma+3)`; fractional powers are rationally bounded using integer comparison, with *no* floating-point acceptance decision.

### What this establishes, and what it does not

The two mathematical inequalities underlying the 136 **proposed** CERT4 boxes now pass an independent, exact-rational continuum checker. Their rectangles also pass a complete exact coverage check. The source's established `zeta_ne_zero_projN4` theorem is intended to turn such inequalities into a bounded zero-free result. The outstanding software/formalization work is to **review this custom checker**, replay and integrate the 136 Lean proofs or port the shorter Lipschitz/grid strategy into Lean, and cold-build the final unconditional theorem. The existing `rc_glue_14.CLEAN.lean` is conditional on 36 band hypotheses; its CLEAN marker alone does not discharge them.

This finite-height statement is not the infinite Riemann Hypothesis; the first positive critical-line zero is above height 14.

## Reproduce

Extract the original `session-export-28ead096-20261027-055733.zip`, locating `workspace/scratchpad/fabric`. With Python 3.11+:

```
python certify_rc_grid.py path/to/fabric
python analyze_rc_candidates.py path/to/fabric
python check_rc_geometry.py path/to/fabric
```

All three use only the Python standard library.

Key console output from this run:

```
certify_rc_grid.py:
  RESULT 136 FAIL []
  WORST [(0.315029042, 0, 0), (0.328404981, 1, 2), ...]

analyze_rc_candidates.py:
  PARSED 136
  EXACT_RATIONAL_UNIT_DIRECTION_FAIL []
  EXACT_RATIONAL_INTERVAL_FAIL []
  EXACT_RATIONAL_REMAINDER_BOUND_FAIL []

check_rc_geometry.py:
  BANDS 36 BOXES 136
  COVERAGE_ERRORS [] COUNT 0
```

## Suggested Lean proof plan

1. Define `F_M` and prove the very coarse rational derivative upper bound with `log k < 2` (all relevant `k <= 6`).
2. Prove a generic grid interpolation theorem for a rectangular `CERT4` projection, reducing it to 121 rational/trigonometric point inequalities per box.
3. Port/fold the independently generated interval certificates into Lean, splitting boxes into small compiled modules. Avoid huge concatenated `Composed` builds.
4. Reuse the existing monotone remainder lemma, which the independent exact checker now verifies numerically with rational inequalities in all 136 cases.
5. Compose all 136 CERT4 proofs into 36 band lemmas, then supply those lemmas to `rc_glue_14`, and test a fresh pinned Mathlib/Lean cold build.

There is also a shorter height-13.1 proof candidate: CLEAN-labelled `zeta_ne_zero_low_277`, the three band-5 boxes `rcbox_5_1..3`, then the 25 band-6..26 boxes. The union overlaps at height 2.75--2.77 and covers the intended right half through height 13.1, contingent on Lean replay and composition.
