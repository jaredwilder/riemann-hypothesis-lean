# RH-L10 — Source-bank and mathematical-checker replay receipt

**Research owner:** Jared Wilder · **Replay:** 2026-10-27 · **PRIVATE**

This receipt records a fresh replay against an independently extracted 205-file portable handoff. All three Python checks use the standard library and exit `0`. The source files below were unmodified from the 05:57 UTC research export; an external Lean/Mathlib compilation has **not** been performed during this replay.

## Identity and source integrity

- Original uploaded research export SHA-256: `a302ba1e577278941f39c2db04c8cae698f3c1ec52debc286c53ecbb533b46cc`.
- Original GitHub manifest `ALL-ARCHIVED-CLEAN-SOURCES.sha256`: 412/412 exact-match files in uploaded export, no mismatch.
- Compact bank inventory: 200 `.lean` source files + 3 `.py` checker files + 2 audit `.md` narratives.
- `sha256sum --check SOURCE-BANK.sha256` against the 200 banked Lean sources: **200 `OK`, exit 0**.

## Replayed computations

```text
$ python certify_rc_grid.py PATH_TO_BANK adaptive
CHECKED 20 worst margin 0.014595
CHECKED 40 worst margin 0.014595
CHECKED 60 worst margin 0.004939
CHECKED 80 worst margin 0.003271
CHECKED 100 worst margin 0.003271
CHECKED 120 worst margin 0.003271
GRID_MODE ADAPTIVE TOTAL_GRID_POINTS 508
RESULT 136 FAIL []
WORST [(0.00327093, 4, 3), (0.004938613, 4, 4), (0.005329532, 18, 0), ...]
CACHE rho CacheInfo(hits=2349, misses=252, maxsize=None, currsize=252)
CACHE trig CacheInfo(hits=1623, misses=333, maxsize=None, currsize=333)

$ python analyze_rc_candidates.py PATH_TO_BANK
PARSED 136
EXACT_RATIONAL_UNIT_DIRECTION_FAIL []
EXACT_RATIONAL_INTERVAL_FAIL []
EXACT_RATIONAL_REMAINDER_BOUND_FAIL []

$ python check_rc_geometry.py PATH_TO_BANK
BANDS 36 BOXES 136
COVERAGE_ERRORS [] COUNT 0
```

The checker's acceptance inequalities use exact `Fraction` arithmetic. A floating printed `WORST` value is a rendering of an exact rational margin. The analytic Lipschitz derivative inequality and trigonometric enclosure routines are implemented in the source and documented in the two included audits.

## Precise grade

**I: Independently executed exact arithmetic certificate checks of 136 projection and remainder inequalities, including continuum interpolation, plus geometric coverage.** This does not automatically promote the generated `CLEAN` Lean labels to newly cold-compiled Lean proofs, discharge the 36 band hypotheses in `rc_glue14.CLEAN.lean`, or establish RH at arbitrary height.

Next verifier: cold compile pinned Mathlib, import the adaptive finite witnesses as proof terms, compose unconditional band theorems, and record a fresh kernel receipt and axiom audit.
