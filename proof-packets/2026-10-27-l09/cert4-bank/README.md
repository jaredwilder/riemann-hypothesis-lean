# RH-L09 — Complete generated CERT4 source bank and independent audit

**Owner:** Jared Wilder · **Freeze:** 2026-10-27 05:57 UTC · **PRIVATE**

This directory preserves the generated Lean and Python *source* underlying the 36-band, 136-rectangle height-14 research candidate. It closes a provenance gap: the earlier canonical repository packet contained selected Lean statements and receipts but not the full box source tree. It is a **source bank**, not a new assertion that these 200 files were jointly compiled.

## Contents

| Item | Count | Provenance or function |
|---|---:|---|
| `rc_bx_*.lean` | 109 files | All 136 generated box theorem statements/candidates |
| `rc_bg_*.lean` | 36 files | Consecutive band candidates |
| `v1/rc_bx_*.CLEAN.lean` | 18 files | Archived composite sources with 53 CLEAN-labelled box declarations |
| `v1/rc_bg_*.CLEAN.lean` and `rc_bg_*.CLEAN.lean` | 35 files | Archived CLEAN-labelled band variants |
| `rc_glue14.CLEAN.lean` | 1 | Lean gluing candidate, currently **conditional on 36 band hypotheses** |
| `kk_low277.CLEAN.lean` | 1 | Archived low-height source bridge |
| **Lean sources total** | **200** | Bytes fingerprinted in `SOURCE-BANK.sha256` |
| `certify_rc_grid.py` | 1 | Rational interval, trig, power, derivative and adaptive grid checks |
| `analyze_rc_candidates.py` | 1 | Rational CERT4 direction, box and remainder checks |
| `check_rc_geometry.py` | 1 | Rational band/rectangle geometric union checks |
| Two RH-L09 audit `.md` files | 2 | Detailed mathematical derivations and result summaries |

The root-level atlas `RH-L10-MATHEMATICAL-ATLAS-2026-10-27.md` integrates this work with the Hardy, DVP, adaptive Cayley/Toeplitz, and Stieltjes/theta research routes.

## Reproduce with Python 3.11+

From this directory:

```bash
sha256sum -c SOURCE-BANK.sha256
python certify_rc_grid.py . adaptive
python certify_rc_grid.py .
python analyze_rc_candidates.py .
python check_rc_geometry.py .
```

The expected mathematical checker outputs are:

- adaptive `GRID_MODE ADAPTIVE TOTAL_GRID_POINTS 508`, `RESULT 136 FAIL []`;
- uniform `GRID_MODE UNIFORM TOTAL_GRID_POINTS 16456`, `RESULT 136 FAIL []` (format may vary with script version);
- all 136 exact rational unit-direction, interval and EM4 remainder checks pass;
- all 36 bands and 136 rectangles cover `[1/2,1] × [0,14]` with no rational-coordinate gaps.

The adaptive proof is not 508 isolated values masquerading as continuum coverage. It uses an explicit analytic derivative upper bound `L` and rectangular fill radius `δ`, checking `min(P(grid)) - L δ > ell` by exact fractions for every box. The maximum remainder fraction is about `0.966664028` of its threshold. Acceptance decisions are rational; displayed decimals are approximations.

### Subsequent RH-L11 mathematical compression (added after the L09 freeze)

Two further certificate methods are preserved additively:

```bash
python optimize_rc_center_grid.py . 12
python experiment_rc_taylor_centres.py .
```

The **231-point cell-centred grid** applies the same Lipschitz radius to a cell midpoint rather than a grid vertex. The **136-point second-order Taylor method** then needs only one center per rectangle and certifies a uniform strict margin `>2/5` using exact point, gradient and Hessian bounds. Its separate `RH-L11-ONE-CENTRE-MARGINS.tsv` provides all 136 outward-downward micro-unit margin floors. See the root `RH-L11-ONE-POINT-PER-BOX-2026-10-27.md`. Neither extension edits the archived Lean sources or the frozen L09 exact checker.

## Provenance and proof grades

- Source ZIP SHA-256: `a302ba1e577278941f39c2db04c8cae698f3c1ec52debc286c53ecbb533b46cc` (`session-export-28ead096-20261027-055733.zip`; `(1)` upload byte-identical).
- The existing repository `ALL-ARCHIVED-CLEAN-SOURCES.sha256` manifest matches **412/412** corresponding sources from that export exactly, but the comparison is a *checksum match*, not a Lean compilation.
- The exact rational checker was run independently against an extracted portable 205-file handoff and passed every advertised finite inequality and coverage test.
- A **new** pinned-Mathlib Lean cold build, unconditional 36-band gluing, and explicit axiom audit remain to be performed. Neither the independent checker nor `CLEAN` source labels substitute for that.
- The finite bounded-height nonvanishing assertion does not establish RH at arbitrary heights.

This bank intentionally preserves the generated artifacts, including candidates and conditional sources, **without editing their mathematical statements**. All refinements or corrections should be additive and accompanied by source hashes and fresh build receipts.
