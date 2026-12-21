# RH-L09 — 508-point rational certificate compression

**Research:** Jared Wilder · **Deep-dive audit:** 2026-10-27 · **PRIVATE**.

This extends `RH-L09-INDEPENDENT-CERT4-AUDIT.md`. GitHub HEAD examined: `605085abe407872a8ad56b6f0cc396a27c99d4f3` (2026-10-27 13:31:37 UTC). The GitHub L09 full-source SHA-256 manifest agrees with the extracted ZIP **412/412**, zero mismatches.

## Result

The same 136 generated `CERT4` boxes, 36 consecutive bands, and full `[1/2,1]×[0,14]` exact geometric coverage are checked with only **508** rational point certificates. Compared with the first uniform 11×11 grid's 16,456 point certificates, this is a **32.39× reduction (96.91% fewer)**. This is the best of the grid layouts *tested*, not a claim of theoretical global optimality.

The `certify_rc_grid.py` checker now accepts:

```
python certify_rc_grid.py path/to/fabric adaptive
```

Its core result, evaluated with Python `fractions.Fraction` at all acceptance tests:

```
GRID_MODE ADAPTIVE TOTAL_GRID_POINTS 508
RESULT 136 FAIL []
WORST [(0.00327093, 4, 3), (0.004938613, 4, 4), ...]
CACHE rho ... misses=252
CACHE trig ... misses=333
```

The minimum verified projection margin is a **strictly positive rational**, displayed approximately as `0.00327093` for `(4,3)`. Positive means the entire rectangle's interpolation lower bound exceeds its required projection threshold `ell`.

### Allocation of certificate points

| Grid format | Number of boxes | Points per box | Total points |
|---|---:|---:|---:|
| One center point | 85 | 1 | 85 |
| 2×3 | 21 | 6 | 126 |
| 3×3 | 13 | 9 | 117 |
| 3×5 | 2 | 15 | 30 |
| 4×4 | 3 | 16 | 48 |
| 3×4 | 1 | 12 | 12 |
| 2×4 | 2 | 8 | 16 |
| 5×2 | 4 | 10 | 40 |
| 4×2 | 2 | 8 | 16 |
| 3×2 | 3 | 6 | 18 |
| **Total** | **136** | — | **508** |

The embedded `ADAPTIVE_SHAPES` dictionary names the 51 rectangles requiring a grid; every unlisted rectangle uses one center point. In particular, **all 41 boxes covering heights 13.9–14 use just one center point**. The derivative inequality certifies every non-sampled point in those rectangles.

### Mathematically valid interpolation

For the finite analytic function

```
F_M(s) = (s-1) * sum_(n=1)^M n^(-s)
       + (M+1)^(-s) * [M+1+(s-1)/2+s(s-1)/(12*(M+1))],
```

and a unit-or-shorter direction `(alpha,beta)`, let `P(s)=alpha*Re(F_M(s))+beta*Im(F_M(s))`. For a rectangle `[a,b]×[t0,t1]` with an `(nx+1)×(ny+1)` grid,

```
delta = sqrt((b-a)^2/nx^2 + (t1-t0)^2/ny^2)/2.
```

When `nx=ny=0`, this means **one center point** with `delta=sqrt((b-a)^2+(t1-t0)^2)/2`. Any point in the rectangle lies within `delta` of a sampled point.

With `n=M+1`, `S=b+t1`, and `V=1-a+t1`, differentiate `F_M` and bound its complex derivative with

```
L = sum_(k=1)^M k^(-a) * (1+V*log k)
  + n^(-a) * [1/2+(2*S+1)/(12*n)
               + log n*(n+V/2+S*V/(12*n))].
```

The checker encloses all instances of `n^(-a)` and `log n` *from above with exact rationals*. It also encloses `delta` from above by integer square-root comparison. By the fundamental theorem of calculus along a segment and `alpha^2+beta^2≤1`, the projection is `L`-Lipschitz on the rectangle. Therefore

```
P(s) >= min(sampled projection lower bounds) - L*delta > ell.
```

Every numerical operation used to accept or reject those bounds uses exact rational arithmetic. The integer angle-period reduction for sine/cosine now also uses exact rational `pi` enclosures (rather than a floating-point preliminary guess). Final printed decimal margins are for display only.

### The other half of each CERT4

`analyze_rc_candidates.py` separately verifies the fourth-order Euler–Maclaurin remainder inequality with a monotone rational upper bound over the **entire** rectangle: **136/136 strict pass**, worst normalized upper ratio approximately **0.966664028**. `check_rc_geometry.py` verifies the union and all band joins with rational endpoints: **0 gaps**.

The resulting custom mathematical checker establishes the requested inequalities under the documented elementary analytic estimates. This is **not yet an independent Lean kernel compilation**. The private repository's `rc_glue_14` currently has 36 unprovided band hypotheses, and no external write to GitHub was made in this audit. RH remains open.

## Next machine-executable Lean integration

1. Implement one general `projection_grid_interpolate` lemma and the above `F_M` derivative bound in Lean/Mathlib.
2. Verify the `508` rational point enclosures as independent small Lean modules; share the five log constants, angle enclosures and 252 power / 333 trig subcomputations as a proof DAG rather than duplicating them.
3. Reuse the existing monotone EM4 remainder lemma for all 136 boxes.
4. Produce 36 unconditional band theorems from the disjunction of verified rectangular covers, then apply `rc_glue_14`.
5. Cold-build, `#print axioms`, freeze source SHA-256 and checker logs, and keep source-level acceptance distinct from successful independent compilation.
