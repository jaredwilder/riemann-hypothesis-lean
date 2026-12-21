# /IMPOSSIBLE ladder: exact 25-node order-26 proof-repair experiment

**Target:** shifted 18 × 18 Stieltjes Hankel positivity for the Riemann Xi theta kernel. **The target is not declared closed until `merge_rank18.py` returns `shifted18_certified: true`.** Independent CI replay of the previous rank-18 *unshifted* theorem has passed; the shifted target remains the open obligation at the starting state.

## New analytic proof technology

`theta_certificate_25node_low9.py` derives the 25 equally spaced closed Newton–Cotes weights exactly and verifies degree-25 polynomial integration. It proves the order-26 Peano kernel has one sign using exact rational Bernstein subdivision over each interval. That yields a rigorous `max |f^(26)|` error bound. `theta25_fast_driver.py` additionally uses a rational **outward-rounded exponential Taylor series**, with a geometric majorant for the omitted positive series tail (no float in proof decisions). This is a distinct mathematical certificate rule, not a heuristic prediction.

The refinement recomputes only `I_0,...,I_16` instead of all 37 moments; it preserves all archived rank-17 and rank-18 moment enclosures. The `x=4.1` and seventh-theta-term analytic corrections are reapplied and checked exactly. `merge_rank18.py` intersects independently valid intervals (aborting if any disjoint), certifies the original 18 × 18 matrices with integer/fraction interval LDL, and rejects corrupted inputs. Source files include an unmodified frozen baseline and auditable negative control.

## Run

```bash
python3 -m unittest -v test_quadrature25.py
python3 run_ladder18.py --cells 3700 --workers 2
cat rank18_25node_intersected.json.receipt.json
```

A 1,200-panel pilot verified the new Peano rule and showed overlapping but **wider** moment enclosures, so it does *not* close shifted rank 18. The 3,700-panel attempt is a falsifiable experiment, not a pre-announced theorem. On severely restricted CPU environments, >2,400 panels may time out; use a sufficient runner or invoke smaller pilot first. CI may pass as a computation when the mathematical target remains `INCONCLUSIVE`—read the receipt.

## Epistemic scope

- Previously certified: 17 × 17 both shifts; 18 × 18 unshifted (GitHub cold replay passed).
- New proof: exact validity of the 25-node order-26 quadrature error rule.
- Rank-18 shifted: open until a run yields rational positive pivots for all 18 leading principal minors.
- RH, Lean kernel proof, autonomous MathLM proof discovery: none claimed.
