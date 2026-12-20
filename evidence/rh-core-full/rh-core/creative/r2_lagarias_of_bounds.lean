import Mathlib
-- 1793147452
theorem r2_lagarias_of_bounds (σn H L : ℝ) (h : σn ≤ H + L) (hL : L ≤ Real.exp H * Real.log H) :
    σn ≤ H + Real.exp H * Real.log H := by
  linarith
#print axioms r2_lagarias_of_bounds
