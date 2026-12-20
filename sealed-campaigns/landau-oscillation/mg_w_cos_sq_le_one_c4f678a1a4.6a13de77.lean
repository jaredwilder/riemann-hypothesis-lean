import Mathlib

theorem mg_w_cos_sq_le_one_c4f678a1a4  : ∀ t : ℝ, Real.cos t ^ 2 ≤ 1 := by
  (expose_names; exact Real.cos_sq_le_one t)
