import Mathlib

theorem mg_w_fejer_identity_d7483a4177  : ∀ t : ℝ, 1 - Real.cos t ^ 2 = Real.sin t ^ 2 := by
  (expose_names; exact Eq.symm (Real.sin_sq t))
