import Mathlib

theorem mg_node_T_weil_fejer_identity_b2d226d315 (t : ℝ) : 1 - Real.cos t ^ 2 = Real.sin t ^ 2 := by
  exact Eq.symm (Real.sin_sq t)
