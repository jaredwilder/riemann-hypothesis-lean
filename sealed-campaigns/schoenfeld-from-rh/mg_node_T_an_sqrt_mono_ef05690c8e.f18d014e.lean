import Mathlib

theorem mg_node_T_an_sqrt_mono_ef05690c8e (x y : ℝ) (hxy : x ≤ y) : Real.sqrt x ≤ Real.sqrt y := by
  exact Real.sqrt_le_sqrt hxy
