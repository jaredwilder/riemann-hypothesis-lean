import Mathlib

theorem mg_node_T_rpow_mono_base_2ad781932b (x y θ : ℝ) (hθ : 0 ≤ θ) (hx : 0 ≤ x) (hxy : x ≤ y) : x ^ θ ≤ y ^ θ := by
  exact Real.rpow_le_rpow hx hxy hθ
