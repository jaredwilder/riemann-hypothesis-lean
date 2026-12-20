import Mathlib

set_option autoImplicit false

theorem msl_rh_ns_defect_inertia_core_k22  : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c s : E), inner ℝ c s = 0 → s ≠ 0 → 2 * (inner ℝ c s) ^ 2 - 2 * (inner ℝ s s) ^ 2 < 0 := by
  intro E _ _ c s hcs hs
  rw [hcs]
  have h : 0 < inner ℝ s s := real_inner_self_pos.mpr hs
  nlinarith [sq_pos_of_pos h]
