import Mathlib

set_option autoImplicit false

theorem msl_rh_cost_finite_each_unbounded_all_119 (c : Real) (hc : 0 < c) (B : Real) : ∃ e : Real, 0 < e ∧ B < c / e^2 := by
  rcases exists_gt (max B 0) with ⟨M, hM⟩
  have hM0 : 0 < M := lt_of_le_of_lt (le_max_right B 0) hM
  refine ⟨Real.sqrt (c / M), Real.sqrt_pos.mpr (div_pos hc hM0), ?_⟩
  have h : Real.sqrt (c/M) ^ 2 = c / M := Real.sq_sqrt (le_of_lt (div_pos hc hM0))
  rw [h, div_div_eq_mul_div, div_div, mul_comm]
  field_simp
  exact lt_of_le_of_lt (le_max_left B 0) hM
