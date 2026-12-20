import Mathlib

set_option autoImplicit false

theorem msl_rh_disc_weight_reads_the_line_208 (d u : ℝ) : |u| ≤ Real.sqrt (d^2 + u^2) ∧ (Real.sqrt (d^2 + u^2) = |u| ↔ d = 0) := by
  have habs : |u| = Real.sqrt (u^2) := (Real.sqrt_sq_eq_abs u).symm
  constructor
  · rw [habs]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [sq_nonneg d]
  · constructor
    · intro h
      rw [habs] at h
      have h2 : d^2 + u^2 = u^2 := by
        have hnn1 : (0:ℝ) ≤ d^2 + u^2 := by nlinarith [sq_nonneg d, sq_nonneg u]
        have hnn2 : (0:ℝ) ≤ u^2 := sq_nonneg u
        have := congrArg (fun x => x^2) h
        simpa [Real.sq_sqrt, hnn1, hnn2] using this
      nlinarith [sq_nonneg d]
    · intro h
      rw [h, habs]
      norm_num
