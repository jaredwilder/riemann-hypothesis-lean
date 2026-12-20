import Mathlib

set_option autoImplicit false

theorem msl_rh_interior_zero_log_factor_is_positive_224b {R : ℝ} {c w : ℂ} (hR : 0 < R) (hw : w ∈ Metric.ball c R) (hwc : w ≠ c) : 0 < Real.log (R * ‖c - w‖⁻¹) := by
  have h0 : 0 < ‖c - w‖ := by
    rw [norm_pos_iff]
    exact sub_ne_zero_of_ne (Ne.symm hwc)
  have hlt : ‖c - w‖ < R := by
    rw [norm_sub_rev]
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  refine Real.log_pos ?_
  rw [lt_mul_inv_iff₀ h0]
  simpa using hlt
