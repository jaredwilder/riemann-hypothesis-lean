import Mathlib

theorem r1_region_nonempty (t : ℝ) (ht : 2 ≤ t) :
    (1/2 : ℝ) < 1 - (1 / 353458 : ℝ) / Real.log t := by
  have hl : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht
  have h2 : (1/2 : ℝ) ≤ Real.log t := by
    have := Real.log_two_gt_d9
    linarith
  have hpos : 0 < Real.log t := by linarith
  have hc : (1 / 353458 : ℝ) / Real.log t ≤ 1 / 353458 * 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith
  norm_num at hc ⊢
  linarith
#print axioms r1_region_nonempty
