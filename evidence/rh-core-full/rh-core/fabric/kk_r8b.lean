import Mathlib

theorem tlog2_le (t : ℝ) (h0 : 0 ≤ t) (h2 : t ≤ 6/5) : t * Real.log 2 ≤ 832/1000 := by
  have := Real.log_two_lt_d9
  nlinarith

theorem tlog2_nonneg (t : ℝ) (h0 : 0 ≤ t) : 0 ≤ t * Real.log 2 :=
  mul_nonneg h0 (Real.log_nonneg (by norm_num))

/-- R1: certified cosine floor for the n = 2 phase on 0 ≤ t ≤ 6/5. -/
theorem cos_tlog2_ge (t : ℝ) (h0 : 0 ≤ t) (h2 : t ≤ 6/5) : 65/100 ≤ Real.cos (t * Real.log 2) := by
  have hc := Real.one_sub_sq_div_two_le_cos (x := t * Real.log 2)
  have hu := tlog2_le t h0 h2
  have hn := tlog2_nonneg t h0
  nlinarith

/-- R1: certified sine ceiling for the n = 2 phase. -/
theorem sin_tlog2_le (t : ℝ) (h0 : 0 ≤ t) (h2 : t ≤ 6/5) : Real.sin (t * Real.log 2) ≤ 832/1000 :=
  (Real.sin_le (tlog2_nonneg t h0)).trans (tlog2_le t h0 h2)

#print axioms tlog2_le
#print axioms cos_tlog2_ge
#print axioms sin_tlog2_le
