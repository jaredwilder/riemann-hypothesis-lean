import Mathlib

set_option autoImplicit false

theorem msl_rh_unfolding_reverses_decay_167 (d : ℝ) (hd : 0 < d) (t1 t2 : ℝ) (h1 : Real.exp 1 < t1) (hlt : t1 < t2) : d * Real.log t1 < d * Real.log t2 := by
  have ht1 : 0 < t1 := lt_trans (Real.exp_pos 1) h1
  have := Real.log_lt_log ht1 hlt
  exact (mul_lt_mul_left hd).mpr this
