import Mathlib

set_option autoImplicit false

theorem msl_rh_unfolding_reverses_decay_167b (d : ℝ) (hd : 0 < d) (t1 t2 : ℝ) (ht1 : 0 < t1) (hlt : t1 < t2) : d * Real.log t1 < d * Real.log t2 := by
  have h := Real.log_lt_log ht1 hlt
  nlinarith [h, hd]
