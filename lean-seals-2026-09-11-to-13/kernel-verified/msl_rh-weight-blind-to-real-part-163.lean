import Mathlib

set_option autoImplicit false

theorem msl_rh_weight_blind_to_real_part_163 (w : ℂ → ℝ) (hw : ∀ z z' : ℂ, z.im = z'.im → w z = w z') (a b : ℂ) (hab : a.im = b.im) : w a = w b := by
  exact hw a b hab
