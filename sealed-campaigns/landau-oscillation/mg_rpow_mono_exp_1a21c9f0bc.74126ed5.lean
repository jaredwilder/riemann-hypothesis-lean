import Mathlib

theorem mg_rpow_mono_exp_1a21c9f0bc (x θ θ' : ℝ) (hx : 1 ≤ x) (h : θ ≤ θ') : x ^ θ ≤ x ^ θ' := by
  exact Real.rpow_le_rpow_of_exponent_le hx h
