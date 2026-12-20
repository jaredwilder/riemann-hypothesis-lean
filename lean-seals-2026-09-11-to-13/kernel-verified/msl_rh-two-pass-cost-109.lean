import Mathlib

set_option autoImplicit false

theorem msl_rh_two_pass_cost_109 (C U f : Real) (hC : 0 ≤ C) (hU : 0 < U) (hf : 0 ≤ f) (hlt : C + f * U < U) : f < 1 ∧ C < U := by
  constructor
  · nlinarith [hU, hC]
  · nlinarith [hU, hf, mul_nonneg hf (le_of_lt hU)]
