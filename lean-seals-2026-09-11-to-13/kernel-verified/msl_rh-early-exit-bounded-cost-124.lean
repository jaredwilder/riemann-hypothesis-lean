import Mathlib

set_option autoImplicit false

theorem msl_rh_early_exit_bounded_cost_124 (cost idx n B : Nat) (hidx : idx ≤ B) (hcost : cost = idx) : cost ≤ B := by
  subst hcost
  exact hidx
