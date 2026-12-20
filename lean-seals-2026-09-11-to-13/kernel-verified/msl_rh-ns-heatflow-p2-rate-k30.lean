import Mathlib

set_option autoImplicit false

theorem msl_rh_ns_heatflow_p2_rate_k30  : ∀ (z1 z2 z3 : ℂ), z1 ≠ z2 → z1 ≠ z3 → z2 ≠ z3 → 2 * z1 * (2 / (z1 - z2) + 2 / (z1 - z3)) + 2 * z2 * (2 / (z2 - z1) + 2 / (z2 - z3)) + 2 * z3 * (2 / (z3 - z1) + 2 / (z3 - z2)) = 12 := by
  intro z1 z2 z3 h12 h13 h23
  have a := sub_ne_zero.mpr h12
  have b := sub_ne_zero.mpr h13
  have c := sub_ne_zero.mpr h23
  have a' := sub_ne_zero.mpr h12.symm
  have b' := sub_ne_zero.mpr h13.symm
  have c' := sub_ne_zero.mpr h23.symm
  field_simp
  ring
