import Mathlib

theorem mg_node_T_bd_mul_inv_one_46b12a7237 (z : ℂ) (hz : z ≠ 0) : z * (1 / z) = 1 := by
  exact mul_one_div_cancel hz
