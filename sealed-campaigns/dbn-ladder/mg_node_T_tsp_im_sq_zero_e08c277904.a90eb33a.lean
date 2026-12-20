import Mathlib

theorem mg_node_T_tsp_im_sq_zero_e08c277904 (z : ℂ) (h : z.im ^ 2 = 0) : z.im = 0 := by
  exact eq_zero_of_pow_eq_zero h
