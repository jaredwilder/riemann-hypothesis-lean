by
  have hx1 : 1 < x := by linarith [hx]
  exact mul_pos (by linarith [hx]) (Real.log_pos hx1)
