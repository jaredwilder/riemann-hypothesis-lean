import Mathlib

theorem mg_tsp_real_scalar_im_d352a0e9cc (c : ℝ) (z : ℂ) : (((c:ℝ):ℂ) * z).im = c * z.im := by
  exact Complex.im_ofReal_mul c z
