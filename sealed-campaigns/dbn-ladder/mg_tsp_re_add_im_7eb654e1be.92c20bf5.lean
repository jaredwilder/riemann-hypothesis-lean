import Mathlib

theorem mg_tsp_re_add_im_7eb654e1be (z : ℂ) : z = (z.re:ℂ) + (z.im:ℂ) * Complex.I := by
  exact Eq.symm (Complex.re_add_im z)
