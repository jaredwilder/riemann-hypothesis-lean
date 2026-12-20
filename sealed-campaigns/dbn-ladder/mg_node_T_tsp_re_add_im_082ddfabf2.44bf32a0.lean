import Mathlib

theorem mg_node_T_tsp_re_add_im_082ddfabf2 (z : ℂ) : z = (z.re:ℂ) + (z.im:ℂ) * Complex.I := by
  exact Eq.symm (Complex.re_add_im z)
