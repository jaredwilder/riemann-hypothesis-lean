import Mathlib

theorem mg_node_T_tsp_shift_im_9d75bd660f (z : ℂ) (c : ℝ) : (z + (c:ℂ)).im = z.im := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
