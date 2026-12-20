import Mathlib

theorem mg_node_T_sqT_im_sub_re_6ea5a19c92 (z : ℂ) : (z - (z.re : ℂ)).re = 0 := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; positivity); done))
