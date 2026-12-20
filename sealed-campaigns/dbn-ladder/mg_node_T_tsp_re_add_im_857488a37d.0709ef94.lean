import Mathlib

theorem mg_node_T_tsp_re_add_im_857488a37d (z : ℂ) : z = (z.re:ℂ) + (z.im:ℂ) * Complex.I := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((norm_num [dbPhi, dbH]); done) | ((simp [dbPhi, dbH]); done) | ((simp only [dbPhi, dbH]; decide); done) | ((intros; positivity); done))
