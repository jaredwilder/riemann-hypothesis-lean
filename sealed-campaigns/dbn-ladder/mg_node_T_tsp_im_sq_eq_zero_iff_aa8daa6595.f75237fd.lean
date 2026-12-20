import Mathlib

theorem mg_node_T_tsp_im_sq_eq_zero_iff_aa8daa6595 (z : ℂ) : z.im ^ 2 = 0 ↔ z.im = 0 := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((norm_num [dbPhi, dbH]); done) | ((simp [dbPhi, dbH]); done) | ((simp only [dbPhi, dbH]; decide); done) | ((intros; positivity); done))
