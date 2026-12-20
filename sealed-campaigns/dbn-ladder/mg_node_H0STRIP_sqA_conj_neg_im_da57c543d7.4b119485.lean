import Mathlib

theorem mg_node_H0STRIP_sqA_conj_neg_im_da57c543d7 (z : ℂ) : (starRingEnd ℂ (-z)).im ^ 2 = z.im ^ 2 := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((norm_num [dbPhi, dbH]); done) | ((simp [dbPhi, dbH]); done) | ((simp only [dbPhi, dbH]; decide); done) | ((intros; positivity); done))
