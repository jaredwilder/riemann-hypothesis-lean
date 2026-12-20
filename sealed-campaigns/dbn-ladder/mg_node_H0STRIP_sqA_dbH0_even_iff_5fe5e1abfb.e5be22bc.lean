import Mathlib

theorem mg_node_H0STRIP_sqA_dbH0_even_iff_5fe5e1abfb (z : ℂ) : dbH 0 (-z) = 0 ↔ dbH 0 z = 0 := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((norm_num [dbPhi, dbH]); done) | ((simp [dbPhi, dbH]); done) | ((simp only [dbPhi, dbH]; decide); done) | ((intros; positivity); done))
