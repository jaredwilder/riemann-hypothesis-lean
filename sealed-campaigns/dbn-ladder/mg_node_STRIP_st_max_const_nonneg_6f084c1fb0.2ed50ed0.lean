import Mathlib

theorem mg_node_STRIP_st_max_const_nonneg_6f084c1fb0  : (0:ℝ) ≤ max 0 (1 - 2 * (1:ℝ)) := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((norm_num [dbPhi, dbH]); done) | ((simp [dbPhi, dbH]); done) | ((simp only [dbPhi, dbH]; decide); done) | ((intros; positivity); done))
