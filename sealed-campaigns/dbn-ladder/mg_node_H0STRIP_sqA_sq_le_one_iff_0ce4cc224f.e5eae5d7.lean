import Mathlib

theorem mg_node_H0STRIP_sqA_sq_le_one_iff_0ce4cc224f (t : ℝ) : t ^ 2 ≤ 1 ↔ |t| ≤ 1 := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((norm_num [dbPhi, dbH]); done) | ((simp [dbPhi, dbH]); done) | ((simp only [dbPhi, dbH]; decide); done) | ((intros; nlinarith [sq_nonneg t, sq_nonneg (t - 1), sq_nonneg (t + 1)]); done) | ((intros; nlinarith [sq_nonneg t, mul_self_nonneg t]); done) | ((intros; positivity); done))
