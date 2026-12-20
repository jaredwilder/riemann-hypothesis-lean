import Mathlib

theorem mg_node_H0STRIP_sqA_exp_zero_lam_e409ecb1c8 (u : ℝ) : Real.exp (0 * u^2) = 1 := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((norm_num [dbPhi, dbH]); done) | ((simp [dbPhi, dbH]); done) | ((simp only [dbPhi, dbH]; decide); done) | ((intros; nlinarith [sq_nonneg u, sq_nonneg (u - 1), sq_nonneg (u + 1)]); done) | ((intros; nlinarith [sq_nonneg u, mul_self_nonneg u]); done) | ((intros; positivity); done))
