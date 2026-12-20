import Mathlib

theorem mg_node_REAL_rl_exp_weight_pos_aa9fe50bba (lam u : ℝ) : 0 < Real.exp (lam * u^2) := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((norm_num [dbPhi, dbH]); done) | ((simp [dbPhi, dbH]); done) | ((simp only [dbPhi, dbH]; decide); done) | ((intros; nlinarith [sq_nonneg lam, sq_nonneg u, sq_nonneg (lam - 1), sq_nonneg (u - 1), sq_nonneg (lam + 1), sq_nonneg (u + 1), sq_nonneg (lam - u), sq_nonneg (lam + u)]); done) | ((intros; nlinarith [sq_nonneg lam, sq_nonneg u, mul_self_nonneg lam]); done) | ((intros; positivity); done))
