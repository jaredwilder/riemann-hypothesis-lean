import Mathlib

theorem mg_node_T_rpos_gauss_exp_pos_a9272177a2 (lam u : ℝ) : 0 < Real.exp (lam * u^2) := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; nlinarith [sq_nonneg lam, sq_nonneg u, sq_nonneg (lam - 1), sq_nonneg (u - 1), sq_nonneg (lam + 1), sq_nonneg (u + 1), sq_nonneg (lam - u), sq_nonneg (lam + u)]); done) | ((intros; nlinarith [sq_nonneg lam, sq_nonneg u, mul_self_nonneg lam]); done) | ((intros; positivity); done))
