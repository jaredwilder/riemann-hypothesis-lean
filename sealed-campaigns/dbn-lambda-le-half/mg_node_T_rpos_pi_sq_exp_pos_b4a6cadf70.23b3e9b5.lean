import Mathlib

theorem mg_node_T_rpos_pi_sq_exp_pos_b4a6cadf70 (u : ℝ) : 0 < 2 * Real.pi^2 * Real.exp (9*u) := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; nlinarith [sq_nonneg u, sq_nonneg (u - 1), sq_nonneg (u + 1)]); done) | ((intros; nlinarith [sq_nonneg u, mul_self_nonneg u]); done) | ((intros; nlinarith [Real.pi_gt_three, Real.pi_le_four]); done) | ((intros; positivity); done))
