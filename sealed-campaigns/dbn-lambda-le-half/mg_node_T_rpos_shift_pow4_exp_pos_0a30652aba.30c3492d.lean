import Mathlib

theorem mg_node_T_rpos_shift_pow4_exp_pos_0a30652aba (n : ℕ) (u : ℝ) : 0 < ((n:ℝ)+1)^4 * Real.exp (9*u) := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; nlinarith [sq_nonneg u, sq_nonneg n, sq_nonneg (u - 1), sq_nonneg (n - 1), sq_nonneg (u + 1), sq_nonneg (n + 1), sq_nonneg (u - n), sq_nonneg (u + n)]); done) | ((intros; nlinarith [sq_nonneg u, sq_nonneg n, mul_self_nonneg u]); done) | ((intros; positivity); done))
