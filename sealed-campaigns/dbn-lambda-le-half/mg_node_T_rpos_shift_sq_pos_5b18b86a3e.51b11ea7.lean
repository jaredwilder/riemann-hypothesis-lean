import Mathlib

theorem mg_node_T_rpos_shift_sq_pos_5b18b86a3e (n : ℕ) : 0 < ((n:ℝ)+1)^2 := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; nlinarith [sq_nonneg n, sq_nonneg (n - 1), sq_nonneg (n + 1)]); done) | ((intros; nlinarith [sq_nonneg n, mul_self_nonneg n]); done) | ((intros; positivity); done))
