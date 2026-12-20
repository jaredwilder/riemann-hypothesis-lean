import Mathlib

theorem mg_node_T_p_L12_e75ec543e6 (x : ℝ) : |x| ^ 2 / (1 - |x|) = x ^ 2 / (1 - |x|) := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; nlinarith [sq_nonneg x, sq_nonneg (x - 1), sq_nonneg (x + 1)]); done) | ((intros; nlinarith [sq_nonneg x, mul_self_nonneg x]); done) | ((intros; positivity); done))
