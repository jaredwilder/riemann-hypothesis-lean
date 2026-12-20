import Mathlib

theorem mg_node_T_mean_value_prod_amgm_tw_ed92d671f6 (a b : ℝ) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (a + 1), sq_nonneg (b + 1), sq_nonneg (a - b), sq_nonneg (a + b)]); done) | ((intros; nlinarith [sq_nonneg a, sq_nonneg b, mul_self_nonneg a]); done) | ((intros; positivity); done))
