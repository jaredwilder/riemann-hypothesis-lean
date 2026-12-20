import Mathlib

theorem mg_node_T_weil_self_conv_nonneg_82bfc87c6f (f : ℝ → ℝ) (x : ℝ) : 0 ≤ f x * f x := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; nlinarith [sq_nonneg f, sq_nonneg x, sq_nonneg (f - 1), sq_nonneg (x - 1), sq_nonneg (f + 1), sq_nonneg (x + 1), sq_nonneg (f - x), sq_nonneg (f + x)]); done) | ((intros; nlinarith [sq_nonneg f, sq_nonneg x, mul_self_nonneg f]); done) | ((intros; positivity); done))
