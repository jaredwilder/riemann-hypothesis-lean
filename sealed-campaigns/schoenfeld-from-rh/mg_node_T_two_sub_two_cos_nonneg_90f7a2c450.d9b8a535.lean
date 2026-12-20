import Mathlib

theorem mg_node_T_two_sub_two_cos_nonneg_90f7a2c450 (x : ℝ) : 0 ≤ 2 - 2 * Real.cos x := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; nlinarith [sq_nonneg x, sq_nonneg (x - 1), sq_nonneg (x + 1)]); done) | ((intros; nlinarith [sq_nonneg x, mul_self_nonneg x]); done) | ((intros; nlinarith [Real.cos_le_one x, Real.neg_one_le_cos x, Real.sin_le_one x, Real.neg_one_le_sin x]); done) | ((intros; positivity); done))
