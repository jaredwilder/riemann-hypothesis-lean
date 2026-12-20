import Mathlib

theorem mg_node_T_weil_cos_sq_add_sin_sq_b517b4295c (x : ℝ) : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; nlinarith [sq_nonneg x, sq_nonneg (x - 1), sq_nonneg (x + 1)]); done) | ((intros; nlinarith [sq_nonneg x, mul_self_nonneg x]); done) | ((intros; nlinarith [Real.cos_le_one x, Real.neg_one_le_cos x, Real.sin_le_one x, Real.neg_one_le_sin x]); done) | ((intros; positivity); done))
