import Mathlib

theorem mg_node_T_rpos_cos_ofReal_cast_58b6261dc4 (x : ℝ) : Complex.cos (x:ℂ) = ((Real.cos x : ℝ) : ℂ) := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; nlinarith [sq_nonneg x, sq_nonneg (x - 1), sq_nonneg (x + 1)]); done) | ((intros; nlinarith [sq_nonneg x, mul_self_nonneg x]); done) | ((intros; nlinarith [Real.cos_le_one x, Real.neg_one_le_cos x, Real.sin_le_one x, Real.neg_one_le_sin x]); done) | ((intros; positivity); done))
