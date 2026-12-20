import Mathlib

theorem mg_node_T_lag_harm_six_13b0295499  : ∑ k ∈ Finset.range 6, (1:ℝ) / ((k:ℝ) + 1) = 49 / 20 := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; nlinarith [sq_nonneg k, sq_nonneg (k - 1), sq_nonneg (k + 1)]); done) | ((intros; nlinarith [sq_nonneg k, mul_self_nonneg k]); done) | ((intros; positivity); done))
