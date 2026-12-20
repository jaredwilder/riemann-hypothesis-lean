import Mathlib

theorem mg_node_T_lag_harm_two_04a943eac8  : ∑ k ∈ Finset.range 2, (1:ℝ) / ((k:ℝ) + 1) = 3 / 2 := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; nlinarith [sq_nonneg k, sq_nonneg (k - 1), sq_nonneg (k + 1)]); done) | ((intros; nlinarith [sq_nonneg k, mul_self_nonneg k]); done) | ((intros; positivity); done))
