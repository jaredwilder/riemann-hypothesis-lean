import Mathlib

theorem mg_node_T_weil_fourier_gauss_sq_n_7342fe6394  : ∀ t : ℝ, 0 ≤ (∫ x : ℝ, Real.exp (-x ^ 2) * Real.cos (2 * Real.pi * t * x)) ^ 2 := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; nlinarith [sq_nonneg t, sq_nonneg (t - 1), sq_nonneg (t + 1)]); done) | ((intros; nlinarith [sq_nonneg t, mul_self_nonneg t]); done) | ((intros; nlinarith [Real.pi_gt_three, Real.pi_le_four]); done) | ((intros; nlinarith [Real.cos_le_one t, Real.neg_one_le_cos t, Real.sin_le_one t, Real.neg_one_le_sin t]); done) | ((intros; positivity); done))
