import Mathlib

theorem mg_node_T_rpos_gauss_times_zero_0dec5a1d1e (lam u : ℝ) : Real.exp (lam * u^2) * 0 = 0 := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; nlinarith [sq_nonneg lam, sq_nonneg u, sq_nonneg (lam - 1), sq_nonneg (u - 1), sq_nonneg (lam + 1), sq_nonneg (u + 1), sq_nonneg (lam - u), sq_nonneg (lam + u)]); done) | ((intros; nlinarith [sq_nonneg lam, sq_nonneg u, mul_self_nonneg lam]); done) | ((intros; positivity); done))
