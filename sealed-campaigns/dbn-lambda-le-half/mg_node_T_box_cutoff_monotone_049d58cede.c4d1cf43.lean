import Mathlib

theorem mg_node_T_box_cutoff_monotone_049d58cede (T T' : ℝ) (h : T ≤ T') (s : ℂ) (hs : |s.im| ≤ T) : |s.im| ≤ T' := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; nlinarith [sq_nonneg T, sq_nonneg T', sq_nonneg (T - 1), sq_nonneg (T' - 1), sq_nonneg (T + 1), sq_nonneg (T' + 1), sq_nonneg (T - T'), sq_nonneg (T + T')]); done) | ((intros; nlinarith [sq_nonneg T, sq_nonneg T', mul_self_nonneg T]); done) | ((intros; positivity); done))
