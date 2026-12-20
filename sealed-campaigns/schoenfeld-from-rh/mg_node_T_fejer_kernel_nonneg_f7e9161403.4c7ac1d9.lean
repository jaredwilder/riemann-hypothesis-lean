import Mathlib

theorem mg_node_T_fejer_kernel_nonneg_f7e9161403 (N : ℕ) (x : ℝ) : 0 ≤ (Real.sin (N * x / 2)) ^ 2 / (N * (Real.sin (x / 2)) ^ 2) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
