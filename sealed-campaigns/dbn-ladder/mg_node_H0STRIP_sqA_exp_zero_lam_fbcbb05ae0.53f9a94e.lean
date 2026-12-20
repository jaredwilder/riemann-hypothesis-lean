import Mathlib

theorem mg_node_H0STRIP_sqA_exp_zero_lam_fbcbb05ae0 (u : ℝ) : Real.exp (0 * u^2) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
