import Mathlib

theorem mg_node_T_psi_partial_range_two_b_418275ad3c  : ((1/2 : ℝ) : ℂ).re = 1/2 ∧ ((1/2 : ℝ) : ℂ).re < 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
