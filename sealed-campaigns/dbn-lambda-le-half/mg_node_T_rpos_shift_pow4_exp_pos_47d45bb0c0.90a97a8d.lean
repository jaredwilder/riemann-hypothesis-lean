import Mathlib

theorem mg_node_T_rpos_shift_pow4_exp_pos_47d45bb0c0 (n : ℕ) (u : ℝ) : 0 < ((n:ℝ)+1)^4 * Real.exp (9*u) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
