import Mathlib

theorem mg_node_T_rpos_shift_sq_pos_5a46c62533 (n : ℕ) : 0 < ((n:ℝ)+1)^2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
