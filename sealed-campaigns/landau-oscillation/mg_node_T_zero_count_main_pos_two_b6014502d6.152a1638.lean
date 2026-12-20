import Mathlib

theorem mg_node_T_zero_count_main_pos_two_b6014502d6  : Real.log ((2 * Real.pi) / (2 * Real.pi)) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
