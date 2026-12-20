import Mathlib

theorem mg_eight_pi_pos_b0f4a6ddb4  : 0 < 16 * Real.pi := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
