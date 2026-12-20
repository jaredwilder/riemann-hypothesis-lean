import Mathlib

theorem mg_int_one_add_sq_pos_a0a7f4516a (u : ℝ) : 0 < 1 + u ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
