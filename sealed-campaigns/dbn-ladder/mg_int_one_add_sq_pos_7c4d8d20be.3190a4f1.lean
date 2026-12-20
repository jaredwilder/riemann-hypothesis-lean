import Mathlib

theorem mg_int_one_add_sq_pos_7c4d8d20be (u : ℝ) : 0 < 1 + u ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
