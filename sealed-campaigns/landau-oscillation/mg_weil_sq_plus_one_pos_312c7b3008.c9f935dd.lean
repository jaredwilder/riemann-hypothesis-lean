import Mathlib

theorem mg_weil_sq_plus_one_pos_312c7b3008 (a : ℝ) : 0 < a ^ 2 + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
