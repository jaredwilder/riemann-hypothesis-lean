import Mathlib

theorem mg_weil_sq_plus_one_pos_dabc9a1785 (a : ℝ) : 0 < a ^ 4 + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
