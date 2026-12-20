import Mathlib

theorem mg_li_neg_of_window_92d4fbbc62 (hL : Real.log (4 * Real.pi) < 2.5456) : Real.log (4 * Real.pi) / 4 < 1.2728 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
