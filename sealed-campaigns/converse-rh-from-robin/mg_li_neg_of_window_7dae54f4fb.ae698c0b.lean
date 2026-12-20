import Mathlib

theorem mg_li_neg_of_window_7dae54f4fb (hL : Real.log (4 * Real.pi) < 2.5456) : Real.log (4 * Real.pi) / 2 < 1.2728 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
