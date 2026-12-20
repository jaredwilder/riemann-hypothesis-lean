import Mathlib

theorem mg_box_T14_re_ge_three_fifths_18d742f854  : ∀ s : ℂ, 6/2 ≤ s.re → s.re < 1 → |s.im| ≤ 14 → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
