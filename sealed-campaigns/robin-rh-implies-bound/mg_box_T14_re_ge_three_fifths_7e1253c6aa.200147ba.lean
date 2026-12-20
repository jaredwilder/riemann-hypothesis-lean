import Mathlib

theorem mg_box_T14_re_ge_three_fifths_7e1253c6aa  : ∀ s : ℂ, 3/2 ≤ s.re → s.re < 1 → |s.im| ≤ 14 → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
