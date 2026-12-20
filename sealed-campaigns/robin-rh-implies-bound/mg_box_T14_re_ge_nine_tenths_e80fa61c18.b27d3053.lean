import Mathlib

theorem mg_box_T14_re_ge_nine_tenths_e80fa61c18  : ∀ s : ℂ, 18/10 ≤ s.re → s.re < 1 → |s.im| ≤ 14 → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
