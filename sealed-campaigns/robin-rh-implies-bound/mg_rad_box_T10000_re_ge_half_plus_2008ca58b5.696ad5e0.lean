import Mathlib

theorem mg_rad_box_T10000_re_ge_half_plus_2008ca58b5  : ∀ s : ℂ, 22/20 ≤ s.re → s.re < 1 → |s.im| ≤ 10000 → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
