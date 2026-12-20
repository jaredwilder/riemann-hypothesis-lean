import Mathlib

theorem mg_rad_box_T1000_re_ge_three_fift_4a0e64c418  : ∀ s : ℂ, 6/5 ≤ s.re → s.re < 1 → |s.im| ≤ 1000 → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
