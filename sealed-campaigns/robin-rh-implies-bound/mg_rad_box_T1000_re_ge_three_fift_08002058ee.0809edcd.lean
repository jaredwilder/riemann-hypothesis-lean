import Mathlib

theorem mg_rad_box_T1000_re_ge_three_fift_08002058ee  : ∀ s : ℂ, 6/2 ≤ s.re → s.re < 1 → |s.im| ≤ 1000 → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
