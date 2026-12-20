import Mathlib

theorem mg_rad_box_re_gt_half_T1e4_4358b53a14  : ∀ s : ℂ, 1/1 < s.re → s.re < 1 → |s.im| ≤ 10000 → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
