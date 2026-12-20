import Mathlib

theorem mg_rad_box_T_1e6_re_ge_three_fift_520f6f13ba  : ∀ s : ℂ, 3/2 ≤ s.re → s.re < 1 → |s.im| ≤ 1000000 → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
