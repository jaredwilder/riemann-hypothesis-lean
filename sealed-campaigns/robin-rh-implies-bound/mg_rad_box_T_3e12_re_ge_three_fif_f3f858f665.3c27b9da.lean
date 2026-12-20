import Mathlib

theorem mg_rad_box_T_3e12_re_ge_three_fif_f3f858f665  : ∀ s : ℂ, 6/2 ≤ s.re → s.re < 1 → |s.im| ≤ 3000000000000 → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
