import Mathlib

theorem mg_rad_weil_real_axis_free_5a9d726f44  : ∀ s : ℂ, 1 / 1 < s.re → s.re < 1 → s.im = 0 → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
