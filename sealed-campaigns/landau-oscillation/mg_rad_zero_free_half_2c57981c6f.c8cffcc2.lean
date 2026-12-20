import Mathlib

theorem mg_rad_zero_free_half_2c57981c6f  : ∀ s : ℂ, 1 / 1 < s.re → s.re < 1 → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
