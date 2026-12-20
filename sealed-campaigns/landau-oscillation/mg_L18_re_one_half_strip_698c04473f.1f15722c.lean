import Mathlib

theorem mg_L18_re_one_half_strip_698c04473f  : ∀ s : ℂ, s.re = 1 / 1 → (1 / 2 : ℝ) ≤ s.re := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
