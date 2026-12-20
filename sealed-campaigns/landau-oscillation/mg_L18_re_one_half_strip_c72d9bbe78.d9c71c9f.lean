import Mathlib

theorem mg_L18_re_one_half_strip_c72d9bbe78  : ∀ s : ℂ, s.re = 1 / 1 → (1 / 4 : ℝ) ≤ s.re := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
