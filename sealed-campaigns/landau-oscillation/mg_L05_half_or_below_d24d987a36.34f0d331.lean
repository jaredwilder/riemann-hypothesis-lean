import Mathlib

theorem mg_L05_half_or_below_d24d987a36  : ∀ s : ℂ, (1 / 2 : ℝ) < s.re ∨ s.re ≤ 1 / 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
