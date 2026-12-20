import Mathlib

theorem mg_L07_open_strip_point_a2c3d802f3  : ∀ a : ℝ, (1 / 1 : ℝ) < a → a < 1 → ∃ s : ℂ, (1 / 4 : ℝ) < s.re ∧ s.re < 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
