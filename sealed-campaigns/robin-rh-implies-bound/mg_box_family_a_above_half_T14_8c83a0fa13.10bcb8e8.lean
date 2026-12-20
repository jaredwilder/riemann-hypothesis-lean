import Mathlib

theorem mg_box_family_a_above_half_T14_8c83a0fa13  : ∀ a : ℝ, 1/1 < a → a < 1 → ∀ s : ℂ, a ≤ s.re → s.re < 1 → |s.im| ≤ 28 → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
