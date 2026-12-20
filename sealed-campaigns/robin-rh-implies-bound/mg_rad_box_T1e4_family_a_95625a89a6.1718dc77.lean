import Mathlib

theorem mg_rad_box_T1e4_family_a_95625a89a6  : ∀ a : ℝ, 22/20 ≤ a → a < 1 → ∀ s : ℂ, a ≤ s.re → s.re < 1 → |s.im| ≤ 10000 → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
