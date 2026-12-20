import Mathlib

theorem mg_box_family_T_le_14_40e50fa1c8  : ∀ T : ℝ, 0 < T → T ≤ 28 → ∀ s : ℂ, 6/5 ≤ s.re → s.re < 1 → |s.im| ≤ T → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
