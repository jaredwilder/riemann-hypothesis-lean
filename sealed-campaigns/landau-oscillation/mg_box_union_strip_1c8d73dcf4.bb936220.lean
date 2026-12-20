import Mathlib

theorem mg_box_union_strip_1c8d73dcf4 (a : ℝ) (T : ℝ) (H1 : ∀ s : ℂ, a ≤ s.re → s.re < 1 → |s.im| ≤ T → riemannZeta s ≠ 0) (H2 : ∀ s : ℂ, a ≤ s.re → s.re < 1 → |s.im| ≤ T → riemannZeta s ≠ 0) : ∀ s : ℂ, a ≤ s.re → s.re < 1 → |s.im| ≤ T → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
