import Mathlib

theorem mg_box_mono_left_f05b786831 (a a' : ℝ) (h : a ≤ a') (H : ∀ s : ℂ, a ≤ s.re → s.re < 1 → riemannZeta s ≠ 0) : ∀ s : ℂ, a' ≤ s.re → s.re < 1 → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
