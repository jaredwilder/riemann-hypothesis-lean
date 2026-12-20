import Mathlib

theorem mg_box_T_zero_real_76fbb30a7a (a : ℝ) (H : ∀ s : ℂ, a ≤ s.re → s.re < 1 → riemannZeta s ≠ 0) : ∀ s : ℂ, a ≤ s.re → s.re < 1 → s.im = 0 → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
