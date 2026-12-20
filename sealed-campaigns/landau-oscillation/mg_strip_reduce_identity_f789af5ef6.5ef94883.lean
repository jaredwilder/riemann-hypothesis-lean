import Mathlib

theorem mg_strip_reduce_identity_f789af5ef6 (θ : ℝ) (h : ∀ s : ℂ, θ < s.re → s.re < 1 → riemannZeta s ≠ 0) : ∀ s : ℂ, θ < s.re → s.re < 1 → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
