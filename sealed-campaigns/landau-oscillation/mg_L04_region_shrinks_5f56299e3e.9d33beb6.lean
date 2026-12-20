import Mathlib

theorem mg_L04_region_shrinks_5f56299e3e  : ∀ θ θ' : ℝ, θ ≤ θ' → (∀ s : ℂ, θ < s.re → s.re < 1 → riemannZeta s ≠ 0) → ∀ s : ℂ, θ' < s.re → s.re < 1 → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
