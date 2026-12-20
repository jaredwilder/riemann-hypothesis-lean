import Mathlib

theorem mg_zero_free_region_shrinks_dce45a0c75 (θ θ' : ℝ) (h : θ ≤ θ') (H : ∀ s : ℂ, θ < s.re → s.re < 1 → riemannZeta s ≠ 0) : ∀ s : ℂ, θ' < s.re → s.re < 1 → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
