import Mathlib

theorem mg_rad_sq_half_3b645568d8 (C : ℝ) (hψ : ∀ x : ℝ, 2 ≤ x → (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - x ≤ C * x ^ (1 / 2 : ℝ)) : ∀ s : ℂ, (1 / 1 : ℝ) < s.re → s.re < 1 → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
