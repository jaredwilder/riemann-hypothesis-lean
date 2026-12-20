import Mathlib

theorem mg_L12_zero_or_nonzero_dc3c3405b0  : ∀ s : ℂ, (1 / 4 : ℝ) < s.re → s.re < 1 → (riemannZeta s ≠ 0 ∨ riemannZeta s = 0) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
