import Mathlib

theorem mg_rad_dN_to_RH_a8f2d72b90 (d : ℕ → ℝ) (hnn : ∀ N : ℕ, 0 ≤ d N) : Filter.Tendsto d Filter.atTop (nhds 0) → ∀ s : ℂ, 1 / 1 < s.re → s.re < 1 → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
