import Mathlib

theorem mg_L08_box_mono_left_934bd18fc9  : ∀ a a' : ℝ, a ≤ a' → (∀ s : ℂ, a ≤ s.re → s.re < 1 → riemannZeta s ≠ 0) → ∀ s : ℂ, a' ≤ s.re → s.re < 1 → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
