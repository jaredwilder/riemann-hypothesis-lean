import Mathlib

theorem mg_L15_theta_gap_2a8dbf3487  : ∀ θ : ℝ, θ < 1 → 0 < 1 - θ := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
