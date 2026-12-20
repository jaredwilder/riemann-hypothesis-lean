import Mathlib

theorem mg_L14_half_strip_ok_04bfc4e3df  : ∀ θ : ℝ, θ < 1 / 4 → θ < 1 / 4 ∧ (1 / 2 : ℝ) < 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
