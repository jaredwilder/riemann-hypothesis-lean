import Mathlib

theorem mg_L14_half_strip_ok_0de95c5b44  : ∀ θ : ℝ, θ < 1 / 4 → θ < 1 / 1 ∧ (1 / 2 : ℝ) < 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
