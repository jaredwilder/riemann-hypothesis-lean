import Mathlib

theorem mg_weil_quadratic_form_nonneg_e5d20523de  : ∀ x y : ℝ, 0 ≤ x ^ 4 + y ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
