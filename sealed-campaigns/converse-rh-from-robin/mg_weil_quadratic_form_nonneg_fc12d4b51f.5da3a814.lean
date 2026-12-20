import Mathlib

theorem mg_weil_quadratic_form_nonneg_fc12d4b51f  : ∀ x y : ℝ, 0 ≤ x ^ 4 + y ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
