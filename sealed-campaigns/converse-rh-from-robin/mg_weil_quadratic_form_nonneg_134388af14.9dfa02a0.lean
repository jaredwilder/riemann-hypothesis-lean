import Mathlib

theorem mg_weil_quadratic_form_nonneg_134388af14  : ∀ x y : ℝ, 0 ≤ x ^ 2 + y ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
