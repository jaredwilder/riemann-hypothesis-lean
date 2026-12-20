import Mathlib

theorem mg_box_re_nonneg_of_bound_09b209ce0e (a : ℝ) (ha : 0 ≤ a) : ∀ s : ℂ, a ≤ s.re → 0 ≤ s.re := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
