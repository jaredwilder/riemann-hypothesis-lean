import Mathlib

theorem mg_L10_shift_plus_y_72cc8a6b24  : ∀ x y : ℝ, 0 ≤ (x - 1) ^ 4 + y ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
