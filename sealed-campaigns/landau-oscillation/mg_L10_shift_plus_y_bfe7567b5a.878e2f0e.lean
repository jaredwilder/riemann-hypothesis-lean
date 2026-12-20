import Mathlib

theorem mg_L10_shift_plus_y_bfe7567b5a  : ∀ x y : ℝ, 0 ≤ (x - 1) ^ 2 + y ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
