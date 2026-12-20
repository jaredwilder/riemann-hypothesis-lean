import Mathlib

theorem mg_L19_two_shifts_8e9fbb7efb  : ∀ x y : ℝ, 0 ≤ (x - 1) ^ 4 + (y - 1) ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
