import Mathlib

theorem mg_L19_two_shifts_8db2e15d6f  : ∀ x y : ℝ, 0 ≤ (x - 1) ^ 2 + (y - 1) ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
