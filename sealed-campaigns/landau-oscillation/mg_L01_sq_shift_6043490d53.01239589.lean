import Mathlib

theorem mg_L01_sq_shift_6043490d53  : ∀ x : ℝ, 0 ≤ (x - 1) ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
