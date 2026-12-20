import Mathlib

theorem mg_int_pi_sq_coeff_nonneg_25446694f6 (n : ℕ) : 0 ≤ Real.pi * ((n:ℝ) + 1) ^ 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
