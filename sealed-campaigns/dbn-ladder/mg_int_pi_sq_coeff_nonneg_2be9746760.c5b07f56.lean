import Mathlib

theorem mg_int_pi_sq_coeff_nonneg_2be9746760 (n : ℕ) : 0 ≤ Real.pi * ((n:ℝ) + 1) ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
