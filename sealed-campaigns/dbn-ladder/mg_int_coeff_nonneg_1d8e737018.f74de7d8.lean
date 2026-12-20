import Mathlib

theorem mg_int_coeff_nonneg_1d8e737018 (n : ℕ) : 0 ≤ 2 * Real.pi ^ 4 * ((n:ℝ) + 1) ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
