import Mathlib

theorem mg_int_coeff_nonneg_b609dff95c (n : ℕ) : 0 ≤ 1 * Real.pi ^ 2 * ((n:ℝ) + 1) ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
