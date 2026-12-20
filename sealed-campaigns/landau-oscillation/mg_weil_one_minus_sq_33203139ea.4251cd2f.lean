import Mathlib

theorem mg_weil_one_minus_sq_33203139ea (x : ℝ) : 0 ≤ x ^ 2 - 1 * x + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
