import Mathlib

theorem mg_sigma_two_val_b0332cc179  : ∑ d ∈ (2:ℕ).divisors, d = 3 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
