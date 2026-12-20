import Mathlib

theorem mg_sigma_two_val_52c537f6a2  : ∑ d ∈ (1:ℕ).divisors, d = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
