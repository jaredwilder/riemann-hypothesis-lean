import Mathlib

theorem mg_transfer_sigma_table_4670924ad1  : (∑ d ∈ (1:ℕ).divisors, d) = 1 ∧ (∑ d ∈ (2:ℕ).divisors, d) = 3 ∧ (∑ d ∈ (3:ℕ).divisors, d) = 4 ∧ (∑ d ∈ (4:ℕ).divisors, d) = 7 ∧ (∑ d ∈ (5:ℕ).divisors, d) = 6 ∧ (∑ d ∈ (6:ℕ).divisors, d) = 12 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
