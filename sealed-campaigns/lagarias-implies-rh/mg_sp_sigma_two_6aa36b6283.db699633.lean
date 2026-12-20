import Mathlib

theorem mg_sp_sigma_two_6aa36b6283  : ((∑ d ∈ (2:ℕ).divisors, d : ℕ) : ℝ) = 3 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
