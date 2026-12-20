import Mathlib

theorem mg_sp_sigma_one_b65f2084bc  : ((∑ d ∈ (1:ℕ).divisors, d : ℕ) : ℝ) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
