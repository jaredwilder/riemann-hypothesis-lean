import Mathlib

theorem mg_transfer_sigma_le_sq_small_7a9c1e0fd4  : ∀ n ∈ Finset.Icc (1:ℕ) 12, (∑ d ∈ n.divisors, d) ≤ n * n := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
