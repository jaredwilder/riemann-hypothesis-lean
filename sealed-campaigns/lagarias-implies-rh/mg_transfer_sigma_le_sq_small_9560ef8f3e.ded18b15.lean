import Mathlib

theorem mg_transfer_sigma_le_sq_small_9560ef8f3e  : ∀ n ∈ Finset.Icc (1:ℕ) 6, (∑ d ∈ n.divisors, d) ≤ n * n := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
