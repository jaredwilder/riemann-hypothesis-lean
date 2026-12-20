import Mathlib

theorem mg_prime_count_le_n_62dbbdea96 (n : ℕ) : (Finset.filter Nat.Prime (Finset.range n)).card ≤ n := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
