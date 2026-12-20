import Mathlib

theorem mg_an_divisor_count_pos_7ba4710555 (n : ℕ) (hn : 1 ≤ n) : 0 < (Nat.divisors n).card := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
