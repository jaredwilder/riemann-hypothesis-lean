import Mathlib

theorem mg_an_prime_range_card_pos_at_two_4188ed763d  : 0 < (Finset.filter Nat.Prime (Finset.range 3)).card := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
