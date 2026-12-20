import Mathlib

theorem mg_bd_binom_zero_above_64093ef79f  : ∀ k j : ℕ, k < j → Nat.choose k j = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
