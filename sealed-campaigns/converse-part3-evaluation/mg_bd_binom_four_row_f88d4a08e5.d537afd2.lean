import Mathlib

theorem mg_bd_binom_four_row_f88d4a08e5  : ∀ j ∈ Finset.range 10, Nat.choose 4 j ≤ 6 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
