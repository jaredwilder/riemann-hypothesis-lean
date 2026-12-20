import Mathlib

theorem mg_bd_binom_four_row_5017768911  : ∀ j ∈ Finset.range 5, Nat.choose 2 j ≤ 6 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
