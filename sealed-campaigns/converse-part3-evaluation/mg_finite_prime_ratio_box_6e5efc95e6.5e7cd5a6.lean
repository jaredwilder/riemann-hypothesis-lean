import Mathlib

theorem mg_finite_prime_ratio_box_6e5efc95e6  : ∀ p ∈ Finset.filter Nat.Prime (Finset.range 30), 1 ≤ p := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
