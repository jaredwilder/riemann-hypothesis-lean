import Mathlib

theorem mg_finite_prime_ratio_box_48cd0f08b8  : ∀ p ∈ Finset.filter Nat.Prime (Finset.range 15), 2 ≤ p := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
