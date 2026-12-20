import Mathlib

theorem mg_finite_prime_ratio_box_04361eb4e5  : ∀ p ∈ Finset.filter Nat.Prime (Finset.range 30), 2 ≤ p := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
