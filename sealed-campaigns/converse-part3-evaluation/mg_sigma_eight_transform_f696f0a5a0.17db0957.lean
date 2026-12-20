import Mathlib

theorem mg_sigma_eight_transform_f696f0a5a0  : (∑ d ∈ Nat.divisors 8, d) = 15 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
