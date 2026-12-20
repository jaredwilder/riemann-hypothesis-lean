import Mathlib

theorem mg_sigma_eight_transform_f405204e2a  : (∑ d ∈ Nat.divisors 4, d) = 7 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
