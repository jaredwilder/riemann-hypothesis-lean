import Mathlib

theorem mg_weil_sigma_six_fa80556ecc  : ∑ d ∈ (6:ℕ).divisors, d = 12 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
