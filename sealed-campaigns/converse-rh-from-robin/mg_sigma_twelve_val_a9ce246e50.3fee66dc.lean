import Mathlib

theorem mg_sigma_twelve_val_a9ce246e50  : ∑ d ∈ (12:ℕ).divisors, d = 28 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
