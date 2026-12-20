import Mathlib

theorem mg_sig_one_a15d4b9d3e  : ∑ d ∈ (1 : ℕ).divisors, d = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
