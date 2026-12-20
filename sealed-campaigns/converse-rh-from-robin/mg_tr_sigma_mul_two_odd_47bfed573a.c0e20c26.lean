import Mathlib

theorem mg_tr_sigma_mul_two_odd_47bfed573a (m : ℕ) (hm : Odd m) : ∑ d ∈ (1 * m).divisors, d = 1 * ∑ d ∈ m.divisors, d := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
