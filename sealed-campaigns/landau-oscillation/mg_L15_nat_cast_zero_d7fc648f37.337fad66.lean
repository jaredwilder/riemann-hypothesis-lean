import Mathlib

theorem mg_L15_nat_cast_zero_d7fc648f37  : ((0 : ℕ) : ℂ) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
