import Mathlib

theorem mg_L14_nat_cast_one_8bd5b218c2  : ((1 : ℕ) : ℂ) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
