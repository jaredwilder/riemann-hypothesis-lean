import Mathlib

theorem mg_L05_zero_term_arg_7329d9bbde  : (2 : ℂ) + 4 * ((0 : ℕ) : ℂ) = 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
