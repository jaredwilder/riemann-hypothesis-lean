import Mathlib

theorem mg_L20_arg_at_two_cf116b45fc  : (2 : ℂ) + 2 * ((2 : ℕ) : ℂ) = 6 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
