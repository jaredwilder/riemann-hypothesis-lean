import Mathlib

theorem mg_L05_zero_term_arg_4cd4cb827a  : (2 : ℂ) + 1 * ((0 : ℕ) : ℂ) = 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
