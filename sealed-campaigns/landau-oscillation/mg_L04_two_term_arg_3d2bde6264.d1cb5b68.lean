import Mathlib

theorem mg_L04_two_term_arg_3d2bde6264  : (2 : ℂ) + 2 * ((1 : ℕ) : ℂ) = 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
