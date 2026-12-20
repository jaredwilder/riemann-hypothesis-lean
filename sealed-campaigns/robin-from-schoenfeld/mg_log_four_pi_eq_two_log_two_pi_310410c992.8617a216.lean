import Mathlib

theorem mg_log_four_pi_eq_two_log_two_pi_310410c992  : Real.log (2 * Real.pi) = 1 * Real.log (2 * Real.pi) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
