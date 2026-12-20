import Mathlib

theorem mg_spec_log_exp_903833212d (s : ℝ) : Real.log (Real.exp s) = s := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
