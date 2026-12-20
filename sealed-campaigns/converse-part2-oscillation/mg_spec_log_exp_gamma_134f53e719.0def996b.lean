import Mathlib

theorem mg_spec_log_exp_gamma_134f53e719  : Real.log (Real.exp Real.eulerMascheroniConstant) = Real.eulerMascheroniConstant := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
