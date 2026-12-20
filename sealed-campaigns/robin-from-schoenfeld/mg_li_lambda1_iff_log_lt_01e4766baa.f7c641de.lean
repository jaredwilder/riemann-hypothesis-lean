import Mathlib

theorem mg_li_lambda1_iff_log_lt_01e4766baa (h : 0 < 1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2) : Real.log (4 * Real.pi) < 4 + Real.eulerMascheroniConstant := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
