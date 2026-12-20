import Mathlib

theorem mg_li_lam1_upper_window_389abee941 (hγ2 : Real.eulerMascheroniConstant < 2) (hL0 : 0 < Real.log (4 * Real.pi)) : 1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2 < 1 + Real.eulerMascheroniConstant / 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
