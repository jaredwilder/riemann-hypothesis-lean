import Mathlib

theorem mg_li_lam1_sharp_window_70db667e32 (hγ : 0.5772 < Real.eulerMascheroniConstant) (hL : Real.log (4 * Real.pi) < 2.5311) : 0.02 < 1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
