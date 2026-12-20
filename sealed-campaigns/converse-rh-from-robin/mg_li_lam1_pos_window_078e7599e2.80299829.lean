import Mathlib

theorem mg_li_lam1_pos_window_078e7599e2 (hγ : 0.577 < Real.eulerMascheroniConstant) (hL : Real.log (4 * Real.pi) < 2.5456) : 0 < 1 + Real.eulerMascheroniConstant / 1 - Real.log (4 * Real.pi) / 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
