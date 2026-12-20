import Mathlib

theorem mg_li_lambda1_pos_of_bounds_9125807c49 (hγ : 341 / 625 < Real.eulerMascheroniConstant) (hL : Real.log (4 * Real.pi) < 1591 / 625) : 0 < 1 + Real.eulerMascheroniConstant / 1 - Real.log (4 * Real.pi) / 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
