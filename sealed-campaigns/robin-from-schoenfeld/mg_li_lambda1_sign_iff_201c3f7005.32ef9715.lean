import Mathlib

theorem mg_li_lambda1_sign_iff_201c3f7005  : (0 < 1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2) ↔ Real.log (4 * Real.pi) < 2 + Real.eulerMascheroniConstant := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
