import Mathlib

theorem mg_li_lam1_radical_split_4eea4f80c6 (hγ2 : Real.eulerMascheroniConstant < 2) (hL0 : 0 < Real.log (4 * Real.pi)) (hγ : 0.577 < Real.eulerMascheroniConstant) (hL : Real.log (4 * Real.pi) < 2.5456) : 0 < 1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2 ∧ 1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2 < 1 + Real.eulerMascheroniConstant / 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
