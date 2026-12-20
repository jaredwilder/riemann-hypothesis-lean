import Mathlib

theorem mg_li_lam1_closed_pos_e8b5708f36 (lam1 : ℝ) (hdef : lam1 = 1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2) (hγ : 0.577 < Real.eulerMascheroniConstant) (hL : Real.log (4 * Real.pi) < 2.5456) : 0 < lam1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
