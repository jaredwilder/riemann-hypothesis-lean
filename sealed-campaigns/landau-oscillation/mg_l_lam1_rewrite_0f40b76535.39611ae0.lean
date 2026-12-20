import Mathlib

theorem mg_l_lam1_rewrite_0f40b76535  : ∀ x : ℝ, x = 1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2 → 2 * x = 2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
