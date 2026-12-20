import Mathlib

theorem mg_node_T_rad_li_lam2_numeric_74b3401e6b (lam : ℕ → ℝ) (h2 : lam 2 = 0.0923) : 0 < lam 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
