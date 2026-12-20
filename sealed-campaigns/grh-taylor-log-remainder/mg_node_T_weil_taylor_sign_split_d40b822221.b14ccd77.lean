import Mathlib

theorem mg_node_T_weil_taylor_sign_split_d40b822221 (x : ℝ) (hx : 0 ≤ x) (h1 : x < 1) : 0 ≤ x - Real.log (1 + x) ∨ x - Real.log (1 + x) < 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
