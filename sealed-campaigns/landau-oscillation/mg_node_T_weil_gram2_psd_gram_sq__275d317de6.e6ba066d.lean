import Mathlib

theorem mg_node_T_weil_gram2_psd_gram_sq__275d317de6 (p x q y : ℝ) : 0 ≤ (p * x + q * y) ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
