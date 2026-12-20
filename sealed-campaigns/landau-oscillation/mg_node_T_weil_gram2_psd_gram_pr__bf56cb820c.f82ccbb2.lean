import Mathlib

theorem mg_node_T_weil_gram2_psd_gram_pr__bf56cb820c (p q r : ℝ) (hd : 0 ≤ p * r - q ^ 2) : q ^ 2 ≤ p * r := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
