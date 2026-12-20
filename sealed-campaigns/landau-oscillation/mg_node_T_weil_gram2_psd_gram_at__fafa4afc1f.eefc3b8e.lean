import Mathlib

theorem mg_node_T_weil_gram2_psd_gram_at__fafa4afc1f (p q r x : ℝ) : p * x ^ 2 + 2 * q * x * 0 + r * 0 ^ 2 = p * x ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
