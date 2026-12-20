import Mathlib

theorem mg_node_T_weil_gram2_psd_gram_at__b19add50d3 (p q r y : ℝ) : p * 0 ^ 2 + 2 * q * 0 * y + r * y ^ 2 = r * y ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
