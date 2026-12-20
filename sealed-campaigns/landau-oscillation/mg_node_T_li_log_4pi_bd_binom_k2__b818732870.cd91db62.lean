import Mathlib

theorem mg_node_T_li_log_4pi_bd_binom_k2__b818732870  : ∑ j ∈ Finset.range 3, ((-1 : ℤ) ^ j * (Nat.choose 2 j : ℤ)) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
