import Mathlib

theorem mg_node_T_bd_alt_binom_k1_962328bb1a  : ∑ j ∈ Finset.range 2, (-1:ℤ) ^ j * ((Nat.choose 1 j : ℕ) : ℤ) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
