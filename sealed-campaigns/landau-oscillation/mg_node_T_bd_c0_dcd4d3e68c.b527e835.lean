import Mathlib

theorem mg_node_T_bd_c0_dcd4d3e68c  : ∑ j ∈ Finset.range 1, ((-1 : ℂ) ^ j * (Nat.choose 0 j : ℂ) / riemannZeta (2 + 2 * (j : ℂ))) = 1 / riemannZeta 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
