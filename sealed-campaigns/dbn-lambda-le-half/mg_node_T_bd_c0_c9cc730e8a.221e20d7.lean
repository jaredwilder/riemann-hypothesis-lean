import Mathlib

theorem mg_node_T_bd_c0_c9cc730e8a  : (∑ j ∈ Finset.range 1, (-1:ℂ) ^ j * ((Nat.choose 0 j : ℕ) : ℂ) / riemannZeta (2 + 2 * (j:ℂ))) = 1 / riemannZeta 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
