import Mathlib

theorem mg_node_T_psi_partial_range_two_b_cfc7363b5a  : riemannZeta ((1/4 : ℝ) : ℂ) ≠ 0 ∨ riemannZeta ((1/4 : ℝ) : ℂ) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
