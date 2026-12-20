import Mathlib

theorem mg_node_T_box_zeta_one_over_plus_8163eb43cb (s : ℂ) (hs : 1 ≤ s.re) : 1 / riemannZeta s ≠ 0 ∨ riemannZeta s = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
