import Mathlib

theorem mg_node_T_bd_inv_ne_zero_4403fe725a (z : ℂ) (hz : z ≠ 0) : 1 / z ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
