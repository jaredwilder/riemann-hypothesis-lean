import Mathlib

theorem mg_node_T_bd_mul_inv_one_2dd5cbc1e3 (z : ℂ) (hz : z ≠ 0) : z * (1 / z) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
