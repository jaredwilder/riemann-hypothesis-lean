import Mathlib

theorem mg_node_T_psi_sum_nonneg_floor_ps_2d190bfaf8 (x : ℝ) (hx : 0 ≤ x) : (0 : ℝ) ≤ (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
