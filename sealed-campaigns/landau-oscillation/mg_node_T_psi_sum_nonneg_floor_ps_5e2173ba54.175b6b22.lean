import Mathlib

theorem mg_node_T_psi_sum_nonneg_floor_ps_5e2173ba54 (x : ℝ) (hx : 0 ≤ x) : (0 : ℝ) ≤ Real.exp (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
