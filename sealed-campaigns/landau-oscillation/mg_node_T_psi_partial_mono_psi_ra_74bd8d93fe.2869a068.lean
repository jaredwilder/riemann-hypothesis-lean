import Mathlib

theorem mg_node_T_psi_partial_mono_psi_ra_74bd8d93fe  : ∑ n ∈ Finset.range 0, (ArithmeticFunction.vonMangoldt n : ℝ) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
