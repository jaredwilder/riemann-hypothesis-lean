import Mathlib

theorem mg_node_T_psi_partial_nonneg_vm_s_f814751212  : ∑ k ∈ Finset.range 1, (ArithmeticFunction.vonMangoldt k : ℝ) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
