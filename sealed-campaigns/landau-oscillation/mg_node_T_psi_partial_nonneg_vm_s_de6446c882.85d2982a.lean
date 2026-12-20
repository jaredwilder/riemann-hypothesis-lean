import Mathlib

theorem mg_node_T_psi_partial_nonneg_vm_s_de6446c882  : (0 : ℝ) ≤ ∑ k ∈ Finset.range 0, (ArithmeticFunction.vonMangoldt k : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
