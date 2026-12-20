import Mathlib

theorem mg_node_T_vm_times_n_nonneg_psi_p_78c0686235  : 0 ≤ ∑ n ∈ Finset.range 1, (ArithmeticFunction.vonMangoldt n : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
