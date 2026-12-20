import Mathlib

theorem mg_node_T_psi_partial_nonneg_vm_s_f35034430a (n : ℕ) : (0 : ℝ) ≤ |∑ k ∈ Finset.range n, (ArithmeticFunction.vonMangoldt k : ℝ)| := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
