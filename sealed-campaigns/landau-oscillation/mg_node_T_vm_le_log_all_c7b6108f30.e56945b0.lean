import Mathlib

theorem mg_node_T_vm_le_log_all_c7b6108f30  : ∀ n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log n := by
  exact ArithmeticFunction.vonMangoldt_le_log
