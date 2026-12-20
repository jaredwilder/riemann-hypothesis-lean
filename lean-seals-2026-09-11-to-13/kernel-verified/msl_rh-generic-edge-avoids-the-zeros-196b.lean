import Mathlib

set_option autoImplicit false

theorem msl_rh_generic_edge_avoids_the_zeros_196b (S : Finset ℝ) (u v : ℝ) (huv : u < v) : ∃ a : ℝ, u < a ∧ a < v ∧ a ∉ S := by
  have hinf : (Set.Ioo u v).Infinite := Set.Ioo_infinite huv
  obtain ⟨a, ha, hnot⟩ := hinf.exists_notMem_finset S
  exact ⟨a, ha.1, ha.2, hnot⟩
