import Mathlib

theorem mg_node_T_bd_alt_binom_k1_99c9460676  : ∑ j ∈ Finset.range 2, (-1:ℤ) ^ j * ((Nat.choose 1 j : ℕ) : ℤ) = 0 := by
  decide +kernel
