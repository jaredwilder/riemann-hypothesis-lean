import Mathlib

set_option autoImplicit false

theorem msl_rh_shared_coordinate_no_partition_149 (P C : Type) (coord : P → C) (cls : C → Nat) (a b : P) (hshare : coord a = coord b) : cls (coord a) = cls (coord b) := by
  rw [hshare]
