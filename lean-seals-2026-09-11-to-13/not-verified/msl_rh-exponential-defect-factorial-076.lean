import Mathlib

set_option autoImplicit false

theorem msl_rh_exponential_defect_factorial_076 (k : Nat) (hk : 1 ≤ k) : (k + 1) * (Nat.factorial (k-1) * Nat.factorial (k+1)) = (k+1) * (Nat.factorial k * Nat.factorial k) + Nat.factorial (k-1) * Nat.factorial (k+1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp [Nat.factorial_succ, Nat.add_sub_cancel_left]
  ring_nf
  rw [Nat.factorial_succ]
  ring
