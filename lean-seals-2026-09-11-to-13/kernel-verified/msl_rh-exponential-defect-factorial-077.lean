import Mathlib

set_option autoImplicit false

theorem msl_rh_exponential_defect_factorial_077 (j : Nat) : (j + 2) * (Nat.factorial j * Nat.factorial (j+2)) = (j+2) * (Nat.factorial (j+1) * Nat.factorial (j+1)) + Nat.factorial j * Nat.factorial (j+2) := by
  simp only [Nat.factorial_succ]
  ring
