import Mathlib

set_option autoImplicit false

def Pfac : Nat → Nat
  | 0 => 1
  | (n+1) => Pfac n * Nat.factorial n

theorem msl_rh_benchmark_telescope_001 (n : Nat) : Pfac (n+2) * Pfac n = (n+1) * (Pfac (n+1))^2 := by
  simp [Pfac, Nat.factorial_succ, pow_two]
  ring
