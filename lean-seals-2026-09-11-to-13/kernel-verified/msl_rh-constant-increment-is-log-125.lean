import Mathlib

set_option autoImplicit false

theorem msl_rh_constant_increment_is_log_125 (f : Nat → Nat) (c k : Nat) (hrec : ∀ m : Nat, f (m+1) = f m + c) (hbase : f 0 = k) : ∀ m : Nat, f m = k + c * m := by
  intro m
  induction m with
  | zero => simpa using hbase
  | succ p ih => rw [hrec p, ih]; ring
