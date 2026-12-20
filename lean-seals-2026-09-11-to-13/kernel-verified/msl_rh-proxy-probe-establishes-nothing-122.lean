import Mathlib

set_option autoImplicit false

theorem msl_rh_proxy_probe_establishes_nothing_122 (Q P V : Type) (pr : Q → P) (f : P → V) (q1 q2 : Q) (hsame : pr q1 = pr q2) : f (pr q1) = f (pr q2) := by
  rw [hsame]
