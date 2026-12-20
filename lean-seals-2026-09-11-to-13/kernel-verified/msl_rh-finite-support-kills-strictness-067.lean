import Mathlib

set_option autoImplicit false

theorem msl_rh_finite_support_kills_strictness_067 (a : Nat -> Real) (N : Nat) (hzero : forall j, N < j -> a j = 0) : a (N+1) * a (N+1) - a (N+2) * a N = 0 - a (N+2) * a N ∧ a (N+1) = 0 ∧ a (N+2) = 0 := by
  have h1 : a (N+1) = 0 := hzero (N+1) (by omega)
  have h2 : a (N+2) = 0 := hzero (N+2) (by omega)
  refine ⟨by rw [h1]; ring, h1, h2⟩
