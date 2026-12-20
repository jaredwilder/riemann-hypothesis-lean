import Mathlib

set_option autoImplicit false

theorem msl_rh_exponential_defect_exact_075 (k : Nat) (s t : Real) (hs : s * ((k : Real) + 1) = 1) (ht : t * ((k : Real) + 2) = 1) (hk : (0:Real) ≤ (k : Real)) : t * ((k : Real) + 2) = s * ((k : Real) + 1) ∧ s * ((k : Real) + 2) = ((k:Real) + 2) / ((k:Real) + 1) * (t * ((k:Real)+2)) := by
  have h1 : ((k : Real) + 1) ≠ 0 := by positivity
  constructor
  · rw [hs, ht]
  · rw [ht]
    field_simp
    nlinarith [hs]
