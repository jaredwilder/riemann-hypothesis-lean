import Mathlib

set_option autoImplicit false

theorem msl_rh_uncalibrated_void_101 (Param : Type) (cal p : Param) (err : Param -> Real) (val : Param -> Real) (thr : Real) (hne : p ≠ cal) (hknown : ∀ q, q = cal → err q = thr) (hunk : ¬ (p = cal)) : ¬ (∃ h : p = cal, err p = thr) := by
  rintro ⟨h, -⟩
  exact hne h
