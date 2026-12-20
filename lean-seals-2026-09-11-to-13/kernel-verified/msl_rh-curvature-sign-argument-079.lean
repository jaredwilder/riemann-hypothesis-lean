import Mathlib

set_option autoImplicit false

theorem msl_rh_curvature_sign_argument_079 (E Dd Bp FB : Real) (hE : 0 < E) (hD : 0 < Dd) (hBp : Bp * (Dd * Dd) = -(96 * Real.pi * E)) (hFB : FB * Dd = 36 * Dd + 48) (hpi : 0 < Real.pi) : Bp < 0 ∧ 0 < FB ∧ Bp < FB := by
  have hDD : 0 < Dd * Dd := mul_pos hD hD
  have h1 : Bp < 0 := by
    nlinarith [mul_pos hpi hE]
  have h2 : 0 < FB := by
    nlinarith
  exact ⟨h1, h2, lt_trans h1 h2⟩
