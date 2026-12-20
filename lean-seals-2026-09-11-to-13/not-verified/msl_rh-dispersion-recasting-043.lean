import Mathlib

set_option autoImplicit false

theorem msl_rh_dispersion_recasting_043 (G0 G2 G4 : Real) (hG0 : 0 < G0) (hG2 : 0 < G2) : G0 * G4 <= 3 * G2 ^ 2 <-> (G4 / G0 - (G2 / G0) ^ 2) / (G2 / G0) ^ 2 <= 2 := by
  have h0 : G0 ≠ 0 := ne_of_gt hG0
  have h2 : G2 ≠ 0 := ne_of_gt hG2
  constructor
  · intro h
    rw [div_le_iff (by positivity)]
    field_simp
    nlinarith [h, hG0, hG2]
  · intro h
    rw [div_le_iff (by positivity)] at h
    field_simp at h
    nlinarith [h, hG0, hG2]
