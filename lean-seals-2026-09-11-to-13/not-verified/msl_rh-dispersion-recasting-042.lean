import Mathlib

set_option autoImplicit false

theorem msl_rh_dispersion_recasting_042 (G0 G2 G4 : Real) (hG0 : 0 < G0) (hG2 : 0 < G2) : G0 * G4 <= 3 * G2 ^ 2 <-> (G4 / G0 - (G2 / G0) ^ 2) / (G2 / G0) ^ 2 <= 2 := by
  rw [div_le_iff (by positivity), sub_le_iff_le_add]
  constructor
  · intro h
    have h0 : G0 ≠ 0 := ne_of_gt hG0
    field_simp
    nlinarith [h, hG0, hG2, sq_nonneg G2]
  · intro h
    have h0 : G0 ≠ 0 := ne_of_gt hG0
    field_simp at h
    nlinarith [h, hG0, hG2, sq_nonneg G2]
