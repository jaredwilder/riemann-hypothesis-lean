import Mathlib

set_option autoImplicit false

theorem msl_rh_factorwise_cell_bound_047 (ga gx gb ha hx hb fa fx fb : Real) (hga : ga <= gx) (hgb : gx <= gb) (hha : ha <= hx) (hhb : hx <= hb) (hfa : fx <= fa) (hfb : fb <= fx) (hga0 : 0 <= ga) (hgx0 : 0 <= gx) (hgb0 : 0 <= gb) (hha0 : 0 <= ha) (hhx0 : 0 <= hx) (hhb0 : 0 <= hb) (hfa0 : 0 <= fa) (hfb0 : 0 <= fb) : ga * ha * fb <= gx * hx * fx ∧ gx * hx * fx <= gb * hb * fa := by
  constructor
  · have h1 : ga * ha * fb <= gx * hx * fb := by
      have : ga * ha <= gx * hx := mul_le_mul hga hha hha0 hgx0
      exact mul_le_mul_of_nonneg_right this hfb0
    have h2 : gx * hx * fb <= gx * hx * fx :=
      mul_le_mul_of_nonneg_left hfb (by positivity)
    linarith
  · have h1 : gx * hx * fx <= gx * hx * fa :=
      mul_le_mul_of_nonneg_left hfa (by positivity)
    have h2 : gx * hx * fa <= gb * hb * fa := by
      have : gx * hx <= gb * hb := mul_le_mul hgb hhb hhx0 hgb0
      exact mul_le_mul_of_nonneg_right this hfa0
    linarith
