import Mathlib

set_option autoImplicit false

theorem msl_rh_grid_meets_window_134 (h w x : Real) (hh : 0 < h) (hw : h < w) (hx : 0 ≤ x) : ∃ k : Nat, x < k*h ∧ (k:Real)*h < x + w := by
  refine ⟨⌊x/h⌋₊ + 1, ?_, ?_⟩
  · have := Nat.lt_floor_add_one (x/h)
    calc x = (x/h)*h := by field_simp
    _ < (⌊x/h⌋₊ + 1)*h := by
        have hle : x/h < ⌊x/h⌋₊ + 1 := Nat.lt_floor_add_one (x/h)
        nlinarith [hh, hle]
  · have hfl : (⌊x/h⌋₊ : Real) ≤ x/h := Nat.floor_le (by positivity)
    have : ((⌊x/h⌋₊ : Real) + 1)*h ≤ (x/h)*h + h := by nlinarith [hh, hfl]
    have hx2 : (x/h)*h = x := by field_simp
    push_cast
    nlinarith [this, hx2, hw]
