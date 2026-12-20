import Mathlib

set_option autoImplicit false

theorem msl_rh_ns_schur_floor_m1_k69c  : ∀ (c s x : ℝ), 0 < c → x ^ 2 < c * s → (c - s) - Real.sqrt ((c + s) ^ 2 - 4 * x ^ 2) ≤ -2 * (s - x ^ 2 / c) := by
  intro c s x hc hx
  have hs : 0 < s := by
    by_contra h; push_neg at h; nlinarith [sq_nonneg x]
  have hy : 0 ≤ (c + s) ^ 2 - 4 * x ^ 2 := by nlinarith [sq_nonneg (c - s)]
  set r := Real.sqrt ((c + s) ^ 2 - 4 * x ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = (c + s) ^ 2 - 4 * x ^ 2 := Real.sq_sqrt hy
  have key : c + s - 2 * x ^ 2 / c ≤ r := by
    by_cases h : c + s - 2 * x ^ 2 / c ≤ 0
    · linarith
    · push_neg at h
      have hsq : (c + s - 2 * x ^ 2 / c) ^ 2 ≤ r ^ 2 := by
        rw [hr2]
        have e : (c + s - 2 * x ^ 2 / c) ^ 2 = (c + s) ^ 2 - 4 * x ^ 2 + 4 * x ^ 2 * (x ^ 2 - c * s) / c ^ 2 := by
          field_simp; ring
        rw [e]
        have : 4 * x ^ 2 * (x ^ 2 - c * s) / c ^ 2 ≤ 0 := by
          apply div_nonpos_of_nonpos_of_nonneg
          · nlinarith [sq_nonneg x]
          · positivity
        linarith
      nlinarith [hsq, hr0, h]
  have e2 : -2 * (s - x ^ 2 / c) = -2 * s + 2 * (x ^ 2 / c) := by ring
  have e3 : 2 * x ^ 2 / c = 2 * (x ^ 2 / c) := by ring
  rw [e2]
  rw [e3] at key
  linarith
