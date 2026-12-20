import Mathlib

set_option autoImplicit false

theorem msl_rh_ns_small_radius_floor_k71  : (∀ (ξ u : ℝ), |Real.sin (ξ * u)| ≤ |ξ| * |u|) ∧ (∀ (n : ℕ) (p q : Fin n → ℝ) (ε S : ℝ), (∀ k, p k ≤ ε * q k) → 2 * ∑ k, p k - 2 * S ≤ 2 * ε * ∑ k, q k - 2 * S) := by
  refine ⟨fun ξ u => ?_, fun n p q ε S h => ?_⟩
  · calc |Real.sin (ξ * u)| ≤ |ξ * u| := Real.abs_sin_le_abs
      _ = |ξ| * |u| := abs_mul ξ u
  · have hs : ∑ k, p k ≤ ∑ k, ε * q k := Finset.sum_le_sum (fun k _ => h k)
    rw [← Finset.mul_sum] at hs
    linarith
