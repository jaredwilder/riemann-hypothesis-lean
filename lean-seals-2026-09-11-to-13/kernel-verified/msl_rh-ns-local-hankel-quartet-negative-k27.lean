import Mathlib

set_option autoImplicit false

theorem msl_rh_ns_local_hankel_quartet_negative_k27  : (∀ (ξ a : ℝ), a ≠ 0 → 2 * (-ξ)^2 + 2 * (2 * ξ) * (-ξ) * 1 + 2 * (ξ^2 - a^2) * 1^2 < 0) ∧ (∀ (η x0 x1 : ℝ), 0 ≤ x0^2 + 2 * η * x0 * x1 + η^2 * x1^2) := by
  refine ⟨?_, ?_⟩
  · intro ξ a ha
    have h : 0 < a ^ 2 := by positivity
    nlinarith
  · intro η x0 x1
    nlinarith [sq_nonneg (x0 + η * x1)]
