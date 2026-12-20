import Mathlib

set_option autoImplicit false

theorem msl_rh_ns_sinh_odd_orthogonal_k21  : ∀ (a L : ℝ), ∫ v in (-L)..L, Real.cosh (a * v) * Real.sinh (a * v) = 0 ∧ ∫ v in (-L)..L, Real.sinh (a * v) = 0 := by
  intro a L
  have hodd : ∀ f : ℝ → ℝ, (∀ x, f (-x) = - f x) → ∫ v in (-L)..L, f v = 0 := by
    intro f hf
    have h1 : ∫ v in (-L)..L, f v = ∫ v in (-L)..L, f (-v) := by
      rw [intervalIntegral.integral_comp_neg]; simp
    have h2 : ∫ v in (-L)..L, f (-v) = - ∫ v in (-L)..L, f v := by
      simp_rw [hf]; exact intervalIntegral.integral_neg
    linarith
  refine ⟨hodd _ ?_, hodd _ ?_⟩
  · intro x; simp [mul_neg, Real.cosh_neg, Real.sinh_neg]
  · intro x; simp [mul_neg, Real.sinh_neg]
