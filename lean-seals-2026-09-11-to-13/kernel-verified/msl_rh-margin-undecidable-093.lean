import Mathlib

set_option autoImplicit false

theorem msl_rh_margin_undecidable_093 (q qhat tol : Real) (htol : 0 < tol) (hclose : |q - qhat| ≤ tol) (hmarg : |qhat| < tol) : ¬ (0 < qhat - tol) ∧ ¬ (qhat + tol < 0) ∧ (∃ a b : Real, |a - qhat| ≤ tol ∧ |b - qhat| ≤ tol ∧ 0 < a ∧ b < 0) := by
  have h1 : |qhat| < tol := hmarg
  rw [abs_lt] at h1
  refine ⟨by linarith [h1.1, h1.2], by linarith [h1.1, h1.2], ?_⟩
  refine ⟨qhat + tol, qhat - tol, ?_, ?_, by linarith [h1.1], by linarith [h1.2]⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
