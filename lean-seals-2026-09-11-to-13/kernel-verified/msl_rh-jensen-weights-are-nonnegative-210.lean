import Mathlib

set_option autoImplicit false

theorem msl_rh_jensen_weights_are_nonnegative_210 {I : Type*} (s : Finset I) (w d : I → ℝ) (R : ℝ) (hwnn : ∀ i ∈ s, 0 ≤ w i) (hdpos : ∀ i ∈ s, 0 < d i) (hdle : ∀ i ∈ s, d i ≤ R) : 0 ≤ ∑ i ∈ s, w i * Real.log (R / d i) := by
  refine Finset.sum_nonneg ?_
  intro i hi
  have hw : 0 ≤ w i := hwnn i hi
  have hd : 0 < d i := (hdpos i hi)
  have hdR : d i ≤ R := hdle i hi
  have hlog : 0 ≤ Real.log (R / d i) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hd]
    linarith
  exact mul_nonneg hw hlog
