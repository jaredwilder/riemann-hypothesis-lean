import Mathlib

set_option autoImplicit false

theorem msl_rh_aggregate_bounded_by_max_206b {I : Type*} [DecidableEq I] (s : Finset I) (f : I → ℝ) (M : ℝ) (hM : ∀ i ∈ s, |f i - 1/2| ≤ M) : ∑ i ∈ s, (f i - 1/2)^2 ≤ (s.card : ℝ) * M^2 := by
  classical
  have hterm : ∀ i ∈ s, (f i - 1/2)^2 ≤ M^2 := by
    intro i hi
    have h := hM i hi
    have h0 : (0:ℝ) ≤ |f i - 1/2| := abs_nonneg _
    have hsq : (f i - 1/2)^2 = |f i - 1/2|^2 := (sq_abs _).symm
    rw [hsq]
    exact pow_le_pow_left₀ h0 h 2
  calc ∑ i ∈ s, (f i - 1/2)^2 ≤ ∑ _i ∈ s, M^2 := Finset.sum_le_sum hterm
    _ = (s.card : ℝ) * M^2 := by rw [Finset.sum_const, nsmul_eq_mul]
