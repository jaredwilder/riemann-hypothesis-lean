import Mathlib

set_option autoImplicit false

theorem msl_rh_zeta_aggregate_bound_localises_zeros_199 (T ε : ℝ) (s : Finset ℂ) (hs : ∀ z, z ∈ s ↔ (riemannZeta z = 0 ∧ |z.im| ≤ T ∧ 0 < z.re ∧ z.re < 1)) (hbound : ∑ w ∈ s, (w.re - 1/2)^2 ≤ ε) : ∀ z : ℂ, riemannZeta z = 0 → |z.im| ≤ T → 0 < z.re → z.re < 1 → |z.re - 1/2| ≤ Real.sqrt ε := by
  intro z hz0 hzT hz2 hz3
  have hmem : z ∈ s := (hs z).mpr ⟨hz0, hzT, hz2, hz3⟩
  have hnn : ∀ w ∈ s, (0:ℝ) ≤ (w.re - 1/2)^2 := fun w _ => sq_nonneg _
  have hterm : (z.re - 1/2)^2 ≤ ∑ w ∈ s, (w.re - 1/2)^2 := Finset.single_le_sum hnn hmem
  have hle : (z.re - 1/2)^2 ≤ ε := le_trans hterm hbound
  have h1 : |z.re - 1/2| = Real.sqrt ((z.re - 1/2)^2) := (Real.sqrt_sq_eq_abs _).symm
  rw [h1]
  exact Real.sqrt_le_sqrt hle
