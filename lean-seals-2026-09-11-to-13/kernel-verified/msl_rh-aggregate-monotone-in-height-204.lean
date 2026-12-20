import Mathlib

set_option autoImplicit false

theorem msl_rh_aggregate_monotone_in_height_204 (T₁ T₂ : ℝ) (s₁ s₂ : Finset ℂ) (hs₁ : ∀ z, z ∈ s₁ ↔ (riemannZeta z = 0 ∧ |z.im| ≤ T₁ ∧ 0 < z.re ∧ z.re < 1)) (hs₂ : ∀ z, z ∈ s₂ ↔ (riemannZeta z = 0 ∧ |z.im| ≤ T₂ ∧ 0 < z.re ∧ z.re < 1)) (hTT : T₁ ≤ T₂) : ∑ j ∈ s₁, (j.re - 1/2)^2 ≤ ∑ j ∈ s₂, (j.re - 1/2)^2 := by
  classical
  have hsub : s₁ ⊆ s₂ := by
    intro z hz
    obtain ⟨h0, hT, h2, h3⟩ := (hs₁ z).mp hz
    exact (hs₂ z).mpr ⟨h0, le_trans hT hTT, h2, h3⟩
  have hnn : ∀ j ∈ s₂, j ∉ s₁ → (0:ℝ) ≤ (j.re - 1/2)^2 := fun j _ _ => sq_nonneg _
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
