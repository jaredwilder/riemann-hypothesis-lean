import Mathlib

set_option autoImplicit false

theorem msl_rh_zeta_window_equivalence_201 (T : ℝ) (s : Finset ℂ) (hs : ∀ z, z ∈ s ↔ (riemannZeta z = 0 ∧ |z.im| ≤ T ∧ 0 < z.re ∧ z.re < 1)) : (∑ w ∈ s, (w.re - 1/2)^2 = 0) ↔ (∀ z : ℂ, riemannZeta z = 0 → |z.im| ≤ T → 0 < z.re → z.re < 1 → z.re = 1/2) := by
  constructor
  · intro hzero z h0 hT h2 h3
    have hmem : z ∈ s := (hs z).mpr ⟨h0, hT, h2, h3⟩
    have hnn : ∀ w ∈ s, (0:ℝ) ≤ (w.re - 1/2)^2 := fun w _ => sq_nonneg _
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero z hmem
    have hsq : z.re - 1/2 = 0 := by
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  · intro hline
    refine Finset.sum_eq_zero ?_
    intro w hw
    obtain ⟨h0, hT, h2, h3⟩ := (hs w).mp hw
    rw [hline w h0 hT h2 h3]
    norm_num
