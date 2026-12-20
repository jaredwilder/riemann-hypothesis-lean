import Mathlib

set_option autoImplicit false

theorem msl_rh_quantitative_refutation_203 (T ε : ℝ) (s : Finset ℂ) (hs : ∀ z, z ∈ s ↔ (riemannZeta z = 0 ∧ |z.im| ≤ T ∧ 0 < z.re ∧ z.re < 1)) (hne : s.Nonempty) (hbound : ε ≤ ∑ j ∈ s, (j.re - 1/2)^2) : ∃ z : ℂ, riemannZeta z = 0 ∧ |z.im| ≤ T ∧ 0 < z.re ∧ z.re < 1 ∧ Real.sqrt (ε / (s.card : ℝ)) ≤ |z.re - 1/2| := by
  classical
  set S : ℝ := ∑ j ∈ s, (j.re - 1/2)^2 with hS
  have hc : (0:ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hconst : (∑ _j ∈ s, (S / (s.card : ℝ))) = S := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hc)]
  have hle : (∑ _j ∈ s, (S / (s.card : ℝ))) ≤ ∑ j ∈ s, (j.re - 1/2)^2 := by
    rw [hconst, hS]
  obtain ⟨z, hz, hbig⟩ := Finset.exists_le_of_sum_le hne hle
  obtain ⟨h0, hT, h2, h3⟩ := (hs z).mp hz
  refine ⟨z, h0, hT, h2, h3, ?_⟩
  have hstep : ε / (s.card : ℝ) ≤ (z.re - 1/2)^2 := by
    refine le_trans ?_ hbig
    exact div_le_div_of_nonneg_right hbound hc
  have h1 : |z.re - 1/2| = Real.sqrt ((z.re - 1/2)^2) := (Real.sqrt_sq_eq_abs _).symm
  rw [h1]
  exact Real.sqrt_le_sqrt hstep
