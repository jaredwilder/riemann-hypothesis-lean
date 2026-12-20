import Mathlib

set_option autoImplicit false

theorem msl_rh_some_zero_carries_the_average_202b {I : Type*} [DecidableEq I] (s : Finset I) (f : I → ℝ) (hne : s.Nonempty) : ∃ i ∈ s, (∑ j ∈ s, (f j - 1/2)^2) / (s.card : ℝ) ≤ (f i - 1/2)^2 := by
  classical
  set S : ℝ := ∑ j ∈ s, (f j - 1/2)^2 with hS
  have hc : (0:ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hconst : (∑ _j ∈ s, (S / (s.card : ℝ))) = S := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hc)]
  have hle : (∑ _j ∈ s, (S / (s.card : ℝ))) ≤ ∑ j ∈ s, (f j - 1/2)^2 := by
    rw [hconst, hS]
  obtain ⟨i, hi, hbig⟩ := Finset.exists_le_of_sum_le hne hle
  exact ⟨i, hi, hbig⟩
