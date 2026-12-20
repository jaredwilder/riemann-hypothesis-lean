import Mathlib

set_option autoImplicit false

theorem msl_rh_some_zero_carries_the_average_202 {I : Type*} [DecidableEq I] (s : Finset I) (f : I → ℝ) (hne : s.Nonempty) : ∃ i ∈ s, (∑ j ∈ s, (f j - 1/2)^2) / s.card ≤ (f i - 1/2)^2 := by
  classical
  by_contra hcon
  push_neg at hcon
  have hlt : ∑ i ∈ s, (f i - 1/2)^2 < ∑ _i ∈ s, ((∑ j ∈ s, (f j - 1/2)^2) / s.card) := by
    refine Finset.sum_lt_sum_of_nonempty hne ?_
    intro i hi
    exact hcon i hi
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  have hc : (0:ℝ) < s.card := by
    exact_mod_cast Finset.card_pos.mpr hne
  rw [mul_div_cancel₀ _ (ne_of_gt hc)] at hlt
  exact lt_irrefl _ hlt
