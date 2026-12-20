import Mathlib

set_option autoImplicit false

theorem msl_rh_aggregate_blind_to_multiplicity_180  : ∃ f : Bool → ℝ, (∑ i ∈ (Finset.univ : Finset Bool), (f i - 1/2)^2 = 0) ∧ ¬ Function.Injective f := by
  refine ⟨fun _ => (1:ℝ)/2, ?_, ?_⟩
  · refine Finset.sum_eq_zero ?_
    intro i _
    norm_num
  · intro hinj
    have : (true : Bool) = false := hinj (rfl)
    exact Bool.noConfusion this
