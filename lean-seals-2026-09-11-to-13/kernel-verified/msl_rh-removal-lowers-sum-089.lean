import Mathlib

set_option autoImplicit false

theorem msl_rh_removal_lowers_sum_089 (s : Finset Nat) (f : Nat -> Real) (hf : ∀ i ∈ s, 0 ≤ f i) (a : Nat) (ha : a ∈ s) (hpos : 0 < f a) : ∑ i ∈ s.erase a, f i < ∑ i ∈ s, f i := by
  have h := Finset.sum_erase_add s f ha
  have hnn : (0:Real) ≤ ∑ i ∈ s.erase a, f i := Finset.sum_nonneg (fun i hi => hf i (Finset.mem_of_mem_erase hi))
  linarith [h, hpos]
