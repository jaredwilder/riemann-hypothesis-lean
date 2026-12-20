import Mathlib

set_option autoImplicit false

theorem msl_rh_extreme_ray_decides_100 (s : Finset Nat) (W : Nat -> Real) (a : Nat -> Real) (ha : ∀ i ∈ s, 0 ≤ a i) (hneg : ∑ i ∈ s, a i * W i < 0) : ∃ i ∈ s, W i < 0 := by
  by_contra hcon
  push_neg at hcon
  have : 0 ≤ ∑ i ∈ s, a i * W i :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (ha i hi) (hcon i hi))
  linarith
