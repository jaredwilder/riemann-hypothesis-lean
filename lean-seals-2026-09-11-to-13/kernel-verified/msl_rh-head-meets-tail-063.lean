import Mathlib

set_option autoImplicit false

theorem msl_rh_head_meets_tail_063 (Row : Nat -> Prop) (hhead : forall k, 1 <= k -> k <= 4 -> Row k) (htail : forall k, 5 <= k -> Row k) : forall k, 1 <= k -> Row k := by
  intro k hk
  by_cases h : k <= 4
  · exact hhead k hk h
  · exact htail k (by omega)
