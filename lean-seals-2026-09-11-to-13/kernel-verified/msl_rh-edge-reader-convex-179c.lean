import Mathlib

set_option autoImplicit false

theorem pp_midpoint (c a1 a2 : ℝ) :
    max (c - (a1 + a2)/2) 0 ≤ (max (c - a1) 0 + max (c - a2) 0) / 2 := by
  have h1 : c - a1 ≤ max (c - a1) 0 := le_max_left _ _
  have h2 : c - a2 ≤ max (c - a2) 0 := le_max_left _ _
  have h3 : (0:ℝ) ≤ max (c - a1) 0 := le_max_right _ _
  have h4 : (0:ℝ) ≤ max (c - a2) 0 := le_max_right _ _
  by_cases h : c - (a1 + a2)/2 ≤ 0
  · rw [max_eq_right h]; linarith
  · push_neg at h
    rw [max_eq_left (le_of_lt h)]; linarith

theorem msl_rh_edge_reader_convex_179c {I : Type*} (s : Finset I) (f : I → ℝ) (a1 a2 : ℝ) : ∑ i ∈ s, max (f i - (a1 + a2)/2) 0 ≤ (∑ i ∈ s, (max (f i - a1) 0 + max (f i - a2) 0)) / 2 := by
  have hd : (∑ i ∈ s, (max (f i - a1) 0 + max (f i - a2) 0)) / 2
      = ∑ i ∈ s, (max (f i - a1) 0 + max (f i - a2) 0) / 2 := Finset.sum_div _ _ _
  rw [hd]
  exact Finset.sum_le_sum (fun i _ => pp_midpoint (f i) a1 a2)
