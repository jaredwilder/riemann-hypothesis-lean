import Mathlib

set_option autoImplicit false

theorem step_lower (c a1 a2 : ℝ) (h : a1 ≤ a2) :
    (if a2 ≤ c then a2 - a1 else 0) ≤ max (c - a1) 0 - max (c - a2) 0 := by
  by_cases hc : a2 ≤ c
  · rw [if_pos hc]
    have h1 : max (c - a1) 0 = c - a1 := max_eq_left (by linarith)
    have h2 : max (c - a2) 0 = c - a2 := max_eq_left (by linarith)
    rw [h1, h2]; ring_nf; linarith
  · rw [if_neg hc]
    have h2 : max (c - a2) 0 = 0 := max_eq_right (by push_neg at hc; linarith)
    have h1 : (0:ℝ) ≤ max (c - a1) 0 := le_max_right _ _
    rw [h2]; linarith

theorem msl_rh_reader_slope_counts_181 {I : Type*} [DecidableEq I] (s : Finset I) (f : I → ℝ) (a1 a2 : ℝ) (h : a1 ≤ a2) : (a2 - a1) * ((s.filter (fun i => a2 ≤ f i)).card : ℝ) ≤ (∑ i ∈ s, max (f i - a1) 0) - (∑ i ∈ s, max (f i - a2) 0) := by
  classical
  have hterm : ∀ i ∈ s, (if a2 ≤ f i then a2 - a1 else 0)
      ≤ max (f i - a1) 0 - max (f i - a2) 0 := fun i _ => step_lower (f i) a1 a2 h
  have hsum := Finset.sum_le_sum hterm
  have hleft : ∑ i ∈ s, (if a2 ≤ f i then a2 - a1 else 0)
      = (a2 - a1) * ((s.filter (fun i => a2 ≤ f i)).card : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    ring
  rw [hleft] at hsum
  simpa [Finset.sum_sub_distrib] using hsum
