import Mathlib

set_option autoImplicit false

theorem step_upper (c a1 a2 : ℝ) (h : a1 ≤ a2) :
    max (c - a1) 0 - max (c - a2) 0 ≤ (if a1 < c then a2 - a1 else 0) := by
  by_cases hc : a1 < c
  · rw [if_pos hc]
    have h1 : max (c - a1) 0 = c - a1 := max_eq_left (by linarith)
    have h2 : (0:ℝ) ≤ max (c - a2) 0 := le_max_right _ _
    have h3 : c - a2 ≤ max (c - a2) 0 := le_max_left _ _
    rw [h1]
    by_cases hc2 : a2 < c
    · have h4 : max (c - a2) 0 = c - a2 := max_eq_left (by linarith)
      rw [h4]; linarith
    · push_neg at hc2
      have h4 : max (c - a2) 0 = 0 := max_eq_right (by linarith)
      rw [h4]; linarith
  · rw [if_neg hc]
    push_neg at hc
    have h1 : max (c - a1) 0 = 0 := max_eq_right (by linarith)
    have h2 : (0:ℝ) ≤ max (c - a2) 0 := le_max_right _ _
    rw [h1]; linarith

theorem msl_rh_reader_slope_upper_182 {I : Type*} [DecidableEq I] (s : Finset I) (f : I → ℝ) (a1 a2 : ℝ) (h : a1 ≤ a2) : (∑ i ∈ s, max (f i - a1) 0) - (∑ i ∈ s, max (f i - a2) 0) ≤ (a2 - a1) * ((s.filter (fun i => a1 < f i)).card : ℝ) := by
  classical
  have hterm : ∀ i ∈ s, max (f i - a1) 0 - max (f i - a2) 0
      ≤ (if a1 < f i then a2 - a1 else 0) := fun i _ => step_upper (f i) a1 a2 h
  have hsum := Finset.sum_le_sum hterm
  have hright : ∑ i ∈ s, (if a1 < f i then a2 - a1 else 0)
      = (a2 - a1) * ((s.filter (fun i => a1 < f i)).card : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    ring
  rw [hright] at hsum
  simpa [Finset.sum_sub_distrib] using hsum
