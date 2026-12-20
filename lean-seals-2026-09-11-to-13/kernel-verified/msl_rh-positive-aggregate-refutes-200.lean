import Mathlib

set_option autoImplicit false

theorem msl_rh_positive_aggregate_refutes_200 (T : ℝ) (s : Finset ℂ) (hs : ∀ z, z ∈ s ↔ (riemannZeta z = 0 ∧ |z.im| ≤ T ∧ 0 < z.re ∧ z.re < 1)) (hpos : 0 < ∑ w ∈ s, (w.re - 1/2)^2) : ∃ z : ℂ, riemannZeta z = 0 ∧ |z.im| ≤ T ∧ 0 < z.re ∧ z.re < 1 ∧ z.re ≠ 1/2 := by
  by_contra hcon
  push_neg at hcon
  have hall : ∀ w ∈ s, (w.re - 1/2)^2 = 0 := by
    intro w hw
    obtain ⟨h0, hT, h2, h3⟩ := (hs w).mp hw
    have : w.re = 1/2 := hcon w h0 hT h2 h3
    rw [this]; norm_num
  have : ∑ w ∈ s, (w.re - 1/2)^2 = 0 := Finset.sum_eq_zero hall
  rw [this] at hpos
  exact lt_irrefl 0 hpos
