import Mathlib

set_option autoImplicit false

theorem msl_rh_one_positive_reading_kills_it_207 (T : ℝ) (s : Finset ℂ) (hs : ∀ z, z ∈ s ↔ (riemannZeta z = 0 ∧ |z.im| ≤ T ∧ 0 < z.re ∧ z.re < 1)) (hpos : 0 < ∑ w ∈ s, (w.re - 1/2)^2) : ¬ (∀ z : ℂ, riemannZeta z = 0 → 0 < z.re → z.re < 1 → z.re = 1/2) := by
  intro hRH
  have hall : ∀ w ∈ s, (w.re - 1/2)^2 = 0 := by
    intro w hw
    obtain ⟨h0, hT, h2, h3⟩ := (hs w).mp hw
    rw [hRH w h0 h2 h3]
    norm_num
  have hz : ∑ w ∈ s, (w.re - 1/2)^2 = 0 := Finset.sum_eq_zero hall
  rw [hz] at hpos
  exact lt_irrefl 0 hpos
