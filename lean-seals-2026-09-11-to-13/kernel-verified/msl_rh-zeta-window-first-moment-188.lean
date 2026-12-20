import Mathlib

set_option autoImplicit false

theorem refl_first_moment
    {I : Type*} [DecidableEq I] (s : Finset I) (f : I → ℝ) (sg : ∀ i ∈ s, I)
    (hmem : ∀ i (hi : i ∈ s), sg i hi ∈ s)
    (hinv : ∀ i (hi : i ∈ s), sg (sg i hi) (hmem i hi) = i)
    (hrefl : ∀ i (hi : i ∈ s), f (sg i hi) = 1 - f i) :
    ∑ i ∈ s, (f i - 1/2) = 0 := by
  refine Finset.sum_involution sg ?_ ?_ hmem hinv
  · intro i hi
    have := hrefl i hi
    rw [this]
    ring
  · intro i hi hne
    intro hfix
    apply hne
    have h1 := hrefl i hi
    rw [hfix] at h1
    linarith

theorem msl_rh_zeta_window_first_moment_188 (T : ℝ) (s : Finset ℂ) (hzero : ∀ z ∈ s, completedRiemannZeta z = 0) (hwin : ∀ z ∈ s, |z.im| < T) (hclosed : ∀ z ∈ s, (1 - z) ∈ s) : ∑ z ∈ s, (z.re - 1/2) = 0 := by
  exact refl_first_moment s (fun z => z.re) (fun z _ => 1 - z)
    (fun z hz => hclosed z hz)
    (fun z _ => by ring)
    (fun z _ => by simp)
