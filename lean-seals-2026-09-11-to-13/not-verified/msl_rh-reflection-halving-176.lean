import Mathlib

set_option autoImplicit false

theorem msl_rh_reflection_halving_176 {I : Type*} [DecidableEq I] (s : Finset I) (f : I → ℝ) (sg : I → I) (hmem : ∀ i ∈ s, sg i ∈ s) (hinv : ∀ i ∈ s, sg (sg i) = i) (hrefl : ∀ i ∈ s, f (sg i) = 1 - f i) (hfix : ∀ i ∈ s, f i = 1/2 → sg i = i) : ∑ i ∈ s, (f i - 1/2)^2 = 2 * ∑ i ∈ s.filter (fun i => (1:ℝ)/2 < f i), (f i - 1/2)^2 := by
  classical
  set g : I → ℝ := fun i => (f i - 1/2)^2 with hg
  have hsym : ∀ i ∈ s, g (sg i) = g i := by
    intro i hi
    have h := hrefl i hi
    simp only [hg, h]
    ring
  -- split s by the sign of f i - 1/2
  have hsplit :
      ∑ i ∈ s, g i
        = ∑ i ∈ s.filter (fun i => (1:ℝ)/2 < f i), g i
          + ∑ i ∈ s.filter (fun i => ¬ ((1:ℝ)/2 < f i)), g i :=
    (Finset.sum_filter_add_sum_filter_not s _ g).symm
  have hlow :
      ∑ i ∈ s.filter (fun i => ¬ ((1:ℝ)/2 < f i)), g i
        = ∑ i ∈ s.filter (fun i => (1:ℝ)/2 < f i), g i := by
    refine Finset.sum_nbij' (fun i => sg i) (fun i => sg i) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter] at hi ⊢
      obtain ⟨his, hnl⟩ := hi
      refine ⟨hmem i his, ?_⟩
      have h := hrefl i his
      rcases lt_trichotomy (f i) (1/2) with hlt | heq | hgt
      · rw [h]; linarith
      · exfalso
        have : sg i = i := hfix i his heq
        have h2 := hrefl i his
        rw [this] at h2
        linarith
      · exact absurd hgt hnl
    · intro i hi
      simp only [Finset.mem_filter] at hi ⊢
      obtain ⟨his, hgt⟩ := hi
      refine ⟨hmem i his, ?_⟩
      have h := hrefl i his
      rw [h]; push_neg; linarith
    · intro i hi
      simp only [Finset.mem_filter] at hi
      exact hinv i hi.1
    · intro i hi
      simp only [Finset.mem_filter] at hi
      exact hinv i hi.1
    · intro i hi
      simp only [Finset.mem_filter] at hi
      exact (hsym i hi.1)
  rw [hsplit, hlow]
  ring
