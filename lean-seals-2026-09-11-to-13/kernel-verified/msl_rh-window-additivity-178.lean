import Mathlib

set_option autoImplicit false

theorem msl_rh_window_additivity_178 {I : Type*} [DecidableEq I] (s : Finset I) (g : I → ℝ) (p q : I → Prop) [DecidablePred p] [DecidablePred q] (hdisj : ∀ i, ¬ (p i ∧ q i)) : ∑ i ∈ s.filter (fun i => p i ∨ q i), g i = (∑ i ∈ s.filter p, g i) + (∑ i ∈ s.filter q, g i) := by
  classical
  have hfil : s.filter (fun i => p i ∨ q i) = s.filter p ∪ s.filter q := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨his, hpq⟩
      rcases hpq with hp | hq
      · exact Or.inl ⟨his, hp⟩
      · exact Or.inr ⟨his, hq⟩
    · rintro (⟨his, hp⟩ | ⟨his, hq⟩)
      · exact ⟨his, Or.inl hp⟩
      · exact ⟨his, Or.inr hq⟩
  have hdis : Disjoint (s.filter p) (s.filter q) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    simp only [Finset.mem_filter] at hi hj
    exact hdisj i ⟨hi.2, hj.2⟩
  rw [hfil, Finset.sum_union hdis]
