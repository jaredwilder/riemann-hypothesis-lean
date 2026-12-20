import Mathlib

set_option autoImplicit false

theorem strip_agree (s : ℂ) (hre : 0 < s.re) :
    riemannZeta s = 0 ↔ completedRiemannZeta s = 0 := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hre
    simp at hre
  have hG : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre
  rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h hG
  · intro h
    exact Or.inl h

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

theorem window_compact (T : ℝ) :
    IsCompact ((({s : ℂ | |s.im| ≤ T} ∩ {s : ℂ | 0 ≤ s.re}) ∩ {s : ℂ | s.re ≤ 1})) := by
  have hcont : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
    fun_prop
  have hbig : IsCompact ((fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
      '' (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (-T) T)) :=
    ((isCompact_Icc).prod (isCompact_Icc)).image hcont
  have hclosed : IsClosed ((({s : ℂ | |s.im| ≤ T} ∩ {s : ℂ | 0 ≤ s.re}) ∩ {s : ℂ | s.re ≤ 1})) := by
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · exact isClosed_le (Complex.continuous_im.abs) continuous_const
    · exact isClosed_le continuous_const Complex.continuous_re
    · exact isClosed_le Complex.continuous_re continuous_const
  refine hbig.of_isClosed_subset hclosed ?_
  rintro s ⟨⟨h1, h2⟩, h3⟩
  have h1' : |s.im| ≤ T := h1
  have h2' : (0:ℝ) ≤ s.re := h2
  have h3' : s.re ≤ 1 := h3
  obtain ⟨hA, hB⟩ := abs_le.mp h1'
  exact ⟨(s.re, s.im), ⟨⟨h2', h3'⟩, ⟨hA, hB⟩⟩, by simp [Complex.re_add_im]⟩

theorem msl_rh_zeta_window_first_moment_unconditional_192 (T : ℝ) : ∃ s : Finset ℂ, (∀ z, z ∈ s ↔ (riemannZeta z = 0 ∧ |z.im| ≤ T ∧ 0 < z.re ∧ z.re < 1)) ∧ ∑ z ∈ s, (z.re - 1/2) = 0 := by
  classical
  set P : ℂ → Prop := fun z => riemannZeta z = 0 ∧ |z.im| ≤ T ∧ 0 < z.re ∧ z.re < 1 with hP
  have hsub : {z : ℂ | P z} ⊆
      ((({s : ℂ | |s.im| ≤ T} ∩ {s : ℂ | 0 ≤ s.re}) ∩ {s : ℂ | s.re ≤ 1}) ∩ riemannZetaZeros) := by
    rintro z ⟨hz0, hz1, hz2, hz3⟩
    exact ⟨⟨⟨hz1, le_of_lt hz2⟩, le_of_lt hz3⟩, hz0⟩
  have hfin : {z : ℂ | P z}.Finite :=
    Set.Finite.subset ((window_compact T).inter_riemannZetaZeros_finite) hsub
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · intro z
    simp [hfin.mem_toFinset, hP]
  · have hclosed : ∀ z ∈ hfin.toFinset, (1 - z) ∈ hfin.toFinset := by
      intro z hz
      rw [hfin.mem_toFinset] at hz ⊢
      obtain ⟨hz0, hz1, hz2, hz3⟩ := hz
      have hcz : completedRiemannZeta z = 0 := (strip_agree z hz2).mp hz0
      have hc1 : completedRiemannZeta (1 - z) = 0 := by
        rw [completedRiemannZeta_one_sub]; exact hcz
      have hre1 : (1 - z).re = 1 - z.re := by simp
      have hre2 : 0 < (1 - z).re := by rw [hre1]; linarith
      refine ⟨(strip_agree (1 - z) hre2).mpr hc1, ?_, hre2, ?_⟩
      · have : (1 - z).im = -z.im := by simp
        rw [this, abs_neg]; exact hz1
      · rw [hre1]; linarith
    exact refl_first_moment hfin.toFinset (fun z => z.re) (fun z _ => 1 - z)
      (fun z hz => hclosed z hz) (fun z _ => by ring) (fun z _ => by simp)
