import Mathlib

set_option autoImplicit false

theorem window_compact (T : ℝ) :
    IsCompact ((({s : ℂ | |s.im| ≤ T} ∩ {s : ℂ | 0 ≤ s.re}) ∩ {s : ℂ | s.re ≤ 1})) := by
  have hcont : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by fun_prop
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

theorem msl_rh_global_equivalence_205  : (∀ T : ℝ, ∀ s : Finset ℂ, (∀ z, z ∈ s ↔ (riemannZeta z = 0 ∧ |z.im| ≤ T ∧ 0 < z.re ∧ z.re < 1)) → ∑ w ∈ s, (w.re - 1/2)^2 = 0) ↔ (∀ z : ℂ, riemannZeta z = 0 → 0 < z.re → z.re < 1 → z.re = 1/2) := by
  classical
  constructor
  · intro hall z h0 h2 h3
    set T : ℝ := |z.im| with hT
    set P : ℂ → Prop := fun w => riemannZeta w = 0 ∧ |w.im| ≤ T ∧ 0 < w.re ∧ w.re < 1 with hP
    have hsub : {w : ℂ | P w} ⊆
        ((({u : ℂ | |u.im| ≤ T} ∩ {u : ℂ | 0 ≤ u.re}) ∩ {u : ℂ | u.re ≤ 1}) ∩ riemannZetaZeros) := by
      rintro w ⟨hw0, hw1, hw2, hw3⟩
      exact ⟨⟨⟨hw1, le_of_lt hw2⟩, le_of_lt hw3⟩, hw0⟩
    have hfin : {w : ℂ | P w}.Finite :=
      Set.Finite.subset ((window_compact T).inter_riemannZetaZeros_finite) hsub
    have hchar : ∀ w, w ∈ hfin.toFinset ↔
        (riemannZeta w = 0 ∧ |w.im| ≤ T ∧ 0 < w.re ∧ w.re < 1) := by
      intro w; simp [hfin.mem_toFinset, hP]
    have hzero := hall T hfin.toFinset hchar
    have hmem : z ∈ hfin.toFinset := (hchar z).mpr ⟨h0, le_of_eq hT.symm, h2, h3⟩
    have hnn : ∀ w ∈ hfin.toFinset, (0:ℝ) ≤ (w.re - 1/2)^2 := fun w _ => sq_nonneg _
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero z hmem
    have hsq : z.re - 1/2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  · intro hline T s hs
    refine Finset.sum_eq_zero ?_
    intro w hw
    obtain ⟨h0, hT, h2, h3⟩ := (hs w).mp hw
    rw [hline w h0 h2 h3]
    norm_num
