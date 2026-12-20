import Mathlib

set_option autoImplicit false

theorem msl_rh_window_compact_187c (T : ℝ) : IsCompact ((({s : ℂ | |s.im| ≤ T} ∩ {s : ℂ | 0 ≤ s.re}) ∩ {s : ℂ | s.re ≤ 1})) := by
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
