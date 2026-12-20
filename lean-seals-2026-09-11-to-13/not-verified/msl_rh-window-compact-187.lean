import Mathlib

set_option autoImplicit false

theorem msl_rh_window_compact_187 (T : ℝ) : IsCompact ((({s : ℂ | |s.im| ≤ T} ∩ {s : ℂ | 0 ≤ s.re}) ∩ {s : ℂ | s.re ≤ 1})) := by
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
  refine ⟨(s.re, s.im), ⟨⟨h2, h3⟩, ?_⟩, ?_⟩
  · rw [Set.mem_Icc]
    rw [abs_le] at h1
    exact ⟨h1.1, h1.2⟩
  · simp [Complex.re_add_im]
