import Mathlib

set_option autoImplicit false

theorem msl_rh_window_compact_and_entire_186 (T : ℝ) : Differentiable ℂ completedRiemannZeta₀ ∧ IsCompact {s : ℂ | |s.im| ≤ T ∧ 0 ≤ s.re ∧ s.re ≤ 1} := by
  refine ⟨differentiable_completedZeta₀, ?_⟩
  rw [Metric.isCompact_iff_isClosed_bounded]
  constructor
  · refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · exact isClosed_le (by fun_prop) continuous_const
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le (by fun_prop) continuous_const
  · refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨T + 1, ?_⟩
    intro s hs
    obtain ⟨h1, h2, h3⟩ := hs
    simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_eq_abs]
    have := Complex.abs_le_abs_re_add_abs_im s
    have hre : |s.re| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have him : |s.im| ≤ T := h1
    linarith
