import Mathlib

set_option autoImplicit false

theorem msl_rh_window_closed_and_entire_186b (T : ℝ) : Differentiable ℂ completedRiemannZeta₀ ∧ IsClosed (({s : ℂ | |s.im| ≤ T} ∩ {s : ℂ | 0 ≤ s.re}) ∩ {s : ℂ | s.re ≤ 1}) := by
  refine ⟨differentiable_completedZeta₀, ?_⟩
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_le (Complex.continuous_im.abs) continuous_const
  · exact isClosed_le continuous_const Complex.continuous_re
  · exact isClosed_le Complex.continuous_re continuous_const
