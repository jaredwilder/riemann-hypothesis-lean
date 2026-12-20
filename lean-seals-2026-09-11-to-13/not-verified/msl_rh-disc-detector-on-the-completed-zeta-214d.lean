import Mathlib

set_option autoImplicit false

theorem msl_rh_disc_detector_on_the_completed_zeta_214d {R : ℝ} {c : ℂ} (h0 : ∀ u ∈ Metric.closedBall c |R|, u ≠ 0) (h1 : ∀ u ∈ Metric.closedBall c |R|, u ≠ 1) (h : Real.circleAverage (Real.log ‖completedRiemannZeta ·‖) c R ≠ Real.log ‖completedRiemannZeta c‖) : ∃ u ∈ Metric.closedBall c |R|, completedRiemannZeta u = 0 := by
  set S : Set ℂ := {0, 1}ᶜ with hS
  have hopen : IsOpen S := by
    rw [hS]
    exact (Set.finite_insert _ (Set.finite_singleton _)).isClosed.isOpen_compl
  have hdon : DifferentiableOn ℂ completedRiemannZeta S := by
    intro u hu
    have h0' : u ≠ 0 := by
      intro hh; exact hu (by simp [hS, hh])
    have h1' : u ≠ 1 := by
      intro hh; exact hu (by simp [hS, hh])
    exact (differentiableAt_completedZeta h0' h1').differentiableWithinAt
  have hf : AnalyticOnNhd ℂ completedRiemannZeta (Metric.closedBall c |R|) := by
    intro u hu
    have hmem : S ∈ nhds u := by
      refine hopen.mem_nhds ?_
      simp only [hS, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      push_neg
      exact ⟨h0 u hu, h1 u hu⟩
    exact hdon.analyticAt hmem
  by_contra hcon
  push_neg at hcon
  exact h (hf.circleAverage_log_norm_of_ne_zero hcon)
