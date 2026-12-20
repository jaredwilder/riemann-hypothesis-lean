import Mathlib

set_option autoImplicit false

theorem msl_rh_detector_exhibits_a_zeta_zero_216 {R : ℝ} {c : ℂ} (hstrip : ∀ u ∈ Metric.closedBall c |R|, 0 < u.re ∧ u.re < 1) (h : Real.circleAverage (Real.log ‖completedRiemannZeta ·‖) c R ≠ Real.log ‖completedRiemannZeta c‖) : ∃ u ∈ Metric.closedBall c |R|, riemannZeta u = 0 := by
  have h0 : ∀ u ∈ Metric.closedBall c |R|, u ≠ 0 := by
    intro u hu hh
    have := (hstrip u hu).1
    rw [hh] at this; simp at this
  have h1 : ∀ u ∈ Metric.closedBall c |R|, u ≠ 1 := by
    intro u hu hh
    have := (hstrip u hu).2
    rw [hh] at this; simp at this
  have hf : AnalyticOnNhd ℂ completedRiemannZeta (Metric.closedBall c |R|) := by
    have hopen : IsOpen (({0, 1} : Set ℂ)ᶜ) :=
      (Set.toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl
    have hdon : DifferentiableOn ℂ completedRiemannZeta (({0, 1} : Set ℂ)ᶜ) := by
      intro u hu
      have h0' : u ≠ 0 := by intro hh; exact hu (by simp [hh])
      have h1' : u ≠ 1 := by intro hh; exact hu (by simp [hh])
      exact (differentiableAt_completedZeta h0' h1').differentiableWithinAt
    intro u hu
    have hmem : (({0, 1} : Set ℂ)ᶜ) ∈ nhds u := by
      refine hopen.mem_nhds ?_
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      push_neg
      exact ⟨h0 u hu, h1 u hu⟩
    exact hdon.analyticAt hmem
  have hex : ∃ u ∈ Metric.closedBall c |R|, completedRiemannZeta u = 0 := by
    by_contra hcon
    push_neg at hcon
    exact h (hf.circleAverage_log_norm_of_ne_zero hcon)
  obtain ⟨u, hu, hzero⟩ := hex
  refine ⟨u, hu, ?_⟩
  have hune : u ≠ 0 := h0 u hu
  have := riemannZeta_def_of_ne_zero hune
  rw [this, hzero, zero_div]
