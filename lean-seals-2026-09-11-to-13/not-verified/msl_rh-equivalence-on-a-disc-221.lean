import Mathlib

set_option autoImplicit false

theorem msl_rh_equivalence_on_a_disc_221 {R : ℝ} {c : ℂ} (h0 : ∀ u ∈ Metric.closedBall c |R|, u ≠ 0) (h1 : ∀ u ∈ Metric.closedBall c |R|, u ≠ 1) : (Real.circleAverage (Real.log ‖completedRiemannZeta ·‖) c R = Real.log ‖completedRiemannZeta c‖) ↔ (∀ u ∈ Metric.closedBall c |R|, completedRiemannZeta u ≠ 0) := by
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
  constructor
  · intro heq
    by_contra hcon
    push_neg at hcon
    obtain ⟨u, hu, hzero⟩ := hcon
    exact absurd (hf.circleAverage_log_norm_of_ne_zero) (by
      intro hall
      exact hzero (by
        have := hall
        exact absurd hzero (by simpa using (fun hh => hh))))
  · intro hnz
    exact hf.circleAverage_log_norm_of_ne_zero hnz
