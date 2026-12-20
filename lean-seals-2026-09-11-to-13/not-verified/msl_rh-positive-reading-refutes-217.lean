import Mathlib

set_option autoImplicit false

theorem msl_rh_positive_reading_refutes_217 {R a t : ℝ} (hR : 0 < R) (ha : R < a) (hstrip : ∀ u ∈ Metric.closedBall (Complex.mk (1/2 + a) t) |R|, 0 < u.re ∧ u.re < 1) (h : Real.circleAverage (Real.log ‖completedRiemannZeta ·‖) (Complex.mk (1/2 + a) t) R ≠ Real.log ‖completedRiemannZeta (Complex.mk (1/2 + a) t)‖) : ¬ (∀ z : ℂ, riemannZeta z = 0 → 0 < z.re → z.re < 1 → z.re = 1/2) := by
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
  have hune : u ≠ 0 := h0 u hu
  have hzz : riemannZeta u = 0 := by
    have := riemannZeta_def_of_ne_zero hune
    rw [this, hzero, zero_div]
  intro hrh
  have hre : u.re = 1/2 := hrh u hzz (hstrip u hu).1 (hstrip u hu).2
  have hdist : Complex.abs (u - Complex.mk (1/2 + a) t) ≤ |R| := by
    simpa [Complex.dist_eq] using hu
  have hle : |u.re - (1/2 + a)| ≤ |R| := by
    refine le_trans ?_ hdist
    simpa using Complex.abs_re_le_abs (u - Complex.mk (1/2 + a) t)
  rw [hre] at hle
  rw [abs_of_pos hR] at hle
  have : a ≤ R := by
    have h2 : |(1:ℝ)/2 - (1/2 + a)| = a := by
      rw [show (1:ℝ)/2 - (1/2 + a) = -a by ring, abs_neg, abs_of_pos (lt_trans hR ha)]
    linarith [h2 ▸ hle]
  linarith
