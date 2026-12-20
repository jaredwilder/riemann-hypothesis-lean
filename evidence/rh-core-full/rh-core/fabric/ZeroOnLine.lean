import Mathlib

lemma conjA_cpow_aux (n : ℕ) (s : ℂ) :
    (1 : ℂ) / (n : ℂ) ^ (starRingEnd ℂ s) = starRingEnd ℂ (1 / (n : ℂ) ^ s) := by
  have hx : ((n : ℂ)).arg ≠ Real.pi := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp]
    rw [Complex.arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_pos.ne
  rw [Complex.cpow_conj _ _ hx, Complex.conj_natCast, map_div₀, map_one]

lemma conjA_zeta_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (riemannZeta s) := by
  have hs' : 1 < (starRingEnd ℂ s).re := by simpa using hs
  rw [zeta_eq_tsum_one_div_nat_cpow hs, zeta_eq_tsum_one_div_nat_cpow hs', Complex.conj_tsum]
  apply tsum_congr
  intro n
  exact conjA_cpow_aux n s

lemma conjA_conj_ne_one {s : ℂ} (hs : s ≠ 1) : starRingEnd ℂ s ≠ 1 := by
  intro h
  apply hs
  simpa using congrArg (starRingEnd ℂ) h

lemma conjA_diff (s : ℂ) (hs : s ≠ 1) :
    DifferentiableAt ℂ (fun z => starRingEnd ℂ (riemannZeta (starRingEnd ℂ z))) s := by
  have h1 := (differentiableAt_riemannZeta (conjA_conj_ne_one hs)).conj_conj
  rw [Complex.conj_conj] at h1
  exact h1

lemma conjA_analytic :
    AnalyticOnNhd ℂ (fun z => starRingEnd ℂ (riemannZeta (starRingEnd ℂ z))) {1}ᶜ := by
  have hd : DifferentiableOn ℂ (fun z => starRingEnd ℂ (riemannZeta (starRingEnd ℂ z))) {1}ᶜ := by
    intro s hs
    exact (conjA_diff s (Set.mem_compl_singleton_iff.mp hs)).differentiableWithinAt
  exact hd.analyticOnNhd isOpen_compl_singleton

lemma conjA_preconnected : IsPreconnected ({1} : Set ℂ)ᶜ := by
  have hr : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  exact (isConnected_compl_singleton_of_one_lt_rank hr (1 : ℂ)).isPreconnected

lemma conjA_eventually_eq :
    Filter.EventuallyEq (nhds (2 : ℂ))
      (fun z => starRingEnd ℂ (riemannZeta (starRingEnd ℂ z))) riemannZeta := by
  have hev : ∀ᶠ z in nhds (2 : ℂ), 1 < z.re :=
    (Complex.continuous_re.tendsto (2 : ℂ)).eventually
      (lt_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))
  filter_upwards [hev] with z hz
  have hzc := conjA_zeta_of_one_lt hz
  show starRingEnd ℂ (riemannZeta (starRingEnd ℂ z)) = riemannZeta z
  rw [hzc, Complex.conj_conj]

lemma conjA_off_one (s : ℂ) (hs : s ≠ 1) :
    riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (riemannZeta s) := by
  have hg : AnalyticOnNhd ℂ riemannZeta {1}ᶜ :=
    differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton
  have hEq : Set.EqOn (fun z => starRingEnd ℂ (riemannZeta (starRingEnd ℂ z))) riemannZeta
      ({1} : Set ℂ)ᶜ :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq conjA_analytic hg conjA_preconnected
      (show (2 : ℂ) ∈ ({1} : Set ℂ)ᶜ by norm_num) conjA_eventually_eq
  have h2 : starRingEnd ℂ (riemannZeta (starRingEnd ℂ s)) = riemannZeta s :=
    hEq (Set.mem_compl_singleton_iff.mpr hs)
  have := congrArg (starRingEnd ℂ) h2
  rwa [Complex.conj_conj] at this

lemma conjA_zeta_one_real :
    starRingEnd ℂ (riemannZeta 1) = riemannZeta 1 := by
  have hlog : Complex.log (4 * (Real.pi : ℂ)) = ((Real.log (4 * Real.pi) : ℝ) : ℂ) := by
    have h4 : (4 * (Real.pi : ℂ)) = ((4 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [h4]
    exact (Complex.ofReal_log (x := 4 * Real.pi) (by positivity)).symm
  rw [riemannZeta_one, hlog]
  rw [map_div₀, map_sub, Complex.conj_ofReal, Complex.conj_ofReal, map_ofNat]

theorem riemannZeta_conj (s : ℂ) :
    riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (riemannZeta s) := by
  by_cases hs : s = 1
  · subst hs
    rw [map_one]
    exact conjA_zeta_one_real.symm
  · exact conjA_off_one s hs

/-- Rung 2a: if ζ is injective on S and has a zero on the critical line in S, every zero of ζ in S is on the line. -/
theorem zero_on_line_of_injOn {S : Set ℂ} (hinj : Set.InjOn riemannZeta S) {t0 : ℝ}
    (hmem : ((1:ℂ)/2 + t0 * Complex.I) ∈ S) (hz0 : riemannZeta ((1:ℂ)/2 + t0 * Complex.I) = 0) :
    ∀ s ∈ S, riemannZeta s = 0 → s.re = 1/2 := by
  intro s hs hzs
  have := hinj hs hmem (hzs.trans hz0.symm)
  rw [this]; simp

/-- Rung 2b: zeros in the critical strip come in pairs `s`, `1 - conj s` (functional equation + conjugation). -/
theorem zeta_zero_reflect {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (hz : riemannZeta s = 0) :
    riemannZeta (1 - starRingEnd ℂ s) = 0 := by
  have hn : ∀ n : ℕ, s ≠ -(n:ℂ) := by
    intro n h
    have := congrArg Complex.re h
    simp at this
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hs1 : s ≠ 1 := by
    intro h; rw [h] at h1; simp at h1
  have hfe := riemannZeta_one_sub hn hs1
  rw [hz, mul_zero] at hfe
  have e : (1 : ℂ) - starRingEnd ℂ s = starRingEnd ℂ (1 - s) := by simp
  rw [e, riemannZeta_conj, hfe, map_zero]

/-- Rung 2 combined: on a box that is reflection-symmetric, with ζ injective there, a zero off the line is impossible. -/
theorem zero_on_line_of_injOn_symm {S : Set ℂ} (hinj : Set.InjOn riemannZeta S)
    (hsym : ∀ s ∈ S, 1 - starRingEnd ℂ s ∈ S) (hstrip : ∀ s ∈ S, 0 < s.re ∧ s.re < 1) :
    ∀ s ∈ S, riemannZeta s = 0 → s.re = 1/2 := by
  intro s hs hz
  have hr := zeta_zero_reflect (hstrip s hs).1 (hstrip s hs).2 hz
  have := hinj hs (hsym s hs) (hz.trans hr.symm)
  have := congrArg Complex.re this
  simp at this
  linarith

#print axioms zero_on_line_of_injOn
#print axioms zeta_zero_reflect
#print axioms zero_on_line_of_injOn_symm
