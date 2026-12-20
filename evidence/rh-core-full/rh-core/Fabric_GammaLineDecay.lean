import Mathlib

theorem norm_sin_ge_sinh (a b : ℝ) (hb : 0 ≤ b) :
    Real.sinh b ≤ ‖Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I)‖ := by
  have he : Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I)
      = ((Real.sin a * Real.cosh b : ℝ) : ℂ) + ((Real.cos a * Real.sinh b : ℝ) : ℂ) * Complex.I := by
    rw [Complex.sin_add_mul_I]
    push_cast
    rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  have hn : ‖Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2
      = (Real.sin a * Real.cosh b)^2 + (Real.cos a * Real.sinh b)^2 := by
    rw [he, Complex.sq_norm, Complex.normSq_add_mul_I]
  have hs0 : 0 ≤ Real.sinh b := Real.sinh_nonneg_iff.mpr hb
  have hc : Real.cosh b ^ 2 = Real.sinh b ^ 2 + 1 := Real.cosh_sq b
  have hsc : Real.sin a ^ 2 + Real.cos a ^ 2 = 1 := Real.sin_sq_add_cos_sq a
  have hsq : Real.sinh b ^ 2 ≤ ‖Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 := by
    rw [hn]
    nlinarith [sq_nonneg (Real.sin a)]
  exact (pow_le_pow_iff_left₀ hs0 (norm_nonneg _) two_ne_zero).mp hsq

theorem gamma_quarter_product (y : ℝ) (hy : 0 < y) :
    ‖Complex.Gamma (1/4 + (y : ℂ) * Complex.I)‖ * ‖Complex.Gamma (3/4 + (y : ℂ) * Complex.I)‖
      ≤ Real.pi / Real.sinh (Real.pi * y) := by
  set z : ℂ := 1/4 + (y : ℂ) * Complex.I with hz
  have hconj : ‖Complex.Gamma (3/4 + (y : ℂ) * Complex.I)‖ = ‖Complex.Gamma (1 - z)‖ := by
    have : (1 - z) = (starRingEnd ℂ) (3/4 + (y : ℂ) * Complex.I) := by
      rw [hz]
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_div₀, map_ofNat, map_one]
      ring
    rw [this, Complex.Gamma_conj, Complex.norm_conj]
  rw [hconj, ← norm_mul, Complex.Gamma_mul_Gamma_one_sub, norm_div]
  have hpz : (Real.pi : ℂ) * z = ((Real.pi / 4 : ℝ) : ℂ) + ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
    rw [hz]; push_cast; ring
  rw [hpz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hsp : 0 < Real.sinh (Real.pi * y) := Real.sinh_pos_iff.mpr (by positivity)
  exact div_le_div_of_nonneg_left Real.pi_pos.le hsp (norm_sin_ge_sinh _ _ (by positivity))


theorem gamma_quarter_ratio : ∃ K : ℝ, ∀ y : ℝ,
    ‖Complex.Gamma (1/4 + (y : ℂ) * Complex.I)‖ ≤ K * ‖Complex.Gamma (3/4 + (y : ℂ) * Complex.I)‖ := by
  set I0 : ℝ := ∫ x in (0:ℝ)..1, ‖(x : ℂ) ^ ((1/4 : ℂ) - 1) * (1 - (x : ℂ)) ^ ((1/2 : ℂ) - 1)‖
  have hG2 : Complex.Gamma (1/2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hG2n : 0 < ‖Complex.Gamma (1/2)‖ := norm_pos_iff.mpr hG2
  refine ⟨I0 / ‖Complex.Gamma (1/2)‖, fun y => ?_⟩
  set s : ℂ := 1/4 + (y : ℂ) * Complex.I with hs
  have hsre : 0 < s.re := by rw [hs]; simp
  have hβ := Complex.Gamma_mul_Gamma_eq_betaIntegral hsre (show 0 < (1/2 : ℂ).re by norm_num)
  have hsum : s + 1/2 = 3/4 + (y : ℂ) * Complex.I := by rw [hs]; ring
  rw [hsum] at hβ
  have hB : ‖Complex.betaIntegral s (1/2)‖ ≤ I0 := by
    unfold Complex.betaIntegral
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (le_of_eq ?_)
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    simp only
    rw [norm_mul, norm_mul]
    congr 1
    rcases eq_or_lt_of_le hx.1 with h0 | h0
    · subst h0
      have h1 : s - 1 ≠ 0 := by
        intro e; have := congrArg Complex.re e; rw [hs] at this; simp at this; norm_num at this
      have h2 : (1/4 : ℂ) - 1 ≠ 0 := by norm_num
      rw [Complex.ofReal_zero, Complex.zero_cpow h1, Complex.zero_cpow h2]
    · rw [Complex.norm_cpow_eq_rpow_re_of_pos h0, Complex.norm_cpow_eq_rpow_re_of_pos h0]
      congr 1
      rw [hs]; simp
  have hmain : ‖Complex.Gamma s‖ * ‖Complex.Gamma (1/2)‖
      ≤ ‖Complex.Gamma (3/4 + (y : ℂ) * Complex.I)‖ * I0 := by
    rw [← norm_mul, hβ, norm_mul]
    exact mul_le_mul_of_nonneg_left hB (norm_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hG2n]
  linarith [mul_comm I0 ‖Complex.Gamma (3/4 + (y : ℂ) * Complex.I)‖]

lemma gammaR_diffAt {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Complex.Gammaℝ s := by
  have h1 : DifferentiableAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) s :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (s / 2)) s := by
    refine DifferentiableAt.comp (g := Complex.Gamma) (f := fun s : ℂ => s / 2) s ?_ (by fun_prop)
    refine Complex.differentiableAt_Gamma _ (fun m hm => ?_)
    have := congrArg Complex.re hm
    simp at this
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have e : Complex.Gammaℝ = fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) :=
    funext Complex.Gammaℝ_def
  rw [e]; exact h1.mul h2


theorem sinh_ge_exp_div_four (x : ℝ) (hx : 1 ≤ x) : Real.exp x / 4 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h2 : 2 ≤ Real.exp x := by
    have := Real.add_one_le_exp x
    linarith
  have hpos := Real.exp_pos (-x)
  nlinarith

theorem gamma_quarter_decay : ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y →
    ‖Complex.Gamma (1/4 + (y : ℂ) * Complex.I)‖ ≤ C * Real.exp (-(Real.pi/2) * y) := by
  obtain ⟨K, hK⟩ := gamma_quarter_ratio
  have hKpos : 0 ≤ K := by
    have h := hK 0
    have hb : 0 < ‖Complex.Gamma (3/4 + ((0:ℝ) : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by norm_num))
    by_contra hneg
    push_neg at hneg
    have : K * ‖Complex.Gamma (3/4 + ((0:ℝ) : ℂ) * Complex.I)‖ < 0 := mul_neg_of_neg_of_pos hneg hb
    linarith [norm_nonneg (Complex.Gamma (1/4 + ((0:ℝ) : ℂ) * Complex.I))]
  refine ⟨Real.sqrt (4 * K * Real.pi), fun y hy => ?_⟩
  set a := ‖Complex.Gamma (1/4 + (y : ℂ) * Complex.I)‖
  set b := ‖Complex.Gamma (3/4 + (y : ℂ) * Complex.I)‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hab := gamma_quarter_product y (by linarith)
  have hpy : 1 ≤ Real.pi * y := by nlinarith [Real.pi_gt_three]
  have hsh := sinh_ge_exp_div_four _ hpy
  have hepos := Real.exp_pos (Real.pi * y)
  have hsp : 0 < Real.sinh (Real.pi * y) := by linarith
  have hab2 : a * b ≤ 4 * Real.pi * Real.exp (-(Real.pi * y)) := by
    refine hab.trans ?_
    rw [div_le_iff₀ hsp]
    have : Real.exp (-(Real.pi * y)) * Real.exp (Real.pi * y) = 1 := by rw [← Real.exp_add]; simp
    have hm := mul_le_mul_of_nonneg_left hsh
      (show 0 ≤ 4 * Real.pi * Real.exp (-(Real.pi * y)) by positivity)
    have : 4 * Real.pi * Real.exp (-(Real.pi * y)) * (Real.exp (Real.pi * y) / 4) = Real.pi := by
      rw [show 4 * Real.pi * Real.exp (-(Real.pi * y)) * (Real.exp (Real.pi * y) / 4)
        = Real.pi * (Real.exp (-(Real.pi * y)) * Real.exp (Real.pi * y)) by ring, this, mul_one]
    linarith
  have hsq : a ^ 2 ≤ (Real.sqrt (4 * K * Real.pi) * Real.exp (-(Real.pi/2) * y)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    have he : ((2:ℕ):ℝ) * (-(Real.pi/2) * y) = -(Real.pi * y) := by push_cast; ring
    rw [he]
    have h1 : a * a ≤ a * (K * b) := mul_le_mul_of_nonneg_left (hK y) ha
    have h2 : K * (a * b) ≤ K * (4 * Real.pi * Real.exp (-(Real.pi * y))) :=
      mul_le_mul_of_nonneg_left hab2 hKpos
    nlinarith
  exact (pow_le_pow_iff_left₀ ha (by positivity) two_ne_zero).mp hsq

theorem gammaR_line_decay : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
    ‖Complex.Gammaℝ (1/2 + (t : ℂ) * Complex.I)‖ ≤ C * Real.exp (-(Real.pi/4) * t) := by
  obtain ⟨C1, hC1⟩ := gamma_quarter_decay
  have hcont : ContinuousOn (fun t : ℝ => Complex.Gammaℝ (1/2 + (t : ℂ) * Complex.I)) (Set.Icc 0 2) :=
    fun t _ => (ContinuousAt.comp (g := Complex.Gammaℝ)
      (gammaR_diffAt (by simp)).continuousAt (by fun_prop)).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max C1 (M * Real.exp (Real.pi/2)), fun t ht => ?_⟩
  rcases le_or_gt t 2 with h2 | h2
  · have hb := hM t ⟨ht, h2⟩
    have hM0 : 0 ≤ M := (norm_nonneg _).trans hb
    have he : Real.exp (-(Real.pi/2)) ≤ Real.exp (-(Real.pi/4) * t) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have hee : Real.exp (Real.pi/2) * Real.exp (-(Real.pi/2)) = 1 := by rw [← Real.exp_add]; simp
    calc ‖Complex.Gammaℝ (1/2 + (t : ℂ) * Complex.I)‖ ≤ M := hb
      _ = M * Real.exp (Real.pi/2) * Real.exp (-(Real.pi/2)) := by rw [mul_assoc, hee, mul_one]
      _ ≤ M * Real.exp (Real.pi/2) * Real.exp (-(Real.pi/4) * t) := by gcongr
      _ ≤ max C1 (M * Real.exp (Real.pi/2)) * Real.exp (-(Real.pi/4) * t) := by
        gcongr; exact le_max_right _ _
  · have hy : (1:ℝ) ≤ t / 2 := by linarith
    have hg := hC1 (t/2) hy
    rw [Complex.Gammaℝ_def]
    have hhalf : (1/2 + (t : ℂ) * Complex.I) / 2 = 1/4 + ((t/2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hhalf, norm_mul]
    have hp : ‖(Real.pi : ℂ) ^ (-(1/2 + (t : ℂ) * Complex.I) / 2)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
      simp; norm_num
    have he : Real.exp (-(Real.pi/2) * (t/2)) = Real.exp (-(Real.pi/4) * t) := by congr 1; ring
    rw [he] at hg
    have hC10 : 0 ≤ C1 * Real.exp (-(Real.pi/4) * t) := (norm_nonneg _).trans hg
    calc ‖(Real.pi : ℂ) ^ (-(1/2 + (t : ℂ) * Complex.I) / 2)‖ * ‖Complex.Gamma (1/4 + ((t/2 : ℝ) : ℂ) * Complex.I)‖
        ≤ 1 * (C1 * Real.exp (-(Real.pi/4) * t)) := mul_le_mul hp hg (norm_nonneg _) zero_le_one
      _ = C1 * Real.exp (-(Real.pi/4) * t) := one_mul _
      _ ≤ max C1 (M * Real.exp (Real.pi/2)) * Real.exp (-(Real.pi/4) * t) := by
        gcongr; exact le_max_left _ _

#print axioms sinh_ge_exp_div_four
#print axioms gamma_quarter_decay
#print axioms gammaR_line_decay
