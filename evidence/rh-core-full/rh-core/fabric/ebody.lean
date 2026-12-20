
/-- Decay input on the critical line (true: Stirling + convexity bound for ζ). -/
def XiDecay : Prop := ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → |Xi t| ≤ C * (1 + t) * Real.exp (-(Real.pi/4) * t)

theorem cosh_le_exp_of_nonneg (x : ℝ) (hx : 0 ≤ x) : Real.cosh x ≤ Real.exp x := by
  rw [Real.cosh_eq]
  have : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

theorem one_add_pow_le (t δ : ℝ) (ht : 0 ≤ t) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (k : ℕ) :
    (1 + t)^k ≤ (δ⁻¹)^k * Real.exp (k * δ * t) := by
  have h1 : 1 + t ≤ δ⁻¹ * Real.exp (δ * t) := by
    have he : 1 + δ * t ≤ Real.exp (δ * t) := by linarith [Real.add_one_le_exp (δ * t)]
    rw [le_inv_mul_iff₀ hδ]
    nlinarith
  calc (1 + t)^k ≤ (δ⁻¹ * Real.exp (δ * t))^k := pow_le_pow_left₀ (by linarith) h1 k
    _ = (δ⁻¹)^k * Real.exp (k * δ * t) := by
      rw [mul_pow, ← Real.exp_nat_mul]; ring_nf

theorem moments_integrable_of_decay (hD : XiDecay) :
    ∀ n : ℕ, ∀ α ∈ Ico 0 (Real.pi/4),
      IntegrableOn (fun t => t^(2*n) * (hw α t * Xi t)) (Ioi 0) := by
  obtain ⟨C, hC⟩ := hD
  intro n α hα
  have hC0 : 0 ≤ C := by
    have := hC 0 le_rfl
    simp at this
    linarith [abs_nonneg (Xi 0)]
  set ε := Real.pi/4 - α with hε
  have hε0 : 0 < ε := by linarith [hα.2]
  have hε1 : ε ≤ 1 := by linarith [Real.pi_le_four, hα.1]
  set k : ℕ := 2*n + 3 with hk
  have hk0 : (0:ℝ) < k := by positivity
  have hk3 : (3:ℝ) ≤ k := by simp only [hk]; push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  set δ := ε / (2 * k) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]; linarith
  have hkδ : (k:ℝ) * δ = ε / 2 := by rw [hδ]; field_simp
  have hG : IntegrableOn (fun t => C * (δ⁻¹)^k * Real.exp (-(ε/2) * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (by linarith)).const_mul _
  have hcont : Continuous (fun t => t^(2*n) * (hw α t * Xi t)) := by
    unfold hw; exact (continuous_pow _).mul ((by fun_prop : Continuous fun t : ℝ =>
      (t^2 + 1/4) * Real.cosh (α * t)).mul Xi_continuous)
  refine hG.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ht0, hw, abs_of_pos (by have := Real.cosh_pos (α * t); positivity)]
  have hcosh : Real.cosh (α * t) ≤ Real.exp (α * t) :=
    cosh_le_exp_of_nonneg _ (mul_nonneg hα.1 ht0)
  have hX := hC t ht0
  have hexp : Real.exp (α * t) * Real.exp (-(Real.pi/4) * t) = Real.exp (-ε * t) := by
    rw [← Real.exp_add]; congr 1; rw [hε]; ring
  have hexp2 : Real.exp (k * δ * t) * Real.exp (-ε * t) = Real.exp (-(ε/2) * t) := by
    rw [← Real.exp_add, hkδ]; congr 1; ring
  have hpow := one_add_pow_le t δ ht0 hδ0 hδ1 k
  calc t^(2*n) * ((t^2 + 1/4) * Real.cosh (α * t) * |Xi t|)
      ≤ (1+t)^(2*n) * ((1+t)^2 * Real.exp (α * t) * (C * (1 + t) * Real.exp (-(Real.pi/4) * t))) := by
        gcongr
        · linarith
        · nlinarith
    _ = C * (1+t)^k * (Real.exp (α * t) * Real.exp (-(Real.pi/4) * t)) := by rw [hk]; ring
    _ = C * (1+t)^k * Real.exp (-ε * t) := by rw [hexp]
    _ ≤ C * ((δ⁻¹)^k * Real.exp (k * δ * t)) * Real.exp (-ε * t) := by gcongr
    _ = C * (δ⁻¹)^k * (Real.exp (k * δ * t) * Real.exp (-ε * t)) := by ring
    _ = C * (δ⁻¹)^k * Real.exp (-(ε/2) * t) := by rw [hexp2]

/-- Sign-alternation input (Hardy's theta-boundary computation). -/
def HardySignInput : Prop :=
  ∀ N : ℕ, (∃ n ≥ N, ∃ α ∈ Ico 0 (Real.pi/4), ∫ t in Ioi 0, t^(2*n) * (hw α t * Xi t) < 0) ∧
           (∃ n ≥ N, ∃ α ∈ Ico 0 (Real.pi/4), 0 < ∫ t in Ioi 0, t^(2*n) * (hw α t * Xi t))

theorem hardy_of_decay_and_sign (hD : XiDecay) (hS : HardySignInput) :
    Set.Infinite {t : ℝ | riemannZeta (1/2 + t * Complex.I) = 0} :=
  hardy_of_moment_input ⟨moments_integrable_of_decay hD, hS⟩

#print axioms cosh_le_exp_of_nonneg
#print axioms one_add_pow_le
#print axioms moments_integrable_of_decay
#print axioms hardy_of_decay_and_sign
