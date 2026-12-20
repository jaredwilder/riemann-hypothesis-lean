import Mathlib

-- Stage C1: each Euler factor, in von Mangoldt form.
-- -log(1 - p^-s) = sum_{k>=1} Lambda(p^k)/log(p^k) * (p^k)^-s  for every prime p and real s > 0.
theorem RM48_euler_factor_log (p : ℕ) (hp : p.Prime) (s : ℝ) (hs : 0 < s) :
    HasSum (fun k : ℕ => ArithmeticFunction.vonMangoldt (p ^ (k + 1)) /
        Real.log ((p ^ (k + 1) : ℕ) : ℝ) * (((p ^ (k + 1) : ℕ) : ℝ) ^ (-s)))
      (-Real.log (1 - (p:ℝ) ^ (-s))) := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ) ≤ p := by linarith
  have hx0 : 0 < (p:ℝ) ^ (-s) := Real.rpow_pos_of_pos (by linarith) _
  have hx1 : (p:ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := (p:ℝ) ^ (-s))
    (by rw [abs_lt]; constructor <;> linarith)
  convert h using 1
  funext k
  have hl : Real.log p ≠ 0 := (Real.log_pos hp1).ne'
  have e1 : ((p:ℝ) ^ (k + 1)) ^ (-s) = ((p:ℝ) ^ (-s)) ^ (k + 1) := by
    rw [← Real.rpow_natCast_mul hp0, ← Real.rpow_mul_natCast hp0, mul_comm]
  rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
    ArithmeticFunction.vonMangoldt_apply_prime hp]
  push_cast
  rw [Real.log_pow, e1]
  push_cast
  field_simp


noncomputable def RM49f (s : ℝ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) * ((n : ℝ) ^ (-s))

theorem RM49_nonneg (s : ℝ) (n : ℕ) : 0 ≤ RM49f s n := by
  unfold RM49f
  apply mul_nonneg
  · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg n)
  · exact Real.rpow_nonneg (Nat.cast_nonneg n) _

theorem RM49_le (s : ℝ) (n : ℕ) : RM49f s n ≤ (n : ℝ) ^ (-s) := by
  unfold RM49f
  have hr : 0 ≤ (n : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hq : ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ≤ 1 := by
    rcases (Real.log_natCast_nonneg n).lt_or_eq with h | h
    · rw [div_le_one h]; exact ArithmeticFunction.vonMangoldt_le_log
    · rw [← h, div_zero]; norm_num
  calc ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) * (n : ℝ) ^ (-s)
      ≤ 1 * (n : ℝ) ^ (-s) := mul_le_mul_of_nonneg_right hq hr
    _ = (n : ℝ) ^ (-s) := one_mul _

-- Stage C2: the Dirichlet series sum_n Lambda(n)/log(n) * n^-s equals sum_p -log(1 - p^-s) (= log zeta(s)), s > 1.
theorem RM49_dirichlet_eq_log_euler (s : ℝ) (hs : 1 < s) :
    ∑' n : ℕ, RM49f s n = ∑' p : Nat.Primes, -Real.log (1 - ((p : ℕ) : ℝ) ^ (-s)) := by
  have hsum : Summable (RM49f s) := by
    apply Summable.of_nonneg_of_le (RM49_nonneg s) (RM49_le s)
    exact Real.summable_nat_rpow.mpr (by linarith)
  have hsupp : Function.support (RM49f s) ⊆ {n | IsPrimePow n} := by
    intro n hn
    simp only [Function.mem_support] at hn
    apply ArithmeticFunction.vonMangoldt_ne_zero_iff.mp
    intro h0; apply hn; unfold RM49f; rw [h0]; simp
  rw [tsum_eq_tsum_primes_of_support_subset_prime_powers hsum hsupp]
  apply tsum_congr
  intro p
  have h := (RM48_euler_factor_log (p : ℕ) p.prop s (by linarith)).tsum_eq
  rw [← h]
  apply tsum_congr
  intro k
  unfold RM49f
  push_cast
  rfl


open Filter Topology

theorem RM52h_real_residue :
    Tendsto (fun σ : ℝ => (σ : ℂ) * riemannZeta ((1 + σ : ℝ) : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hcont : Continuous (fun σ : ℝ => ((1 + σ : ℝ) : ℂ)) := by
    fun_prop
  have hφ0 : Tendsto (fun σ : ℝ => ((1 + σ : ℝ) : ℂ)) (𝓝 0) (𝓝 1) := by
    have h := hcont.tendsto 0
    simpa using h
  have hφ : Tendsto (fun σ : ℝ => ((1 + σ : ℝ) : ℂ)) (𝓝[Set.Ioi 0] 0) (𝓝[({(1:ℂ)}ᶜ : Set ℂ)] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hφ0.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσpos : (0:ℝ) < σ := hσ
    show ((1 + σ : ℝ) : ℂ) ∈ ({(1:ℂ)}ᶜ : Set ℂ)
    intro h
    have h0 : ((1 + σ : ℝ) : ℂ) = 1 := Set.mem_singleton_iff.mp h
    have h' : (1 + σ : ℝ) = 1 := by exact_mod_cast h0
    linarith
  have hζ := tendsto_riemannZeta_sub_one_div.comp hφ
  have hσ0 : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    simpa using h
  have h3 := hσ0.mul hζ
  rw [zero_mul] at h3
  have h4 := h3.add_const 1
  rw [zero_add] at h4
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσpos : (0:ℝ) < σ := hσ
  have hne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσpos.ne'
  have key : ((1 + σ : ℝ) : ℂ) - 1 = (σ : ℂ) := by
    push_cast
    ring
  show (σ : ℂ) * (riemannZeta ((1 + σ : ℝ) : ℂ) - 1 / (((1 + σ : ℝ) : ℂ) - 1)) + 1
      = (σ : ℂ) * riemannZeta ((1 + σ : ℝ) : ℂ)
  rw [key, mul_sub, mul_one_div_cancel hne]
  ring

-- Bonus: log form for real zeta. Real part of sigma * zeta(1+sigma) -> 1, so log(re zeta) + log sigma -> 0.
theorem RM52h_real_log_residue :
    Tendsto (fun σ : ℝ => Real.log (riemannZeta ((1 + σ : ℝ) : ℂ)).re + Real.log σ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hre : Tendsto (fun σ : ℝ => σ * (riemannZeta ((1 + σ : ℝ) : ℂ)).re) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h := (Complex.continuous_re.tendsto (1:ℂ)).comp RM52h_real_residue
    rw [Complex.one_re] at h
    refine h.congr' ?_
    filter_upwards with σ
    simp
  have hpos : ∀ᶠ σ in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < σ * (riemannZeta ((1 + σ : ℝ) : ℂ)).re :=
    hre.eventually (lt_mem_nhds zero_lt_one)
  have hlog := ((Real.continuousAt_log one_ne_zero).tendsto).comp hre
  rw [Real.log_one] at hlog
  refine hlog.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hpos] with σ hσ hp
  have hσpos : (0:ℝ) < σ := hσ
  have hr : 0 < (riemannZeta ((1 + σ : ℝ) : ℂ)).re := by
    by_contra hc
    push_neg at hc
    nlinarith
  show Real.log (σ * (riemannZeta ((1 + σ : ℝ) : ℂ)).re)
      = Real.log (riemannZeta ((1 + σ : ℝ) : ℂ)).re + Real.log σ
  rw [Real.log_mul hσpos.ne' hr.ne']
  ring


/-! RM56c round 1: the Euler/zeta side of the Abelian comparison, in real form. -/

theorem RM56c_exp_euler (s : ℝ) (hs : 1 < s) :
    Real.exp (∑' p : Nat.Primes, -Real.log (1 - ((p : ℕ) : ℝ) ^ (-s))) =
      (riemannZeta (s : ℂ)).re := by
  have h := riemannZeta_eulerProduct_exp_log (s := (s : ℂ)) (by simpa using hs)
  have hterm : ∀ p : Nat.Primes, -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-(s : ℂ))) =
      ((-Real.log (1 - ((p : ℕ) : ℝ) ^ (-s)) : ℝ) : ℂ) := by
    intro p
    have hp1 : (1:ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
    have hx1 : ((p : ℕ) : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
    have hc : ((p : ℕ) : ℂ) ^ (-(s : ℂ)) = ((((p : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by positivity)]; push_cast; ring_nf
    rw [hc, show (1 : ℂ) - ((((p : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ) = ((1 - ((p : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_log (by linarith)]
    push_cast; ring
  simp_rw [hterm] at h
  rw [← Complex.ofReal_tsum, ← Complex.ofReal_exp] at h
  rw [← h, Complex.ofReal_re]

theorem RM56c_dirichlet_eq_log_zeta (s : ℝ) (hs : 1 < s) :
    ∑' n : ℕ, RM49f s n = Real.log (riemannZeta (s : ℂ)).re := by
  rw [RM49_dirichlet_eq_log_euler s hs, ← RM56c_exp_euler s hs, Real.log_exp]

/-- Euler side: sum_n Λ(n)/log n · n^-(1+σ) + log σ → 0 as σ → 0+. -/
theorem RM56c_euler_side :
    Tendsto (fun σ : ℝ => (∑' n : ℕ, RM49f (1 + σ) n) + Real.log σ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  refine RM52h_real_log_residue.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ0 : (0:ℝ) < σ := hσ
  rw [RM56c_dirichlet_eq_log_zeta (1 + σ) (by linarith)]

#print axioms RM56c_euler_side
