import Mathlib

open Finset

-- Mertens bridge, step 1: Abel summation with the theta weights c k = log k on primes, f(t) = 1/t, from 2 to b.
theorem RM17_mertens_abel (b : ℝ) (hb : 2 ≤ b) :
    ∑ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (fun t : ℝ => 1 / t) k * (if k.Prime then Real.log k else 0) =
      (1 / b) * (∑ k ∈ Icc 0 ⌊b⌋₊, (if k.Prime then Real.log k else 0)) -
      (1 / 2) * (∑ k ∈ Icc 0 ⌊(2:ℝ)⌋₊, (if k.Prime then Real.log k else 0)) -
      ∫ t in Set.Ioc (2:ℝ) b, deriv (fun t : ℝ => 1 / t) t *
        ∑ k ∈ Icc 0 ⌊t⌋₊, (if k.Prime then Real.log k else 0) := by
  have hdiff : ∀ t ∈ Set.Icc (2:ℝ) b, DifferentiableAt ℝ (fun t : ℝ => 1 / t) t := by
    intro t ht
    have : t ≠ 0 := by linarith [ht.1]
    exact (differentiableAt_const _).div differentiableAt_id this
  have hint : MeasureTheory.IntegrableOn (deriv (fun t : ℝ => 1 / t)) (Set.Icc (2:ℝ) b) := by
    have hcont : ContinuousOn (deriv (fun t : ℝ => 1 / t)) (Set.Icc (2:ℝ) b) := by
      have heq : Set.EqOn (deriv (fun t : ℝ => 1 / t)) (fun t => -(t ^ 2)⁻¹) (Set.Icc (2:ℝ) b) := by
        intro t ht
        have : t ≠ 0 := by linarith [ht.1]
        simp only [one_div]
        rw [deriv_inv]
      refine ContinuousOn.congr ?_ heq
      apply ContinuousOn.neg
      apply ContinuousOn.inv₀ (continuousOn_pow 2)
      intro t ht
      have : t ≠ 0 := by linarith [ht.1]
      positivity
    exact hcont.integrableOn_Icc
  exact sum_mul_eq_sub_sub_integral_mul (fun k : ℕ => if k.Prime then Real.log k else 0)
    (by norm_num) hb hdiff hint


-- Mertens' first theorem, upper half, whole: sum over primes 2 < p <= b of (log p)/p <= K (1 + log(b/2)), K = log 4 + 4.
theorem RM17c_mertens_first_upper (b : ℝ) (hb : 2 ≤ b) :
    ∑ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (fun t : ℝ => 1 / t) k * (if k.Prime then Real.log k else 0)
      ≤ (Real.log 4 + 4) * (1 + Real.log (b / 2)) := by
  set K : ℝ := Real.log 4 + 4 with hK
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hK0 : 0 ≤ K := by rw [hK]; linarith
  have hS : ∀ t : ℝ, (∑ k ∈ Icc 0 ⌊t⌋₊, (if k.Prime then Real.log k else 0)) = Chebyshev.theta t := by
    intro t
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  have hθ : ∀ t : ℝ, 0 ≤ t → Chebyshev.theta t ≤ K * t := fun t ht =>
    (Chebyshev.theta_le_psi t).trans (Chebyshev.psi_le_const_mul_self ht)
  rw [RM17_mertens_abel b hb, hS b, hS 2]
  have hb0 : 0 < b := by linarith
  have h1 : (1 / b) * Chebyshev.theta b ≤ K := by
    have := hθ b hb0.le
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hb0]
    linarith
  have h2 : 0 ≤ (1 / 2) * Chebyshev.theta 2 := by
    have := Chebyshev.theta_nonneg 2
    positivity
  have hderiv : ∀ t : ℝ, t ≠ 0 → deriv (fun t : ℝ => 1 / t) t = -(t ^ 2)⁻¹ := by
    intro t ht
    simp only [one_div]
    rw [deriv_inv]
  have hint : MeasureTheory.IntegrableOn (deriv (fun t : ℝ => 1 / t)) (Set.Icc (2:ℝ) b) := by
    have hcont : ContinuousOn (deriv (fun t : ℝ => 1 / t)) (Set.Icc (2:ℝ) b) := by
      have heq : Set.EqOn (deriv (fun t : ℝ => 1 / t)) (fun t => -(t ^ 2)⁻¹) (Set.Icc (2:ℝ) b) := by
        intro t ht
        exact hderiv t (by linarith [ht.1])
      refine ContinuousOn.congr ?_ heq
      apply ContinuousOn.neg
      apply ContinuousOn.inv₀ (continuousOn_pow 2)
      intro t ht
      have : t ≠ 0 := by linarith [ht.1]
      positivity
    exact hcont.integrableOn_Icc
  have hgI : MeasureTheory.IntegrableOn
      (fun t => deriv (fun t : ℝ => 1 / t) t * ∑ k ∈ Icc 0 ⌊t⌋₊, (if k.Prime then Real.log k else 0))
      (Set.Ioc (2:ℝ) b) :=
    (integrableOn_mul_sum_Icc (fun k : ℕ => if k.Prime then Real.log k else 0) (by norm_num) hint).mono_set
      Set.Ioc_subset_Icc_self
  have hKI : MeasureTheory.IntegrableOn (fun t : ℝ => K * t⁻¹) (Set.Ioc (2:ℝ) b) := by
    have hc : ContinuousOn (fun t : ℝ => K * t⁻¹) (Set.Icc (2:ℝ) b) := by
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.inv₀ continuousOn_id
      intro t ht
      have : t ≠ 0 := by linarith [ht.1]
      exact this
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hmono : ∫ t in Set.Ioc (2:ℝ) b,
      -(deriv (fun t : ℝ => 1 / t) t * ∑ k ∈ Icc 0 ⌊t⌋₊, (if k.Prime then Real.log k else 0))
      ≤ ∫ t in Set.Ioc (2:ℝ) b, K * t⁻¹ := by
    apply MeasureTheory.setIntegral_mono_on hgI.neg hKI measurableSet_Ioc
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    simp only [Pi.neg_apply]
    rw [hderiv t ht0.ne', hS t]
    have hth := hθ t ht0.le
    have hpos : 0 < t ^ 2 := by positivity
    have : -(-(t ^ 2)⁻¹ * Chebyshev.theta t) = Chebyshev.theta t / t ^ 2 := by
      field_simp
    rw [this, div_le_iff₀ hpos]
    have : K * t⁻¹ * t ^ 2 = K * t := by field_simp
    rw [this]
    exact hth
  have hval : ∫ t in Set.Ioc (2:ℝ) b, K * t⁻¹ = K * Real.log (b / 2) := by
    rw [← intervalIntegral.integral_of_le hb, intervalIntegral.integral_const_mul,
      integral_inv_of_pos (by norm_num) hb0]
  rw [MeasureTheory.integral_neg, hval] at hmono
  linarith [h1, h2, hmono]


-- theta(t) >= log 2 * t - 12 t^(3/4) for t >= 2 (from Mathlib Chebyshev.theta_ge').
theorem RM18b_theta_lower (t : ℝ) (ht : 2 ≤ t) :
    Real.log 2 * t - 12 * t ^ ((3:ℝ)/4) ≤ Chebyshev.theta t := by
  have ht0 : 0 < t := by linarith
  have h0 := Chebyshev.theta_ge' (x := t) (by linarith)
  have hp : 1 ≤ t ^ ((3:ℝ)/4) := Real.one_le_rpow (by linarith) (by norm_num)
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have a1 : Real.log 2 ≤ t ^ ((3:ℝ)/4) := by linarith
  have a2 : Real.log (t + 2) ≤ 3 * t ^ ((3:ℝ)/4) := by
    have h := Real.log_le_rpow_div (x := t + 2) (by linarith) (by norm_num : (0:ℝ) < 3/4)
    have hm : (t + 2) ^ ((3:ℝ)/4) ≤ (2 * t) ^ ((3:ℝ)/4) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    rw [Real.mul_rpow (by norm_num) (by linarith)] at hm
    have h2 : (2:ℝ) ^ ((3:ℝ)/4) ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (3:ℝ)/4 ≤ 1)
      simpa using this
    have hq : 0 ≤ t ^ ((3:ℝ)/4) := by positivity
    have : (2:ℝ) ^ ((3:ℝ)/4) * t ^ ((3:ℝ)/4) ≤ 2 * t ^ ((3:ℝ)/4) := mul_le_mul_of_nonneg_right h2 hq
    have hdiv : (t + 2) ^ ((3:ℝ)/4) / (3/4) = (4/3) * (t + 2) ^ ((3:ℝ)/4) := by ring
    rw [hdiv] at h
    nlinarith
  have a3 : 2 * Real.sqrt t * Real.log t ≤ 8 * t ^ ((3:ℝ)/4) := by
    have h := Real.log_le_rpow_div (x := t) ht0.le (by norm_num : (0:ℝ) < 1/4)
    have hs : Real.sqrt t = t ^ ((1:ℝ)/2) := Real.sqrt_eq_rpow t
    have hadd : t ^ ((1:ℝ)/2) * t ^ ((1:ℝ)/4) = t ^ ((3:ℝ)/4) := by
      rw [← Real.rpow_add ht0]; norm_num
    have hsq : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
    have hdiv : t ^ ((1:ℝ)/4) / (1/4) = 4 * t ^ ((1:ℝ)/4) := by ring
    rw [hdiv] at h
    have : Real.sqrt t * Real.log t ≤ Real.sqrt t * (4 * t ^ ((1:ℝ)/4)) := mul_le_mul_of_nonneg_left h hsq
    rw [hs] at this
    rw [hs]
    have e : t ^ ((1:ℝ)/2) * (4 * t ^ ((1:ℝ)/4)) = 4 * t ^ ((3:ℝ)/4) := by rw [← hadd]; ring
    nlinarith [this, e]
  nlinarith [h0, a1, a2, a3]

-- MERTENS' FIRST THEOREM, LOWER HALF, whole: sum over primes 2 < p <= b of (log p)/p >= log 2 * log(b/2) - 60.
theorem RM18b_mertens_first_lower (b : ℝ) (hb : 2 ≤ b) :
    Real.log 2 * Real.log (b / 2) - 60 ≤
      ∑ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (fun t : ℝ => 1 / t) k * (if k.Prime then Real.log k else 0) := by
  have hS : ∀ t : ℝ, (∑ k ∈ Icc 0 ⌊t⌋₊, (if k.Prime then Real.log k else 0)) = Chebyshev.theta t := by
    intro t
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  rw [RM17_mertens_abel b hb, hS b, hS 2]
  have hb0 : 0 < b := by linarith
  have h1 : 0 ≤ (1 / b) * Chebyshev.theta b := by
    have := Chebyshev.theta_nonneg b; positivity
  have h2 : (1 / 2) * Chebyshev.theta 2 ≤ 7 := by
    have hθ := (Chebyshev.theta_le_psi 2).trans (Chebyshev.psi_le_const_mul_self (by norm_num : (0:ℝ) ≤ 2))
    have hl4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4); linarith
    nlinarith
  have hderiv : ∀ t : ℝ, t ≠ 0 → deriv (fun t : ℝ => 1 / t) t = -(t ^ 2)⁻¹ := by
    intro t ht
    simp only [one_div]
    rw [deriv_inv]
  have hint : MeasureTheory.IntegrableOn (deriv (fun t : ℝ => 1 / t)) (Set.Icc (2:ℝ) b) := by
    have hcont : ContinuousOn (deriv (fun t : ℝ => 1 / t)) (Set.Icc (2:ℝ) b) := by
      have heq : Set.EqOn (deriv (fun t : ℝ => 1 / t)) (fun t => -(t ^ 2)⁻¹) (Set.Icc (2:ℝ) b) := by
        intro t ht
        exact hderiv t (by linarith [ht.1])
      refine ContinuousOn.congr ?_ heq
      apply ContinuousOn.neg
      apply ContinuousOn.inv₀ (continuousOn_pow 2)
      intro t ht
      have : t ≠ 0 := by linarith [ht.1]
      positivity
    exact hcont.integrableOn_Icc
  have hgI : MeasureTheory.IntegrableOn
      (fun t => deriv (fun t : ℝ => 1 / t) t * ∑ k ∈ Icc 0 ⌊t⌋₊, (if k.Prime then Real.log k else 0))
      (Set.Ioc (2:ℝ) b) :=
    (integrableOn_mul_sum_Icc (fun k : ℕ => if k.Prime then Real.log k else 0) (by norm_num) hint).mono_set
      Set.Ioc_subset_Icc_self
  set g : ℝ → ℝ := fun t => Real.log 2 * t⁻¹ - 12 * t ^ (-(5:ℝ)/4) with hgdef
  have hgc : ContinuousOn g (Set.Icc (2:ℝ) b) := by
    apply ContinuousOn.sub
    · apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.inv₀ continuousOn_id
      intro t ht
      have : t ≠ 0 := by linarith [ht.1]
      exact this
    · apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.rpow_const continuousOn_id
      intro t ht
      left
      have : t ≠ 0 := by linarith [ht.1]
      exact this
  have hgI2 : MeasureTheory.IntegrableOn g (Set.Ioc (2:ℝ) b) :=
    hgc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hmono : ∫ t in Set.Ioc (2:ℝ) b, g t ≤ ∫ t in Set.Ioc (2:ℝ) b,
      -(deriv (fun t : ℝ => 1 / t) t * ∑ k ∈ Icc 0 ⌊t⌋₊, (if k.Prime then Real.log k else 0)) := by
    apply MeasureTheory.setIntegral_mono_on hgI2 hgI.neg measurableSet_Ioc
    intro t ht
    have ht2 : 2 ≤ t := ht.1.le
    have ht0 : 0 < t := by linarith
    simp only [Pi.neg_apply]
    rw [hderiv t ht0.ne', hS t]
    have hP := RM18b_theta_lower t ht2
    have hpos : 0 < t ^ 2 := by positivity
    have hneg : -(-(t ^ 2)⁻¹ * Chebyshev.theta t) = Chebyshev.theta t / t ^ 2 := by field_simp
    rw [hneg, le_div_iff₀ hpos]
    have hr : t ^ (-(5:ℝ)/4) * t ^ 2 = t ^ ((3:ℝ)/4) := by
      rw [← Real.rpow_two, ← Real.rpow_add ht0]; norm_num
    have hgt : g t * t ^ 2 = Real.log 2 * t - 12 * (t ^ (-(5:ℝ)/4) * t ^ 2) := by
      simp only [hgdef]; field_simp
    rw [hgt, hr]
    exact hP
  have hval : Real.log 2 * Real.log (b / 2) - 48 ≤ ∫ t in Set.Ioc (2:ℝ) b, g t := by
    rw [← intervalIntegral.integral_of_le hb]
    have hii : IntervalIntegrable (fun t : ℝ => Real.log 2 * t⁻¹) MeasureTheory.volume 2 b := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hb]
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.inv₀ continuousOn_id
      intro t ht
      have : t ≠ 0 := by linarith [ht.1]
      exact this
    have hir : IntervalIntegrable (fun t : ℝ => 12 * t ^ (-(5:ℝ)/4)) MeasureTheory.volume 2 b := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hb]
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.rpow_const continuousOn_id
      intro t ht
      left
      have : t ≠ 0 := by linarith [ht.1]
      exact this
    simp only [hgdef]
    rw [intervalIntegral.integral_sub hii hir, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_inv_of_pos (by norm_num) hb0,
      integral_rpow (Or.inr ⟨by norm_num, Set.notMem_uIcc_of_lt (by norm_num) hb0⟩)]
    have he : (-(5:ℝ)/4) + 1 = -1/4 := by norm_num
    rw [he]
    have hA : 0 ≤ b ^ (-(1:ℝ)/4) := Real.rpow_nonneg hb0.le _
    have hB : (2:ℝ) ^ (-(1:ℝ)/4) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have hB0 : 0 ≤ (2:ℝ) ^ (-(1:ℝ)/4) := Real.rpow_nonneg (by norm_num) _
    have hfold : (-1:ℝ)/4 = -(1:ℝ)/4 := by ring
    rw [hfold]
    have hcalc : (b ^ (-(1:ℝ)/4) - 2 ^ (-(1:ℝ)/4)) / (-(1:ℝ)/4) = -4 * (b ^ (-(1:ℝ)/4) - 2 ^ (-(1:ℝ)/4)) := by
      field_simp
    rw [hcalc]
    nlinarith
  rw [MeasureTheory.integral_neg] at hmono
  linarith [h1, h2, hmono, hval]


noncomputable def RM19c (k : ℕ) : ℝ := (fun t : ℝ => 1 / t) k * (if k.Prime then Real.log k else 0)

theorem RM19_small : ∑ k ∈ Icc 0 2, RM19c k = Real.log 2 / 2 := by
  have hI : (Icc 0 2 : Finset ℕ) = {0, 1, 2} := by decide
  rw [hI]; simp [RM19c, Nat.prime_two]
  all_goals ring

theorem RM19b_partial_ge (t : ℝ) (ht : 2 ≤ t) :
    Real.log 2 / 2 + (Real.log 2 * Real.log (t / 2) - 60) ≤ ∑ k ∈ Icc 0 ⌊t⌋₊, RM19c k := by
  have h2t : 2 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht)
  have hsplit : Icc 0 ⌊t⌋₊ = Icc 0 2 ∪ Ioc 2 ⌊t⌋₊ := by
    ext n; simp only [mem_union, mem_Icc, mem_Ioc]; omega
  have hdisj : Disjoint (Icc 0 2) (Ioc 2 ⌊t⌋₊) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
  rw [hsplit, sum_union hdisj, RM19_small]
  have hlo := RM18b_mertens_first_lower t ht
  rw [Nat.floor_ofNat] at hlo
  have hlo' : Real.log 2 * Real.log (t / 2) - 60 ≤ ∑ k ∈ Ioc 2 ⌊t⌋₊, RM19c k := hlo
  linarith

theorem RM19b_partial_nonneg (t : ℝ) : 0 ≤ ∑ k ∈ Icc 0 ⌊t⌋₊, RM19c k := by
  apply sum_nonneg
  intro k _
  unfold RM19c
  split_ifs
  · exact mul_nonneg (by positivity) (Real.log_natCast_nonneg k)
  · simp

-- Mertens' second theorem, lower half, whole: sum over primes 2 < p <= b of 1/p
-- >= log 2 (log log b - log log 2) - 61/log 2 - 1/2.
theorem RM19b_mertens_second_lower (b : ℝ) (hb : 2 ≤ b) :
    Real.log 2 * (Real.log (Real.log b) - Real.log (Real.log 2)) - 61 / Real.log 2 - 1 / 2 ≤
    ∑ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (fun t : ℝ => (Real.log t)⁻¹) k * RM19c k := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hSL : ∀ t : ℝ, 2 ≤ t → Real.log 2 * Real.log t - 61 ≤ ∑ k ∈ Icc 0 ⌊t⌋₊, RM19c k := by
    intro t ht
    have hp := RM19b_partial_ge t ht
    have hlt : Real.log (t / 2) = Real.log t - Real.log 2 := Real.log_div (by linarith) (by norm_num)
    rw [hlt] at hp
    nlinarith
  have hderiv : ∀ t : ℝ, 1 < t →
      HasDerivAt (fun t : ℝ => (Real.log t)⁻¹) (-(t⁻¹) / (Real.log t) ^ 2) t := by
    intro t ht
    exact (Real.hasDerivAt_log (by linarith : (0:ℝ) < t).ne').inv (Real.log_pos ht).ne'
  have hdiff : ∀ t ∈ Set.Icc (2:ℝ) b, DifferentiableAt ℝ (fun t : ℝ => (Real.log t)⁻¹) t :=
    fun t ht => (hderiv t (by linarith [ht.1])).differentiableAt
  have hc2 : ContinuousOn (fun t : ℝ => t⁻¹ / (Real.log t) ^ 2) (Set.Icc (2:ℝ) b) := by
    apply ContinuousOn.div
    · exact continuousOn_id.inv₀ (fun t ht => (by linarith [ht.1] : (0:ℝ) < t).ne')
    · exact (Real.continuousOn_log.mono (fun t ht => (by linarith [ht.1] : (0:ℝ) < t).ne')).pow 2
    · intro t ht; exact pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
  have hcI : ContinuousOn (fun t : ℝ => t⁻¹ / Real.log t) (Set.Icc (2:ℝ) b) := by
    apply ContinuousOn.div
    · exact continuousOn_id.inv₀ (fun t ht => (by linarith [ht.1] : (0:ℝ) < t).ne')
    · exact Real.continuousOn_log.mono (fun t ht => (by linarith [ht.1] : (0:ℝ) < t).ne')
    · intro t ht; exact (Real.log_pos (by linarith [ht.1])).ne'
  have hint : MeasureTheory.IntegrableOn (deriv (fun t : ℝ => (Real.log t)⁻¹)) (Set.Icc (2:ℝ) b) := by
    have heq : Set.EqOn (deriv (fun t : ℝ => (Real.log t)⁻¹)) (fun t => -(t⁻¹) / (Real.log t) ^ 2)
        (Set.Icc (2:ℝ) b) := fun t ht => (hderiv t (by linarith [ht.1])).deriv
    have hc : ContinuousOn (fun t : ℝ => -(t⁻¹) / (Real.log t) ^ 2) (Set.Icc (2:ℝ) b) := by
      have : (fun t : ℝ => -(t⁻¹) / (Real.log t) ^ 2) = fun t => -(t⁻¹ / (Real.log t) ^ 2) := by
        funext t; ring
      rw [this]; exact hc2.neg
    exact (hc.congr heq).integrableOn_Icc
  have hA := sum_mul_eq_sub_sub_integral_mul RM19c (by norm_num : (0:ℝ) ≤ 2) hb hdiff hint
  rw [hA]
  beta_reduce
  have hlb : 0 < Real.log b := Real.log_pos (by linarith)
  have h1 : 0 ≤ (Real.log b)⁻¹ * ∑ k ∈ Icc 0 ⌊b⌋₊, RM19c k :=
    mul_nonneg (inv_nonneg.mpr hlb.le) (RM19b_partial_nonneg b)
  have h2 : (Real.log 2)⁻¹ * ∑ k ∈ Icc 0 ⌊(2:ℝ)⌋₊, RM19c k = 1 / 2 := by
    rw [Nat.floor_ofNat, RM19_small]; field_simp
  set g : ℝ → ℝ := fun t => Real.log 2 * (t⁻¹ / Real.log t) - 61 * (t⁻¹ / (Real.log t) ^ 2) with hg
  have hgc : ContinuousOn g (Set.Icc (2:ℝ) b) :=
    (continuousOn_const.mul hcI).sub (continuousOn_const.mul hc2)
  have hgI : MeasureTheory.IntegrableOn g (Set.Ioc (2:ℝ) b) :=
    hgc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hfI : MeasureTheory.IntegrableOn
      (fun t => deriv (fun t : ℝ => (Real.log t)⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, RM19c k)
      (Set.Ioc (2:ℝ) b) :=
    (integrableOn_mul_sum_Icc RM19c (by norm_num) hint).mono_set Set.Ioc_subset_Icc_self
  have hmono : ∫ t in Set.Ioc (2:ℝ) b, g t ≤ ∫ t in Set.Ioc (2:ℝ) b,
      -(deriv (fun t : ℝ => (Real.log t)⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, RM19c k) := by
    apply MeasureTheory.setIntegral_mono_on hgI hfI.neg measurableSet_Ioc
    intro t ht
    simp only [Pi.neg_apply]
    have ht1 : 1 < t := by linarith [ht.1]
    rw [(hderiv t ht1).deriv]
    have hL : 0 < Real.log t := Real.log_pos ht1
    have ht0 : 0 < t := by linarith
    have e1 : -(-(t⁻¹) / Real.log t ^ 2 * ∑ k ∈ Icc 0 ⌊t⌋₊, RM19c k)
        = t⁻¹ / Real.log t ^ 2 * (∑ k ∈ Icc 0 ⌊t⌋₊, RM19c k) := by ring
    have e2 : g t = t⁻¹ / Real.log t ^ 2 * (Real.log 2 * Real.log t - 61) := by
      rw [hg]; field_simp <;> ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_left (hSL t ht.1.le) (by positivity)
  have hval : ∫ t in Set.Ioc (2:ℝ) b, g t
      = Real.log 2 * (Real.log (Real.log b) - Real.log (Real.log 2))
        + 61 * ((Real.log b)⁻¹ - (Real.log 2)⁻¹) := by
    have hd : ∀ x ∈ Set.uIcc (2:ℝ) b, HasDerivAt
        (fun x : ℝ => Real.log 2 * Real.log (Real.log x) + 61 * (Real.log x)⁻¹) (g x) x := by
      intro x hx
      rw [Set.uIcc_of_le hb] at hx
      have hx1 : 1 < x := by linarith [hx.1]
      have hA1 := ((Real.hasDerivAt_log (by linarith : (0:ℝ) < x).ne').log
        (Real.log_pos hx1).ne').const_mul (Real.log 2)
      have hA2 := (hderiv x hx1).const_mul (61:ℝ)
      exact (hA1.add hA2).congr_deriv (by rw [hg]; ring)
    have hi : IntervalIntegrable g MeasureTheory.volume 2 b := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hb]; exact hgc
    rw [← intervalIntegral.integral_of_le hb, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    ring
  rw [MeasureTheory.integral_neg, hval] at hmono
  have hinv : 0 ≤ (Real.log b)⁻¹ := inv_nonneg.mpr hlb.le
  have hdiv : 61 / Real.log 2 = 61 * (Real.log 2)⁻¹ := div_eq_mul_inv _ _
  rw [h2]
  nlinarith [h1, hmono, hinv, hdiv]

theorem RM19_partial_le (t : ℝ) (ht : 2 ≤ t) :
    ∑ k ∈ Icc 0 ⌊t⌋₊, RM19c k ≤ Real.log 2 / 2 + (Real.log 4 + 4) * (1 + Real.log (t / 2)) := by
  have h2t : 2 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht)
  have hsplit : Icc 0 ⌊t⌋₊ = Icc 0 2 ∪ Ioc 2 ⌊t⌋₊ := by
    ext n; simp only [mem_union, mem_Icc, mem_Ioc]; omega
  have hdisj : Disjoint (Icc 0 2) (Ioc 2 ⌊t⌋₊) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
  rw [hsplit, sum_union hdisj]
  have hI : (Icc 0 2 : Finset ℕ) = {0, 1, 2} := by decide
  have h02 : ∑ k ∈ Icc 0 2, RM19c k = Real.log 2 / 2 := by
    rw [hI]; simp [RM19c, Nat.prime_two]
    all_goals ring
  have hup := RM17c_mertens_first_upper t ht
  rw [Nat.floor_ofNat] at hup
  have hup' : ∑ k ∈ Ioc 2 ⌊t⌋₊, RM19c k ≤ (Real.log 4 + 4) * (1 + Real.log (t / 2)) := hup
  linarith

theorem RM19_partial_nonneg (t : ℝ) : 0 ≤ ∑ k ∈ Icc 0 ⌊t⌋₊, RM19c k := by
  apply sum_nonneg
  intro k _
  unfold RM19c
  split_ifs
  · exact mul_nonneg (by positivity) (Real.log_natCast_nonneg k)
  · simp

-- Mertens' second theorem, upper half, whole: sum over primes 2 < p <= b of 1/p (written (log p)^-1 * (log p)/p)
-- <= B + B (log log b - log log 2), B = (log 2/2 + K)/log 2 + K, K = log 4 + 4.
theorem RM19_mertens_second_upper (b : ℝ) (hb : 2 ≤ b) :
    ∑ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (fun t : ℝ => (Real.log t)⁻¹) k * RM19c k
      ≤ ((Real.log 2 / 2 + (Real.log 4 + 4)) / Real.log 2 + (Real.log 4 + 4)) *
        (1 + (Real.log (Real.log b) - Real.log (Real.log 2))) := by
  set K : ℝ := Real.log 4 + 4 with hK
  set B : ℝ := (Real.log 2 / 2 + K) / Real.log 2 + K with hB
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hK0 : 0 ≤ K := by rw [hK]; linarith
  have hSB : ∀ t : ℝ, 2 ≤ t → ∑ k ∈ Icc 0 ⌊t⌋₊, RM19c k ≤ B * Real.log t := by
    intro t ht
    have hp := RM19_partial_le t ht
    have hL : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht
    have hlt : Real.log (t / 2) = Real.log t - Real.log 2 := Real.log_div (by linarith) (by norm_num)
    have hA : 0 ≤ Real.log 2 / 2 + K := by positivity
    have key : Real.log 2 / 2 + K ≤ (Real.log 2 / 2 + K) / Real.log 2 * Real.log t := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      nlinarith
    rw [hlt] at hp
    rw [hB]
    nlinarith
  have hderiv : ∀ t : ℝ, 1 < t →
      HasDerivAt (fun t : ℝ => (Real.log t)⁻¹) (-(t⁻¹) / (Real.log t) ^ 2) t := by
    intro t ht
    exact (Real.hasDerivAt_log (by linarith : (0:ℝ) < t).ne').inv (Real.log_pos ht).ne'
  have hdiff : ∀ t ∈ Set.Icc (2:ℝ) b, DifferentiableAt ℝ (fun t : ℝ => (Real.log t)⁻¹) t :=
    fun t ht => (hderiv t (by linarith [ht.1])).differentiableAt
  have hint : MeasureTheory.IntegrableOn (deriv (fun t : ℝ => (Real.log t)⁻¹)) (Set.Icc (2:ℝ) b) := by
    have heq : Set.EqOn (deriv (fun t : ℝ => (Real.log t)⁻¹)) (fun t => -(t⁻¹) / (Real.log t) ^ 2)
        (Set.Icc (2:ℝ) b) := fun t ht => (hderiv t (by linarith [ht.1])).deriv
    have hc : ContinuousOn (fun t : ℝ => -(t⁻¹) / (Real.log t) ^ 2) (Set.Icc (2:ℝ) b) := by
      apply ContinuousOn.div
      · exact (continuousOn_id.inv₀ (fun t ht => (by linarith [ht.1] : (0:ℝ) < t).ne')).neg
      · exact (Real.continuousOn_log.mono (fun t ht => (by linarith [ht.1] : (0:ℝ) < t).ne')).pow 2
      · intro t ht; exact pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
    exact (hc.congr heq).integrableOn_Icc
  have hA := sum_mul_eq_sub_sub_integral_mul RM19c (by norm_num : (0:ℝ) ≤ 2) hb hdiff hint
  rw [hA]
  beta_reduce
  have hb0 : 0 < b := by linarith
  have hlb : 0 < Real.log b := Real.log_pos (by linarith)
  have h1 : (Real.log b)⁻¹ * ∑ k ∈ Icc 0 ⌊b⌋₊, RM19c k ≤ B := by
    rw [inv_mul_le_iff₀ hlb]
    have := hSB b hb
    linarith [mul_comm (Real.log b) B]
  have h2 : 0 ≤ (Real.log 2)⁻¹ * ∑ k ∈ Icc 0 ⌊(2:ℝ)⌋₊, RM19c k :=
    mul_nonneg (inv_nonneg.mpr hl2.le) (RM19_partial_nonneg 2)
  have hgI : MeasureTheory.IntegrableOn
      (fun t => deriv (fun t : ℝ => (Real.log t)⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, RM19c k)
      (Set.Ioc (2:ℝ) b) :=
    (integrableOn_mul_sum_Icc RM19c (by norm_num) hint).mono_set Set.Ioc_subset_Icc_self
  have hcI : ContinuousOn (fun t : ℝ => t⁻¹ / Real.log t) (Set.Icc (2:ℝ) b) := by
    apply ContinuousOn.div
    · exact continuousOn_id.inv₀ (fun t ht => (by linarith [ht.1] : (0:ℝ) < t).ne')
    · exact Real.continuousOn_log.mono (fun t ht => (by linarith [ht.1] : (0:ℝ) < t).ne')
    · intro t ht; exact (Real.log_pos (by linarith [ht.1])).ne'
  have hBI : MeasureTheory.IntegrableOn (fun t : ℝ => B * (t⁻¹ / Real.log t)) (Set.Ioc (2:ℝ) b) :=
    ((continuousOn_const.mul hcI).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hmono : ∫ t in Set.Ioc (2:ℝ) b,
      -(deriv (fun t : ℝ => (Real.log t)⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, RM19c k)
      ≤ ∫ t in Set.Ioc (2:ℝ) b, B * (t⁻¹ / Real.log t) := by
    apply MeasureTheory.setIntegral_mono_on hgI.neg hBI measurableSet_Ioc
    intro t ht
    simp only [Pi.neg_apply]
    have ht1 : 1 < t := by linarith [ht.1]
    rw [(hderiv t ht1).deriv]
    have hL : 0 < Real.log t := Real.log_pos ht1
    have ht0 : 0 < t := by linarith
    have e1 : -(-(t⁻¹) / Real.log t ^ 2 * ∑ k ∈ Icc 0 ⌊t⌋₊, RM19c k)
        = t⁻¹ / Real.log t * ((∑ k ∈ Icc 0 ⌊t⌋₊, RM19c k) / Real.log t) := by ring
    have e2 : B * (t⁻¹ / Real.log t) = t⁻¹ / Real.log t * B := by ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_iff₀ hL]
    linarith [hSB t ht.1.le]
  have hval : ∫ t in Set.Ioc (2:ℝ) b, B * (t⁻¹ / Real.log t)
      = B * (Real.log (Real.log b) - Real.log (Real.log 2)) := by
    have hd2 : ∀ x ∈ Set.uIcc (2:ℝ) b,
        HasDerivAt (fun x : ℝ => Real.log (Real.log x)) (x⁻¹ / Real.log x) x := by
      intro x hx
      rw [Set.uIcc_of_le hb] at hx
      exact (Real.hasDerivAt_log (by linarith [hx.1] : (0:ℝ) < x).ne').log
        (Real.log_pos (by linarith [hx.1])).ne'
    have hi2 : IntervalIntegrable (fun x : ℝ => x⁻¹ / Real.log x) MeasureTheory.volume 2 b := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hb]; exact hcI
    rw [← intervalIntegral.integral_of_le hb, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hi2]
  rw [MeasureTheory.integral_neg, hval] at hmono
  nlinarith [h1, h2, hmono]


-- Termwise Mertens-3 sandwich: 1/x <= log(x/(x-1)) <= 2/x for x >= 2.
theorem RM20_term (x : ℝ) (hx : 2 ≤ x) :
    1 / x ≤ Real.log (x / (x - 1)) ∧ Real.log (x / (x - 1)) ≤ 2 / x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hx1 hx0)
    have hinv : Real.log (x / (x - 1)) = -Real.log ((x - 1) / x) := by
      rw [← Real.log_inv, inv_div]
    have e : (x - 1) / x - 1 = -(1 / x) := by field_simp; ring
    rw [hinv]; linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hx0 hx1)
    have e : x / (x - 1) - 1 = 1 / (x - 1) := by field_simp; ring
    have h2 : 1 / (x - 1) ≤ 2 / x := by
      rw [div_le_div_iff₀ hx1 hx0]; linarith
    linarith

theorem RM20_sum_cmp (b : ℝ) :
    (∑ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (fun t : ℝ => (Real.log t)⁻¹) k * RM19c k
      ≤ ∑ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (if k.Prime then Real.log ((k:ℝ) / ((k:ℝ) - 1)) else 0)) ∧
    (∑ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (if k.Prime then Real.log ((k:ℝ) / ((k:ℝ) - 1)) else 0)
      ≤ ∑ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, 2 * ((fun t : ℝ => (Real.log t)⁻¹) k * RM19c k)) := by
  have key : ∀ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, k.Prime →
      (fun t : ℝ => (Real.log t)⁻¹) k * RM19c k = 1 / (k:ℝ) ∧ (2:ℝ) ≤ k := by
    intro k hk hp
    simp only [mem_Ioc, Nat.floor_ofNat] at hk
    have hk2 : (2:ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    have hl : Real.log k ≠ 0 := (Real.log_pos (by linarith)).ne'
    refine ⟨?_, hk2⟩
    unfold RM19c
    simp only [if_pos hp]
    field_simp
  constructor
  · apply sum_le_sum
    intro k hk
    by_cases hp : k.Prime
    · obtain ⟨e, h2⟩ := key k hk hp
      rw [e, if_pos hp]; exact (RM20_term k h2).1
    · unfold RM19c; simp [hp]
  · apply sum_le_sum
    intro k hk
    by_cases hp : k.Prime
    · obtain ⟨e, h2⟩ := key k hk hp
      rw [e, if_pos hp]
      have := (RM20_term k h2).2
      calc Real.log ((k:ℝ) / ((k:ℝ) - 1)) ≤ 2 / k := this
        _ = 2 * (1 / (k:ℝ)) := by ring
    · unfold RM19c; simp [hp]

-- Mertens' third theorem, log form, both sides: L(b) = sum_{2<p<=b} log(p/(p-1)) = log prod_{2<p<=b} p/(p-1).
theorem RM20_mertens_third_log (b : ℝ) (hb : 2 ≤ b) :
    Real.log 2 * (Real.log (Real.log b) - Real.log (Real.log 2)) - 61 / Real.log 2 - 1 / 2 ≤
      ∑ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (if k.Prime then Real.log ((k:ℝ) / ((k:ℝ) - 1)) else 0) ∧
    ∑ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (if k.Prime then Real.log ((k:ℝ) / ((k:ℝ) - 1)) else 0) ≤
      2 * (((Real.log 2 / 2 + (Real.log 4 + 4)) / Real.log 2 + (Real.log 4 + 4)) *
        (1 + (Real.log (Real.log b) - Real.log (Real.log 2)))) := by
  obtain ⟨c1, c2⟩ := RM20_sum_cmp b
  constructor
  · exact (RM19b_mertens_second_lower b hb).trans c1
  · refine c2.trans ?_
    rw [← Finset.mul_sum]
    have := RM19_mertens_second_upper b hb
    linarith


theorem RM21_log_prod (b : ℝ) :
    Real.log (∏ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (if k.Prime then (k:ℝ) / ((k:ℝ) - 1) else 1)) =
      ∑ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (if k.Prime then Real.log ((k:ℝ) / ((k:ℝ) - 1)) else 0) := by
  rw [Real.log_prod]
  · apply sum_congr rfl; intro k _; split_ifs <;> simp
  · intro k hk
    simp only [mem_Ioc, Nat.floor_ofNat] at hk
    have hk2 : (2:ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    split_ifs
    · exact (div_pos (by linarith) (by linarith)).ne'
    · norm_num

theorem RM21_prod_pos (b : ℝ) :
    0 < ∏ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (if k.Prime then (k:ℝ) / ((k:ℝ) - 1) else 1) := by
  apply prod_pos
  intro k hk
  simp only [mem_Ioc, Nat.floor_ofNat] at hk
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  split_ifs
  · exact div_pos (by linarith) (by linarith)
  · norm_num

-- Mertens' third theorem, product form, both sides:
-- exp(lower) <= prod_{2<p<=b} p/(p-1) <= exp(upper), i.e. the product is between (log b)^(log 2) and (log b)^(2B) up to constants.
theorem RM21_mertens_third_product (b : ℝ) (hb : 2 ≤ b) :
    Real.exp (Real.log 2 * (Real.log (Real.log b) - Real.log (Real.log 2)) - 61 / Real.log 2 - 1 / 2) ≤
      ∏ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (if k.Prime then (k:ℝ) / ((k:ℝ) - 1) else 1) ∧
    ∏ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (if k.Prime then (k:ℝ) / ((k:ℝ) - 1) else 1) ≤
      Real.exp (2 * (((Real.log 2 / 2 + (Real.log 4 + 4)) / Real.log 2 + (Real.log 4 + 4)) *
        (1 + (Real.log (Real.log b) - Real.log (Real.log 2))))) := by
  obtain ⟨h1, h2⟩ := RM20_mertens_third_log b hb
  rw [← RM21_log_prod] at h1 h2
  have hp := RM21_prod_pos b
  constructor
  · rw [← Real.exp_log hp] ; exact Real.exp_le_exp.mpr h1
  · rw [← Real.exp_log hp] ; exact Real.exp_le_exp.mpr h2

theorem RM22_reciprocal_primes_unbounded (M : ℝ) :
    ∃ b : ℝ, 2 ≤ b ∧ M ≤ ∑ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (fun t : ℝ => (Real.log t)⁻¹) k * RM19c k := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set y : ℝ := max 1 ((M + 61 / Real.log 2 + 1 / 2) / Real.log 2 + Real.log (Real.log 2)) with hy
  have hy1 : 1 ≤ y := le_max_left _ _
  have hy2 : (M + 61 / Real.log 2 + 1 / 2) / Real.log 2 + Real.log (Real.log 2) ≤ y := le_max_right _ _
  refine ⟨Real.exp (Real.exp y), ?_, ?_⟩
  · have e1 : (2:ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1:ℝ); linarith
    have e2 : Real.exp 1 ≤ Real.exp y := Real.exp_le_exp.mpr hy1
    have e3 : (1:ℝ) ≤ Real.exp 1 := by linarith
    have e4 : Real.exp 1 ≤ Real.exp (Real.exp 1) := Real.exp_le_exp.mpr (by linarith)
    have e5 : Real.exp (Real.exp 1) ≤ Real.exp (Real.exp y) := Real.exp_le_exp.mpr e2
    linarith
  · have hb2 : (2:ℝ) ≤ Real.exp (Real.exp y) := by
      have e1 : (2:ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1:ℝ); linarith
      have e2 : Real.exp 1 ≤ Real.exp y := Real.exp_le_exp.mpr hy1
      have e4 : Real.exp 1 ≤ Real.exp (Real.exp 1) := Real.exp_le_exp.mpr (by linarith)
      have e5 : Real.exp (Real.exp 1) ≤ Real.exp (Real.exp y) := Real.exp_le_exp.mpr e2
      linarith
    have h := RM19b_mertens_second_lower _ hb2
    rw [Real.log_exp, Real.log_exp] at h
    have key : M + 61 / Real.log 2 + 1 / 2 ≤ Real.log 2 * (y - Real.log (Real.log 2)) := by
      have : (M + 61 / Real.log 2 + 1 / 2) / Real.log 2 ≤ y - Real.log (Real.log 2) := by linarith
      rw [div_le_iff₀ hl2] at this; linarith
    linarith


-- prod_{2<p<=b} p/(p-1) is unbounded: for every M there is b with the partial Euler product at zeta(1) >= M.
theorem RM23_euler_product_unbounded (M : ℝ) :
    ∃ b : ℝ, 2 ≤ b ∧ M ≤ ∏ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (if k.Prime then (k:ℝ) / ((k:ℝ) - 1) else 1) := by
  obtain ⟨b, hb, hM⟩ := RM22_reciprocal_primes_unbounded M
  refine ⟨b, hb, ?_⟩
  have h1 := (RM20_sum_cmp b).1
  have h2 := RM21_log_prod b
  have hp := RM21_prod_pos b
  have hlog : M ≤ Real.log (∏ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (if k.Prime then (k:ℝ) / ((k:ℝ) - 1) else 1)) := by
    rw [h2]; linarith
  have := Real.add_one_le_exp (Real.log (∏ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊b⌋₊, (if k.Prime then (k:ℝ) / ((k:ℝ) - 1) else 1)))
  rw [Real.exp_log hp] at this
  linarith

#print axioms RM23_euler_product_unbounded
