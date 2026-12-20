import Mathlib

set_option maxHeartbeats 4000000

section RMA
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


theorem RM39_theta_big (x : ℝ) (hx : Real.exp 100 ≤ x) : 0.23 * x ≤ Chebyshev.theta x := by
  have h101 : (101:ℝ) ≤ Real.exp 100 := by have := Real.add_one_le_exp (100:ℝ); linarith
  have hx2 : 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hlx : 100 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have h := RM18b_theta_lower x hx2
  have hq : (26:ℝ) ≤ x ^ ((1:ℝ)/4) := by
    rw [Real.rpow_def_of_pos hx0]
    have := Real.add_one_le_exp (Real.log x * (1/4)); linarith
  have hsplit : x ^ ((3:ℝ)/4) * x ^ ((1:ℝ)/4) = x := by
    rw [← Real.rpow_add hx0]; norm_num
  have h34 : 0 ≤ x ^ ((3:ℝ)/4) := Real.rpow_nonneg hx0.le _
  have hb : 26 * x ^ ((3:ℝ)/4) ≤ x := by nlinarith
  have hl2 := mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hx0.le
  linarith

theorem RM39_L_lower (x : ℝ) (hx : Real.exp 100 ≤ x) :
    Real.log x - 3.4 ≤ Real.log (Chebyshev.theta x) := by
  have h101 : (101:ℝ) ≤ Real.exp 100 := by have := Real.add_one_le_exp (100:ℝ); linarith
  have hx0 : 0 < x := by linarith
  have hθ := RM39_theta_big x hx
  have hpos : (0:ℝ) < 0.23 * x := by positivity
  have h1 := Real.log_le_log hpos hθ
  rw [Real.log_mul (by norm_num) hx0.ne'] at h1
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < (0.23:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  norm_num at h
  linarith

theorem RM39_Lpsi_upper (x : ℝ) (hx : 2 ≤ x) :
    Real.log (Chebyshev.psi x) ≤ Real.log x + 4.4 := by
  have hx0 : 0 < x := by linarith
  have hθ := Chebyshev.theta_pos hx
  have hψ0 : 0 < Chebyshev.psi x := lt_of_lt_of_le hθ (Chebyshev.theta_le_psi x)
  have hψ := Chebyshev.psi_le_const_mul_self hx0.le
  have hK : 0 < Real.log 4 + 4 := by have := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num); linarith
  have h1 := Real.log_le_log hψ0 hψ
  rw [Real.log_mul hK.ne' hx0.ne'] at h1
  have h2 := Real.log_le_sub_one_of_pos hK
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h3 := Real.log_two_lt_d9
  linarith

theorem RM39_core (lx L Lψ A c : ℝ) (hlx : 100 ≤ lx) (hc : 20 ≤ c) (hL : lx - 3.4 ≤ L)
    (hLψ : Lψ ≤ lx + 4.4) (hA0 : 0 ≤ A) (hA : A ≤ 4.8) :
    Lψ * lx ^ 2 ≤ L * ((lx - A) * (lx + c)) := by
  have h1 : (lx - 4.8) * (lx + 20) ≤ (lx - A) * (lx + c) := by nlinarith
  have h2 : (lx - 3.4) * ((lx - 4.8) * (lx + 20)) ≤ L * ((lx - A) * (lx + c)) :=
    mul_le_mul hL h1 (by nlinarith) (by linarith)
  have h3 : (lx + 4.4) * lx ^ 2 ≤ (lx - 3.4) * ((lx - 4.8) * (lx + 20)) := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ lx) (by linarith : (0:ℝ) ≤ 7.4 * lx - 147.68)]
  have h4 : Lψ * lx ^ 2 ≤ (lx + 4.4) * lx ^ 2 := mul_le_mul_of_nonneg_right hLψ (sq_nonneg _)
  linarith


-- sigma(lcm(1..N)) = prod over primes p <= N of (1 + p + ... + p^(log_p N)).
theorem RM37_sigma_lcm (N : ℕ) :
    (ArithmeticFunction.sigma 1 (Nat.lcmUpto N) : ℕ) =
      ∏ p ∈ Nat.primesLE N, ∑ k ∈ range (p.log N + 1), p ^ k := by
  rw [Nat.lcmUpto_eq_prod_pow_log]
  rw [ArithmeticFunction.IsMultiplicative.map_prod _ ArithmeticFunction.isMultiplicative_sigma]
  · apply prod_congr rfl
    intro p hp
    exact ArithmeticFunction.sigma_one_apply_prime_pow (Nat.prime_of_mem_primesLE hp)
  · intro p hp q hq hpq
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primesLE hp)
      (Nat.prime_of_mem_primesLE hq)).mpr hpq)

-- per prime: (1 + p + ... + p^a) / p^a >= (p/(p-1)) (1 - 1/N) when N < p^(a+1).
theorem RM37_ratio (p a N : ℕ) (hp : 2 ≤ p) (hN : 1 ≤ N) (hlt : N < p ^ (a + 1)) :
    (p:ℝ) / ((p:ℝ) - 1) * (1 - 1 / (N:ℝ)) ≤ (∑ k ∈ range (a + 1), (p:ℝ) ^ k) / (p:ℝ) ^ a := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp
  have hgeom : (∑ k ∈ range (a + 1), (p:ℝ) ^ k) * ((p:ℝ) - 1) = (p:ℝ) ^ (a + 1) - 1 := by
    rw [geom_sum_mul]
  have hpa : (0:ℝ) < (p:ℝ) ^ a := by positivity
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hlt' : (N:ℝ) < (p:ℝ) ^ (a + 1) := by exact_mod_cast hlt
  have hsub : (0:ℝ) < (p:ℝ) - 1 := by linarith
  rw [le_div_iff₀ hpa]
  have hS : ∑ k ∈ range (a + 1), (p:ℝ) ^ k = ((p:ℝ) ^ (a + 1) - 1) / ((p:ℝ) - 1) := by
    rw [eq_div_iff hsub.ne']; exact hgeom
  rw [hS, pow_succ]
  have e0 : (p:ℝ) / ((p:ℝ) - 1) * (1 - 1 / (N:ℝ)) * (p:ℝ) ^ a
      = (p:ℝ) * (1 - 1 / (N:ℝ)) * (p:ℝ) ^ a / ((p:ℝ) - 1) := by ring
  rw [e0, div_le_div_iff_of_pos_right hsub]
  have e1 : (p:ℝ) * (1 - 1 / (N:ℝ)) * (p:ℝ) ^ a = (p:ℝ) ^ a * p - (p:ℝ) ^ a * p / N := by ring
  have h1 : 1 ≤ (p:ℝ) ^ a * p / N := by
    rw [le_div_iff₀ hN0, one_mul]; rw [pow_succ] at hlt'; linarith
  rw [e1]; linarith


theorem RM38_bernoulli (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) (m : ℕ) : 1 - m * y ≤ (1 - y) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]; push_cast
    have hy : 0 ≤ 1 - y := by linarith
    nlinarith [mul_le_mul_of_nonneg_right ih hy, mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) (mul_nonneg h0 h0)]

-- sigma(n)/n at n = lcm(1..N): >= (1 - pi(N)/N) * prod_{p<=N} p/(p-1).
theorem RM38_sigma_ratio_lcm (N : ℕ) (hN : 1 ≤ N) :
    (1 - (Nat.primeCounting N : ℝ) * (1 / (N:ℝ))) * ∏ p ∈ Nat.primesLE N, (p:ℝ) / ((p:ℝ) - 1) ≤
      (ArithmeticFunction.sigma 1 (Nat.lcmUpto N) : ℝ) / (Nat.lcmUpto N : ℝ) := by
  have hs := congrArg (Nat.cast : ℕ → ℝ) (RM37_sigma_lcm N)
  push_cast at hs
  have hn : (Nat.lcmUpto N : ℝ) = ∏ p ∈ Nat.primesLE N, (p:ℝ) ^ (p.log N) := by
    rw [Nat.lcmUpto_eq_prod_pow_log]; push_cast; rfl
  rw [hs, hn, ← prod_div_distrib]
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hy1 : 1 / (N:ℝ) ≤ 1 := by rw [div_le_one hN0]; exact_mod_cast hN
  have hy0 : 0 ≤ 1 / (N:ℝ) := by positivity
  have hb : ∏ p ∈ Nat.primesLE N, ((p:ℝ) / ((p:ℝ) - 1) * (1 - 1 / (N:ℝ))) ≤
      ∏ p ∈ Nat.primesLE N, (∑ k ∈ range (p.log N + 1), (p:ℝ) ^ k) / (p:ℝ) ^ (p.log N) := by
    apply prod_le_prod
    · intro p hp
      have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
      apply mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
    · intro p hp
      have hpr := Nat.prime_of_mem_primesLE hp
      exact RM37_ratio p (p.log N) N hpr.two_le hN (Nat.lt_pow_succ_log_self hpr.one_lt N)
  rw [prod_mul_distrib, prod_const, Nat.primesLE_card_eq_primeCounting] at hb
  have hP : 0 ≤ ∏ p ∈ Nat.primesLE N, (p:ℝ) / ((p:ℝ) - 1) := by
    apply prod_nonneg; intro p hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    exact div_nonneg (by linarith) (by linarith)
  have hB := RM38_bernoulli (1 / (N:ℝ)) hy0 hy1 (Nat.primeCounting N)
  have := mul_le_mul_of_nonneg_right hB hP
  nlinarith [this, hb]

def RobinBound : Prop := ∀ n : ℕ, 5041 ≤ n →
  ((∑ d ∈ n.divisors, d : ℕ) : ℝ) < Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n)

def Osc (c : ℝ) : Prop := ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧
  (∏ p ∈ Finset.filter Nat.Prime (Finset.range (⌊x⌋₊ + 1)), ((p:ℝ) / ((p:ℝ) - 1))) ≥
    Real.exp Real.eulerMascheroniConstant *
      Real.log (∑ p ∈ Finset.filter Nat.Prime (Finset.range (⌊x⌋₊ + 1)), Real.log p) * (1 + c / Real.log x)


-- ROBIN-CONVERSE PART 3, PROVED for every c >= 20: Nicolas oscillation of size c/log x forces a Robin violation
-- at n = lcm(1..floor x).
theorem RM40_part3_large_c : ∀ c : ℝ, 20 ≤ c → Osc c → ∃ n : ℕ, 5041 ≤ n ∧
    Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) ≤ ((∑ d ∈ n.divisors, d : ℕ) : ℝ) := by
  intro c hc hosc
  obtain ⟨Xπ, hXπ⟩ := Filter.eventually_atTop.mp (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)
  obtain ⟨x, hxX, hP⟩ := hosc (max (max (Real.exp 100) Xπ) 30000)
  have hx100 : Real.exp 100 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxX
  have hxπ : Xπ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxX
  have hx3 : (30000:ℝ) ≤ x := le_trans (le_max_right _ _) hxX
  have hx0 : 0 < x := by linarith
  have hπ := hXπ x hxπ
  set N := ⌊x⌋₊ with hNdef
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN1
  have hNx : (N:ℝ) ≤ x := Nat.floor_le hx0.le
  have hxN : x < N + 1 := Nat.lt_floor_add_one x
  have hN1' : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hx2N : x ≤ 2 * N := by linarith
  set lx := Real.log x with hlxdef
  have hlx : 100 ≤ lx := (Real.le_log_iff_exp_le hx0).mpr hx100
  have hlx0 : 0 < lx := by linarith
  -- prime counting share
  set a : ℝ := (Nat.primeCounting N : ℝ) * (1 / (N:ℝ)) with hadef
  set A : ℝ := a * lx with hAdef
  have hπ' : (Nat.primeCounting N : ℝ) * lx ≤ (Real.log 4 + 1) * x := by
    rw [le_div_iff₀ hlx0] at hπ; exact hπ
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl2 := Real.log_two_lt_d9
  have hA0 : 0 ≤ A := by positivity
  have hA : A ≤ 4.8 := by
    have e : A = (Nat.primeCounting N : ℝ) * lx / N := by rw [hAdef, hadef]; ring
    rw [e, div_le_iff₀ hN0]
    have := mul_le_mul_of_nonneg_right (show Real.log 4 + 1 ≤ 2.3864 by linarith) hx0.le
    linarith
  have ha1 : 0 ≤ 1 - a := by
    have e : a = A / lx := by rw [hAdef]; field_simp
    rw [e]; have : A / lx ≤ 1 := by rw [div_le_one hlx0]; linarith
    linarith
  -- theta and psi
  have hθsum : ∑ p ∈ Finset.filter Nat.Prime (Finset.range (⌊x⌋₊ + 1)), Real.log p = Chebyshev.theta x := by
    rw [Chebyshev.theta_eq_sum_primesLE]; rfl
  rw [hθsum] at hP
  set L := Real.log (Chebyshev.theta x) with hLdef
  have hL := RM39_L_lower x hx100
  set Lψ := Real.log (Chebyshev.psi x) with hLψdef
  have hLψ := RM39_Lpsi_upper x (by linarith)
  have hcore := RM39_core lx L Lψ A c hlx hc hL hLψ hA0 hA
  have hkey : Lψ ≤ (1 - a) * (1 + c / lx) * L := by
    have e : (1 - a) * (1 + c / lx) * L * lx ^ 2 = L * ((lx - A) * (lx + c)) := by
      rw [hAdef]; field_simp <;> ring
    have hl2p : 0 < lx ^ 2 := by positivity
    rw [← e] at hcore
    exact le_of_mul_le_mul_right hcore hl2p
  -- the number n
  refine ⟨Nat.lcmUpto N, ?_, ?_⟩
  · have hψ : Chebyshev.psi x = Real.log (Nat.lcmUpto N : ℝ) := by
      rw [Chebyshev.psi_eq_psi_coe_floor, ← hNdef, Chebyshev.psi_eq_log_lcmUpto]
    have hθ := RM39_theta_big x hx100
    have hψθ := Chebyshev.theta_le_psi x
    have hn0 : (0:ℝ) < Nat.lcmUpto N := by exact_mod_cast Nat.lcmUpto_pos N
    have hexp := Real.add_one_le_exp (Real.log (Nat.lcmUpto N : ℝ))
    rw [Real.exp_log hn0] at hexp
    have : (5041:ℝ) ≤ Nat.lcmUpto N := by linarith
    exact_mod_cast this
  · have hσ := RM38_sigma_ratio_lcm N hN1
    have hn0 : (0:ℝ) < Nat.lcmUpto N := by exact_mod_cast Nat.lcmUpto_pos N
    have hψ : Real.log (Nat.lcmUpto N : ℝ) = Chebyshev.psi x := by
      rw [Chebyshev.psi_eq_psi_coe_floor, ← hNdef, Chebyshev.psi_eq_log_lcmUpto]
    rw [hψ]
    have hsig : (ArithmeticFunction.sigma 1 (Nat.lcmUpto N) : ℝ) =
        ((∑ d ∈ (Nat.lcmUpto N).divisors, d : ℕ) : ℝ) := by
      rw [ArithmeticFunction.sigma_one_apply]
    rw [← hsig]
    have hPeq : ∏ p ∈ Finset.filter Nat.Prime (Finset.range (⌊x⌋₊ + 1)), ((p:ℝ) / ((p:ℝ) - 1)) =
        ∏ p ∈ Nat.primesLE N, (p:ℝ) / ((p:ℝ) - 1) := rfl
    rw [hPeq] at hP
    have hP' := mul_le_mul_of_nonneg_left hP ha1
    have heg : 0 < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
    have hchain : Real.exp Real.eulerMascheroniConstant * Lψ ≤
        (ArithmeticFunction.sigma 1 (Nat.lcmUpto N) : ℝ) / (Nat.lcmUpto N : ℝ) := by
      have h1 : Real.exp Real.eulerMascheroniConstant * Lψ ≤
          Real.exp Real.eulerMascheroniConstant * ((1 - a) * (1 + c / lx) * L) :=
        mul_le_mul_of_nonneg_left hkey heg.le
      have h2 : Real.exp Real.eulerMascheroniConstant * ((1 - a) * (1 + c / lx) * L) =
          (1 - a) * (Real.exp Real.eulerMascheroniConstant * L * (1 + c / lx)) := by ring
      linarith
    rw [le_div_iff₀ hn0] at hchain
    linarith


-- RH reduction with part 3 DISCHARGED: RiemannHypothesis follows from Robin's bound plus the Nicolas oscillation
-- (not RH -> some c >= 20 with Osc c). No part-3 hypothesis remains.
theorem RM41_rh_from_robin_no_part3
    (hRobin : RobinBound)
    (part2 : ¬ RiemannHypothesis → ∃ c : ℝ, 20 ≤ c ∧ Osc c) :
    RiemannHypothesis := by
  by_contra hnot
  obtain ⟨c, hc, hosc⟩ := part2 hnot
  obtain ⟨n, hn, hle⟩ := RM40_part3_large_c c hc hosc
  exact absurd (hRobin n hn) (not_lt.mpr hle)

def NicolasHolds (x : ℝ) : Prop :=
  Real.exp Real.eulerMascheroniConstant *
      Real.log (∑ p ∈ Finset.filter Nat.Prime (Finset.range (⌊x⌋₊ + 1)), Real.log p) <
    ∏ p ∈ Finset.filter Nat.Prime (Finset.range (⌊x⌋₊ + 1)), ((p:ℝ) / ((p:ℝ) - 1))

-- CORRECT-SCALE split (replaces the c/log x split of RM41): RH follows from Nicolas' inequality at every x >= 3
-- together with Nicolas' transfer (not RH -> some x >= 3 where it fails). Both hypotheses sit at the true scale.
theorem RM43_rh_from_nicolas_split
    (hall : ∀ x : ℝ, 3 ≤ x → NicolasHolds x)
    (transfer : ¬ RiemannHypothesis → ∃ x : ℝ, 3 ≤ x ∧ ¬ NicolasHolds x) :
    RiemannHypothesis := by
  by_contra hnot
  obtain ⟨x, hx, hfail⟩ := transfer hnot
  exact hfail (hall x hx)

end RMA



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

theorem Gammaℝ_conj (s : ℂ) :
    Complex.Gammaℝ (starRingEnd ℂ s) = starRingEnd ℂ (Complex.Gammaℝ s) := by
  have hpi : ((Real.pi : ℝ) : ℂ) ^ (starRingEnd ℂ (-s / 2))
      = starRingEnd ℂ (((Real.pi : ℝ) : ℂ) ^ (-s / 2)) := by
    rw [Complex.cpow_conj _ _ (by
      rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
      exact Real.pi_pos.ne), Complex.conj_ofReal]
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, map_mul, ← hpi, ← Complex.Gamma_conj]
  simp only [map_div₀, map_neg, map_ofNat]

lemma cc_xi_eq_mul {s : ℂ} (hs : 1 < s.re) :
    completedRiemannZeta s = riemannZeta s * Complex.Gammaℝ s := by
  have h0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  have hΓ : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
  rw [riemannZeta_def_of_ne_zero h0, div_mul_cancel₀ _ hΓ]

lemma cc_xi_conj_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    completedRiemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (completedRiemannZeta s) := by
  have hc : 1 < (starRingEnd ℂ s).re := by simpa using hs
  rw [cc_xi_eq_mul hc, cc_xi_eq_mul hs, riemannZeta_conj, Gammaℝ_conj, map_mul]

lemma cc_xi0_eventually :
    Filter.EventuallyEq (nhds (2 : ℂ))
      (fun z => starRingEnd ℂ (completedRiemannZeta₀ (starRingEnd ℂ z))) completedRiemannZeta₀ := by
  have hev : ∀ᶠ z in nhds (2 : ℂ), 1 < z.re :=
    (Complex.continuous_re.tendsto (2 : ℂ)).eventually
      (lt_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))
  filter_upwards [hev] with z hz
  have hc := cc_xi_conj_of_one_lt hz
  have e1 := completedRiemannZeta_eq (starRingEnd ℂ z)
  rw [hc] at e1
  have key : completedRiemannZeta₀ (starRingEnd ℂ z)
      = starRingEnd ℂ (completedRiemannZeta z) + 1 / starRingEnd ℂ z
        + 1 / (1 - starRingEnd ℂ z) := by
    linear_combination -e1
  have e2 := completedRiemannZeta_eq z
  have hfin : starRingEnd ℂ (completedRiemannZeta₀ (starRingEnd ℂ z))
      = completedRiemannZeta z + 1 / z + 1 / (1 - z) := by
    rw [key]
    simp only [map_add, map_div₀, map_one, map_sub, Complex.conj_conj]
  show starRingEnd ℂ (completedRiemannZeta₀ (starRingEnd ℂ z)) = completedRiemannZeta₀ z
  rw [hfin]
  linear_combination e2

lemma cc_xi0_conj_diff :
    DifferentiableOn ℂ
      (fun z => starRingEnd ℂ (completedRiemannZeta₀ (starRingEnd ℂ z))) Set.univ := by
  intro s _
  have hd := differentiable_completedZeta₀ (starRingEnd ℂ s)
  have h := hd.conj_conj
  rw [Complex.conj_conj] at h
  exact h.differentiableWithinAt

theorem cc_xi0_conj (s : ℂ) :
    completedRiemannZeta₀ (starRingEnd ℂ s) = starRingEnd ℂ (completedRiemannZeta₀ s) := by
  have hB : AnalyticOnNhd ℂ completedRiemannZeta₀ Set.univ :=
    (differentiable_completedZeta₀.differentiableOn).analyticOnNhd isOpen_univ
  have hA : AnalyticOnNhd ℂ
      (fun z => starRingEnd ℂ (completedRiemannZeta₀ (starRingEnd ℂ z))) Set.univ :=
    cc_xi0_conj_diff.analyticOnNhd isOpen_univ
  have hEq : Set.EqOn (fun z => starRingEnd ℂ (completedRiemannZeta₀ (starRingEnd ℂ z)))
      completedRiemannZeta₀ Set.univ :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hA hB isPreconnected_univ
      (Set.mem_univ 2) cc_xi0_eventually
  have h2 : starRingEnd ℂ (completedRiemannZeta₀ (starRingEnd ℂ s))
      = completedRiemannZeta₀ s := hEq (Set.mem_univ s)
  have h3 := congrArg (starRingEnd ℂ) h2
  rwa [Complex.conj_conj] at h3

theorem completedRiemannZeta_conj (s : ℂ) :
    completedRiemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (completedRiemannZeta s) := by
  simp only [completedRiemannZeta_eq, map_sub, map_div₀, map_one, cc_xi0_conj]


theorem completedRiemannZeta_critical_line_real (t : ℝ) :
    (completedRiemannZeta (1/2 + t * Complex.I)).im = 0 := by
  have hs : starRingEnd ℂ (1/2 + (t : ℂ) * Complex.I) = 1 - (1/2 + (t : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp <;> norm_num
  have h1 := completedRiemannZeta_conj (1/2 + (t : ℂ) * Complex.I)
  rw [hs, completedRiemannZeta_one_sub] at h1
  exact Complex.conj_eq_iff_im.mp h1.symm


theorem completedRiemannZeta_real_axis (x : ℝ) :
    (completedRiemannZeta (x : ℂ)).im = 0 := by
  have h := completedRiemannZeta_conj (x : ℂ)
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm


theorem completedRiemannZeta_zero_four_fold {s : ℂ} (h : completedRiemannZeta s = 0) :
    completedRiemannZeta (1 - starRingEnd ℂ s) = 0 := by
  rw [completedRiemannZeta_one_sub, completedRiemannZeta_conj, h, map_zero]


/-! ## Hardy bridge: the real function Xi on the critical line -/

noncomputable def Xi (t : ℝ) : ℝ := (completedRiemannZeta (1/2 + t * Complex.I)).re

theorem Xi_ofReal_eq (t : ℝ) :
    completedRiemannZeta (1/2 + (t : ℂ) * Complex.I) = (Xi t : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]
    rfl
  · rw [Complex.ofReal_im]
    exact completedRiemannZeta_critical_line_real t


theorem line_re (t : ℝ) : (1/2 + (t : ℂ) * Complex.I).re = 1/2 := by
  simp

theorem line_ne_zero (t : ℝ) : (1/2 + (t : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [line_re] at this
  norm_num at this

theorem line_one_ne (t : ℝ) : (1 - (1/2 + (t : ℂ) * Complex.I)) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [Complex.sub_re, Complex.one_re, line_re] at this
  norm_num at this

theorem Xi_continuous : Continuous Xi := by
  have hL : Continuous (fun t : ℝ => (1/2 + (t : ℂ) * Complex.I)) := by fun_prop
  have hz : Continuous (fun t : ℝ => completedRiemannZeta (1/2 + (t : ℂ) * Complex.I)) := by
    have h0 : Continuous (fun t : ℝ => completedRiemannZeta₀ (1/2 + (t : ℂ) * Complex.I)) :=
      differentiable_completedZeta₀.continuous.comp hL
    have h1 : Continuous (fun t : ℝ => 1 / (1/2 + (t : ℂ) * Complex.I)) :=
      continuous_const.div hL (fun t => line_ne_zero t)
    have h2 : Continuous (fun t : ℝ => 1 / (1 - (1/2 + (t : ℂ) * Complex.I))) :=
      continuous_const.div (continuous_const.sub hL) (fun t => line_one_ne t)
    have heq : (fun t : ℝ => completedRiemannZeta (1/2 + (t : ℂ) * Complex.I))
        = fun t : ℝ => completedRiemannZeta₀ (1/2 + (t : ℂ) * Complex.I)
            - 1 / (1/2 + (t : ℂ) * Complex.I) - 1 / (1 - (1/2 + (t : ℂ) * Complex.I)) := by
      funext t
      exact completedRiemannZeta_eq _
    rw [heq]
    exact (h0.sub h1).sub h2
  exact Complex.continuous_re.comp hz


theorem Xi_even (t : ℝ) : Xi (-t) = Xi t := by
  unfold Xi
  have h : (1/2 + ((-t : ℝ) : ℂ) * Complex.I) = 1 - (1/2 + (t : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, completedRiemannZeta_one_sub]


theorem Xi_zero_of_sign_change (a b : ℝ) (hab : a ≤ b)
    (h : (0 < Xi a ∧ Xi b < 0) ∨ (Xi a < 0 ∧ 0 < Xi b)) :
    ∃ t ∈ Set.Icc a b, riemannZeta (1/2 + (t : ℂ) * Complex.I) = 0 := by
  obtain ⟨t, ht, hXt⟩ : ∃ t ∈ Set.Icc a b, Xi t = 0 := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨t, ht, hv⟩ := (intermediate_value_Icc' hab Xi_continuous.continuousOn)
        (show (0 : ℝ) ∈ Set.Icc (Xi b) (Xi a) from ⟨h2.le, h1.le⟩)
      exact ⟨t, ht, hv⟩
    · obtain ⟨t, ht, hv⟩ := (intermediate_value_Icc hab Xi_continuous.continuousOn)
        (show (0 : ℝ) ∈ Set.Icc (Xi a) (Xi b) from ⟨h1.le, h2.le⟩)
      exact ⟨t, ht, hv⟩
  refine ⟨t, ht, ?_⟩
  have hc : completedRiemannZeta (1/2 + (t : ℂ) * Complex.I) = 0 := by
    rw [Xi_ofReal_eq t, hXt, Complex.ofReal_zero]
  have hΓ : Complex.Gammaℝ (1/2 + (t : ℂ) * Complex.I) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by rw [line_re]; norm_num)
  rw [riemannZeta_def_of_ne_zero (line_ne_zero t), hc, zero_div]


theorem Xi_zero_iff (t : ℝ) : Xi t = 0 ↔ riemannZeta (1/2 + (t : ℂ) * Complex.I) = 0 := by
  have hΓ : Complex.Gammaℝ (1/2 + (t : ℂ) * Complex.I) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by rw [line_re]; norm_num)
  have hz : riemannZeta (1/2 + (t : ℂ) * Complex.I)
      = completedRiemannZeta (1/2 + (t : ℂ) * Complex.I) / Complex.Gammaℝ (1/2 + (t : ℂ) * Complex.I) :=
    riemannZeta_def_of_ne_zero (line_ne_zero t)
  rw [hz, div_eq_zero_iff, Xi_ofReal_eq t]
  simp only [Complex.ofReal_eq_zero, hΓ, or_false]

theorem Xi_zero_symm (t : ℝ) : Xi t = 0 ↔ Xi (-t) = 0 := by
  rw [Xi_even]

theorem zeta_zero_symm (t : ℝ) :
    riemannZeta (1/2 + (t : ℂ) * Complex.I) = 0 ↔ riemannZeta (1/2 + ((-t : ℝ) : ℂ) * Complex.I) = 0 := by
  rw [← Xi_zero_iff, ← Xi_zero_iff, Xi_even]

theorem Xi_zero_Ioo (a b : ℝ) (hab : a < b) (h : Xi a * Xi b < 0) :
    ∃ t ∈ Set.Ioo a b, Xi t = 0 := by
  have ha : Xi a ≠ 0 := fun e => by simp [e] at h
  have hb : Xi b ≠ 0 := fun e => by simp [e] at h
  obtain ⟨t, ht, hv⟩ : ∃ t ∈ Set.Icc a b, Xi t = 0 := by
    rcases lt_or_gt_of_ne ha with h1 | h1
    · have h2 : 0 < Xi b := by nlinarith
      exact intermediate_value_Icc hab.le Xi_continuous.continuousOn ⟨h1.le, h2.le⟩
    · have h2 : Xi b < 0 := by nlinarith
      exact intermediate_value_Icc' hab.le Xi_continuous.continuousOn ⟨h2.le, h1.le⟩
  refine ⟨t, ⟨?_, ?_⟩, hv⟩
  · exact lt_of_le_of_ne ht.1 (fun e => ha (e ▸ hv))
  · exact lt_of_le_of_ne ht.2 (fun e => hb (e ▸ hv))

theorem Xi_sign_changes_zeros (N : ℕ) (p : ℕ → ℝ) (hp : StrictMono p)
    (hs : ∀ i < N, Xi (p i) * Xi (p (i+1)) < 0) :
    ∃ S : Finset ℝ, S.card = N ∧ ∀ t ∈ S, riemannZeta (1/2 + (t : ℂ) * Complex.I) = 0 := by
  have key : ∀ i : ℕ, ∃ t : ℝ, i < N → (p i < t ∧ t < p (i+1) ∧ Xi t = 0) := by
    intro i
    by_cases hi : i < N
    · obtain ⟨t, ht, hx⟩ := Xi_zero_Ioo _ _ (hp (Nat.lt_succ_self i)) (hs i hi)
      exact ⟨t, fun _ => ⟨ht.1, ht.2, hx⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose t ht using key
  have hmono : StrictMonoOn t (Set.Iio N) := by
    apply strictMonoOn_of_lt_add_one (Set.ordConnected_Iio)
    intro i _ hi hj
    have h1 := ht i (Set.mem_Iio.mp hi) 
    have h2 := ht (i+1) (Set.mem_Iio.mp hj)
    exact lt_trans h1.2.1 h2.1
  refine ⟨(Finset.range N).image t, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj e
    exact hmono.injOn (by simpa using hi) (by simpa using hj) e
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact (Xi_zero_iff _).mp (ht i (Finset.mem_range.mp hi)).2.2


/-- Hardy's analytic input: Xi changes sign beyond every height. -/
def HardyInput : Prop := ∀ T : ℝ, ∃ a b : ℝ, T ≤ a ∧ a < b ∧ Xi a * Xi b < 0

theorem hardy_of_input (H : HardyInput) :
    Set.Infinite {t : ℝ | riemannZeta (1/2 + t * Complex.I) = 0} := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  obtain ⟨a, b, hTa, hab, hs⟩ := H (M + 1)
  obtain ⟨t, ht, hx⟩ := Xi_zero_Ioo a b hab hs
  have : t ≤ M := hM ((Xi_zero_iff t).mp hx)
  linarith [ht.1]

/-- Rung 1: failure of the input means Xi is one-signed on a tail. -/
theorem one_signed_of_not_input (h : ¬ HardyInput) :
    ∃ T : ℝ, (∀ t, T ≤ t → 0 ≤ Xi t) ∨ (∀ t, T ≤ t → Xi t ≤ 0) := by
  unfold HardyInput at h
  push_neg at h
  obtain ⟨T, hT⟩ := h
  by_cases hp : ∃ a, T ≤ a ∧ 0 < Xi a
  · obtain ⟨a, ha, hpa⟩ := hp
    refine ⟨T, Or.inl fun t ht => ?_⟩
    by_contra hneg
    push_neg at hneg
    rcases lt_trichotomy a t with h1 | h1 | h1
    · have := hT a t ha h1; nlinarith
    · subst h1; linarith
    · have := hT t a ht h1; nlinarith
  · push_neg at hp
    exact ⟨T, Or.inr hp⟩

/-- Contrapositive form: any analytic argument ruling out a one-signed tail gives Hardy. -/
theorem hardy_of_no_one_signed_tail
    (H : ∀ T : ℝ, ¬ ((∀ t, T ≤ t → 0 ≤ Xi t) ∨ (∀ t, T ≤ t → Xi t ≤ 0))) :
    Set.Infinite {t : ℝ | riemannZeta (1/2 + t * Complex.I) = 0} := by
  by_cases hI : HardyInput
  · exact hardy_of_input hI
  · obtain ⟨T, hT⟩ := one_signed_of_not_input hI
    exact absurd hT (H T)


noncomputable def gEnt (s : ℂ) : ℂ := s * (1 - s) * completedRiemannZeta₀ s - 1

theorem gEnt_diff : Differentiable ℂ gEnt := by
  unfold gEnt
  exact ((differentiable_id.mul ((differentiable_const _).sub differentiable_id)).mul
    differentiable_completedZeta₀).sub (differentiable_const _)

theorem gEnt_eq (s : ℂ) (h0 : s ≠ 0) (h1 : 1 - s ≠ 0) :
    gEnt s = s * (1 - s) * completedRiemannZeta s := by
  unfold gEnt
  rw [completedRiemannZeta_eq]
  field_simp
  ring

theorem Xi_not_zero_on (a b : ℝ) (hab : a < b) : ∃ t ∈ Set.Ioo a b, Xi t ≠ 0 := by
  by_contra h
  push_neg at h
  set c : ℝ := (a + b) / 2
  set z0 : ℂ := 1/2 + (c : ℂ) * Complex.I
  let u : ℝ → ℂ := fun x => 1/2 + ((c + x : ℝ) : ℂ) * Complex.I
  have hu : Continuous u := by fun_prop
  have hu0 : u 0 = z0 := by simp [u, z0]
  have hne : ∀ x : ℝ, x ≠ 0 → u x ≠ z0 := by
    intro x hx e
    have := congrArg Complex.im e
    simp [u, z0] at this
    exact hx this
  have htend : Filter.Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin z0 {z0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have := hu.tendsto 0
      rw [hu0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall (fun x hx => hne x (ne_of_gt hx))
  have hev : ∀ᶠ x in nhdsWithin (0:ℝ) (Set.Ioi 0), gEnt (u x) = 0 := by
    have hd : (0:ℝ) < (b - a) / 2 := by linarith
    filter_upwards [Ioo_mem_nhdsGT hd] with x hx
    have hx0 : Xi (c + x) = 0 := h _ ⟨by simp only [c]; linarith [hx.1], by simp only [c]; linarith [hx.2]⟩
    have hL : completedRiemannZeta (u x) = 0 := by
      show completedRiemannZeta (1/2 + ((c + x : ℝ) : ℂ) * Complex.I) = 0
      rw [Xi_ofReal_eq, hx0, Complex.ofReal_zero]
    rw [gEnt_eq _ (line_ne_zero _) (line_one_ne _), hL, mul_zero]
  have hfreq : ∃ᶠ z in nhdsWithin z0 {z0}ᶜ, gEnt z = 0 := htend.frequently hev.frequently
  have hall := AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (fun z _ => gEnt_diff.analyticAt z) isPreconnected_univ (Set.mem_univ z0) hfreq
  have := hall (Set.mem_univ (0:ℂ))
  simp [gEnt] at this

/-- Xi is not identically zero on any tail. -/
theorem Xi_tail_nonzero (T : ℝ) : ∃ t, T < t ∧ Xi t ≠ 0 := by
  obtain ⟨t, ht, h⟩ := Xi_not_zero_on T (T + 1) (by linarith)
  exact ⟨t, ht.1, h⟩


open MeasureTheory Set

theorem moment_family_pos {ι : Type*} (g : ι → ℝ → ℝ) (T s t0 K c0 : ℝ) (hT : 0 ≤ T)
    (hsT : T < s) (hst : s < t0) (hc0 : 0 < c0) (hK0 : 0 ≤ K)
    (hK : ∀ i, ∀ t ∈ Icc 0 T, ‖g i t‖ ≤ K) (hpos : ∀ i t, T ≤ t → 0 ≤ g i t)
    (hlow : ∀ i, ∀ t ∈ Icc s t0, c0 ≤ g i t)
    (hint : ∀ n : ℕ, ∀ i, IntegrableOn (fun t => t^(2*n) * g i t) (Ioi 0)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i, 0 < ∫ t in Ioi 0, t^(2*n) * g i t := by
  set c := c0 * (t0 - s) with hc
  have hc0' : 0 < c := mul_pos hc0 (by linarith)
  have key : ∀ n : ℕ, ∀ i, s^(2*n) * c - T^(2*n) * (K * T) ≤ ∫ t in Ioi 0, t^(2*n) * g i t := by
    intro n i
    have hsplit : ∫ t in Ioi 0, t^(2*n) * g i t
        = (∫ t in Ioc 0 T, t^(2*n) * g i t) + ∫ t in Ioi T, t^(2*n) * g i t := by
      rw [← Ioc_union_Ioi_eq_Ioi hT]
      exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        ((hint n i).mono_set Ioc_subset_Ioi_self) ((hint n i).mono_set (Ioi_subset_Ioi hT))
    have h1 : -(T^(2*n) * (K * T)) ≤ ∫ t in Ioc 0 T, t^(2*n) * g i t := by
      have hb : ‖∫ t in Ioc 0 T, t^(2*n) * g i t‖ ≤ T^(2*n) * K * (volume (Ioc 0 T)).toReal := by
        apply norm_setIntegral_le_of_norm_le_const (by simp)
        intro t ht
        rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos ht.1]
        exact mul_le_mul (pow_le_pow_left₀ ht.1.le ht.2 _) (hK i t ⟨ht.1.le, ht.2⟩)
          (norm_nonneg _) (by positivity)
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), sub_zero] at hb
      have := neg_abs_le (∫ t in Ioc 0 T, t^(2*n) * g i t)
      rw [← Real.norm_eq_abs] at this
      nlinarith
    have h2 : s^(2*n) * c ≤ ∫ t in Ioi T, t^(2*n) * g i t := by
      have hsub : Icc s t0 ⊆ Ioi T := fun t ht => lt_of_lt_of_le hsT ht.1
      have hm : ∫ t in Icc s t0, t^(2*n) * g i t ≤ ∫ t in Ioi T, t^(2*n) * g i t := by
        apply setIntegral_mono_set ((hint n i).mono_set (Ioi_subset_Ioi hT))
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg (pow_nonneg (hT.trans ht.le) _) (hpos i t ht.le)
        · exact Filter.Eventually.of_forall hsub
      have hl : ∫ t in Icc s t0, s^(2*n) * c0 ≤ ∫ t in Icc s t0, t^(2*n) * g i t := by
        apply setIntegral_mono_on (continuous_const.integrableOn_Icc) ((hint n i).mono_set
          (fun t ht => lt_of_le_of_lt hT (lt_of_lt_of_le hsT ht.1))) measurableSet_Icc
        intro t ht
        have hs0 : 0 ≤ s := by linarith
        exact mul_le_mul (pow_le_pow_left₀ hs0 ht.1 _) (hlow i t ht) hc0.le
          (pow_nonneg (by linarith [ht.1]) _)
      have hv : ∫ t in Icc s t0, s^(2*n) * c0 = s^(2*n) * c := by
        rw [setIntegral_const, smul_eq_mul]
        have hvol : volume.real (Icc s t0) = t0 - s := by
          rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
        rw [hvol, hc]; ring
      linarith
    rw [hsplit]; linarith
  have hs0 : 0 < s := by linarith
  have hr : Filter.Tendsto (fun n : ℕ => (T/s)^(2*n)) Filter.atTop (nhds 0) := by
    have h0 : 0 ≤ (T/s)^2 := by positivity
    have h1 : (T/s)^2 < 1 := by
      have : T/s < 1 := (div_lt_one hs0).mpr hsT
      have : 0 ≤ T/s := by positivity
      nlinarith
    have := tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
    simpa [pow_mul] using this
  have hev := (hr.eventually (gt_mem_nhds (show (0:ℝ) < c / (K * T + 1) by positivity)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun n hn i => ?_⟩
  have h := hN n hn
  have hk := key n i
  have hsn : 0 < s^(2*n) := by positivity
  rw [div_pow, div_lt_div_iff₀ hsn (by positivity)] at h
  nlinarith [mul_nonneg hK0 hT, pow_nonneg hT (2*n)]

/-- Hardy weight: (t^2+1/4) cosh(α t), turning Λ on the line into Ξ-type moments. -/
noncomputable def hw (α t : ℝ) : ℝ := (t^2 + 1/4) * Real.cosh (α * t)

theorem tail_moments_pos (f : ℝ → ℝ) (hf : Continuous f)
    (hnz : ∀ T, ∃ t, T < t ∧ f t ≠ 0) (T : ℝ) (hpos0 : ∀ t, T ≤ t → 0 ≤ f t)
    (hint : ∀ n : ℕ, ∀ α ∈ Ico 0 (Real.pi/4),
      IntegrableOn (fun t => t^(2*n) * (hw α t * f t)) (Ioi 0)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ α ∈ Ico 0 (Real.pi/4), 0 < ∫ t in Ioi 0, t^(2*n) * (hw α t * f t) := by
  set T' := max T 0 with hT'
  have hT'0 : 0 ≤ T' := le_max_right _ _
  have hpos : ∀ t, T' ≤ t → 0 ≤ f t := fun t ht => hpos0 t ((le_max_left _ _).trans ht)
  obtain ⟨t0, ht0, hft0⟩ := hnz T'
  have hf0 : 0 < f t0 := lt_of_le_of_ne (hpos t0 ht0.le) (Ne.symm hft0)
  obtain ⟨δ, hδ, hδf⟩ : ∃ δ > 0, ∀ t, |t - t0| < δ → f t0 / 2 < f t := by
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.mp hf t0 (f t0 / 2) (by linarith)
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have := h t (by rwa [Real.dist_eq])
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.1]
  set s := max (t0 - δ/2) ((T' + t0)/2) with hs
  have hsT : T' < s := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hst : s < t0 := max_lt (by linarith) (by linarith)
  obtain ⟨K0, hK0⟩ : ∃ K, ∀ t ∈ Icc 0 T', ‖f t‖ ≤ K :=
    isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  have hK00 : 0 ≤ K0 := (norm_nonneg _).trans (hK0 0 ⟨le_rfl, hT'0⟩)
  have hpi : Real.pi / 4 ≤ 1 := by linarith [Real.pi_le_four]
  have := moment_family_pos (ι := {α : ℝ // α ∈ Ico 0 (Real.pi/4)})
    (fun i t => hw i.1 t * f t) T' s t0
    ((T'^2 + 1/4) * Real.cosh T' * K0) (1/4 * (f t0 / 2)) hT'0 hsT hst (by positivity)
    (by have := Real.cosh_pos T'; positivity)
    (by
      intro i t ht
      rw [norm_mul, hw, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity), abs_of_pos (Real.cosh_pos _)]
      have h1 : t^2 + 1/4 ≤ T'^2 + 1/4 := by nlinarith [ht.1, ht.2]
      have h2 : Real.cosh (i.1 * t) ≤ Real.cosh T' := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg i.2.1 ht.1), abs_of_nonneg hT'0]
        nlinarith [i.2.1, i.2.2, ht.1, ht.2]
      exact mul_le_mul (mul_le_mul h1 h2 (Real.cosh_pos _).le (by positivity)) (hK0 t ht)
        (norm_nonneg _) (by have := Real.cosh_pos T'; positivity))
    (by
      intro i t ht
      exact mul_nonneg (mul_nonneg (by positivity) (Real.cosh_pos _).le) (hpos t ht))
    (by
      intro i t ht
      have hft : f t0 / 2 < f t := hδf t (by
        rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, le_max_left (t0 - δ/2) ((T' + t0)/2)])
      have h1 : (1:ℝ)/4 ≤ t^2 + 1/4 := by nlinarith
      have h2 : (1:ℝ) ≤ Real.cosh (i.1 * t) := Real.one_le_cosh _
      show 1/4 * (f t0 / 2) ≤ hw i.1 t * f t
      unfold hw
      have : 1/4 * 1 ≤ (t^2 + 1/4) * Real.cosh (i.1 * t) :=
        mul_le_mul h1 h2 (by norm_num) (by positivity)
      nlinarith)
    (fun n i => hint n i.1 i.2)
  obtain ⟨N, hN⟩ := this
  exact ⟨N, fun n hn α hα => hN n hn ⟨α, hα⟩⟩

/-- The named analytic input, narrowed to Hardy's moment statement. -/
def HardyMomentInput : Prop :=
  (∀ n : ℕ, ∀ α ∈ Ico 0 (Real.pi/4),
      IntegrableOn (fun t => t^(2*n) * (hw α t * Xi t)) (Ioi 0)) ∧
  ∀ N : ℕ, (∃ n ≥ N, ∃ α ∈ Ico 0 (Real.pi/4), ∫ t in Ioi 0, t^(2*n) * (hw α t * Xi t) < 0) ∧
           (∃ n ≥ N, ∃ α ∈ Ico 0 (Real.pi/4), 0 < ∫ t in Ioi 0, t^(2*n) * (hw α t * Xi t))

theorem hardy_of_moment_input (H : HardyMomentInput) :
    Set.Infinite {t : ℝ | riemannZeta (1/2 + t * Complex.I) = 0} := by
  apply hardy_of_no_one_signed_tail
  intro T hT
  obtain ⟨hint, hsign⟩ := H
  rcases hT with hp | hn
  · obtain ⟨N, hN⟩ := tail_moments_pos Xi Xi_continuous Xi_tail_nonzero T hp hint
    obtain ⟨n, hn, α, hα, hlt⟩ := (hsign N).1
    linarith [hN n hn α hα]
  · have hint' : ∀ n : ℕ, ∀ α ∈ Ico 0 (Real.pi/4),
        IntegrableOn (fun t => t^(2*n) * (hw α t * (-Xi t))) (Ioi 0) := by
      intro n α hα
      have := (hint n α hα).neg
      refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
      simp only [Pi.neg_apply]; ring
    have hnz : ∀ T, ∃ t, T < t ∧ -Xi t ≠ 0 := fun T => by
      obtain ⟨t, ht, h⟩ := Xi_tail_nonzero T
      exact ⟨t, ht, neg_ne_zero.mpr h⟩
    obtain ⟨N, hN⟩ := tail_moments_pos (fun t => -Xi t) Xi_continuous.neg hnz T
      (fun t ht => neg_nonneg.mpr (hn t ht)) hint'
    obtain ⟨n, hn', α, hα, hgt⟩ := (hsign N).2
    have h := hN n hn' α hα
    have e : ∫ t in Ioi 0, t^(2*n) * (hw α t * (-Xi t))
        = -∫ t in Ioi 0, t^(2*n) * (hw α t * Xi t) := by
      rw [← integral_neg]; congr 1; funext t; ring
    linarith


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

open Complex

noncomputable def emD (a : ℝ) (s : ℂ) : ℂ :=
  (((a:ℝ):ℂ) ^ (1 - s) - (((a + 1 : ℝ)) : ℂ) ^ (1 - s)) / (s - 1) - (((a + 1 : ℝ)) : ℂ) ^ (-s)

theorem emD_integral (a : ℝ) (ha : 0 < a) (s : ℂ) (hs : s ≠ 1) :
    emD a s = s * ∫ u in a..(a+1), (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1) := by
  have h1s : (1 - s) ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  set F : ℝ → ℂ := fun u => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s) - (u : ℂ) ^ (1 - s) / (1 - s)
  have hF : ∀ x ∈ Set.uIcc a (a+1), HasDerivAt F (-s * ((((x - a : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1))) x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    have hsl := Complex.ofReal_mem_slitPlane.2 hxp
    have d1 := (Complex.hasStrictDerivAt_cpow_const (c := -s) hsl).hasDerivAt.comp_ofReal
    have d2 := (Complex.hasStrictDerivAt_cpow_const (c := 1 - s) hsl).hasDerivAt.comp_ofReal
    have d0 : HasDerivAt (fun u : ℝ => (((u - a : ℝ)) : ℂ)) 1 x := by
      have := ((hasDerivAt_id x).sub_const a).ofReal_comp
      simpa using this
    have := (d0.mul d1).sub (d2.div_const (1 - s))
    convert this using 1
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hxp.ne'
    have e1 : (1 - s - 1) = -s := by ring
    have e2 : (x : ℂ) ^ (-s) = (x : ℂ) ^ (-s - 1) * x := by
      rw [show -s = (-s - 1) + 1 by ring, Complex.cpow_add _ _ hx0, Complex.cpow_one]; ring_nf
    rw [e1, e2]
    field_simp
    push_cast
    ring
  have hcont : ContinuousOn (fun x : ℝ => -s * ((((x - a : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1))) (Set.uIcc a (a+1)) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.mul (by fun_prop)
    exact (Complex.hasStrictDerivAt_cpow_const (c := -s - 1) (Complex.ofReal_mem_slitPlane.2 hxp)).hasDerivAt.continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable)
  rw [intervalIntegral.integral_const_mul] at hI
  have key : s * ∫ u in a..(a+1), (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1) = F a - F (a+1) := by
    linear_combination (-1 : ℂ) * hI
  rw [key]
  simp only [F, emD]
  have : (s - 1) = -(1 - s) := by ring
  rw [this]
  field_simp
  push_cast
  ring_nf

theorem emI_pt (a : ℝ) (ha : 0 < a) (s : ℂ) (u : ℝ) (hu : u ∈ Set.Icc a (a+1)) :
    ‖(((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤ u ^ (-(s.re + 1)) := by
  have hup : 0 < u := lt_of_lt_of_le ha hu.1
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [hu.1])]
  have : (-s - 1).re = -(s.re + 1) := by simp; ring
  rw [this]
  have hp : 0 ≤ u ^ (-(s.re + 1)) := by positivity
  nlinarith [hu.2]

theorem emD_bound_tele (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ ≤ ‖s‖ * ((a ^ (-s.re) - (a + 1) ^ (-s.re)) / s.re) := by
  rw [emD_integral a ha s hs, norm_mul]
  gcongr
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1))
    (g := fun u : ℝ => u ^ (-(s.re + 1))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => emI_pt a ha s u ⟨hu.1.le, hu.2⟩)) ?_
  · refine hle.trans (le_of_eq ?_)
    rw [integral_rpow (Or.inr ⟨by linarith, by
      rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)]
    have : -(s.re + 1) + 1 = -s.re := by ring
    rw [this]
    field_simp
    ring
  · apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne')).continuousWithinAt

theorem emD_bound_pt (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ ≤ ‖s‖ * a ^ (-(s.re + 1)) := by
  rw [emD_integral a ha s hs, norm_mul]
  gcongr
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + 1)
    (C := a ^ (-(s.re + 1)))
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1)) (by
      intro u hu
      rw [Set.uIoc_of_le (by linarith)] at hu
      refine (emI_pt a ha s u ⟨hu.1.le, hu.2⟩).trans ?_
      exact Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith))
  refine this.trans (le_of_eq ?_)
  rw [show a + 1 - a = 1 by ring]; simp

open Filter Topology

theorem tele_tsum {E : Type*} [NormedAddCommGroup E] (f : ℕ → E) (l : E)
    (hs : Summable (fun n => f n - f (n+1))) (h : Tendsto f atTop (𝓝 l)) :
    ∑' n, (f n - f (n+1)) = f 0 - l := by
  have h1 := hs.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n => ∑ i ∈ Finset.range n, (f i - f (i+1))) atTop (𝓝 (f 0 - l)) := by
    simp_rw [Finset.sum_range_sub']; exact tendsto_const_nhds.sub h
  exact tendsto_nhds_unique h1 h2

theorem rpow_tend_zero (N : ℕ) (hN : 1 ≤ N) (σ : ℝ) (hσ : 0 < σ) :
    Tendsto (fun k : ℕ => ((N:ℝ) + k) ^ (-σ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => ((N:ℝ) + k)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_neg_atTop hσ).comp h1

theorem tele_real (N : ℕ) (hN : 1 ≤ N) (σ : ℝ) (hσ : 0 < σ) :
    Summable (fun k : ℕ => ((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ)) ∧
    ∑' k : ℕ, (((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ)) = (N:ℝ) ^ (-σ) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hnn : ∀ k : ℕ, 0 ≤ ((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ) := by
    intro k
    have : ((N:ℝ) + (k+1:ℕ)) ^ (-σ) ≤ ((N:ℝ) + k) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
    linarith
  have hsum : Summable (fun k : ℕ => ((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ)) := by
    apply summable_of_sum_range_le hnn (c := (N:ℝ) ^ (-σ))
    intro n
    have := Finset.sum_range_sub' (fun k : ℕ => ((N:ℝ) + k) ^ (-σ)) n
    rw [this]
    simp only [Nat.cast_zero, add_zero, sub_le_self_iff]
    positivity
  refine ⟨hsum, ?_⟩
  have := tele_tsum (fun k : ℕ => ((N:ℝ) + k) ^ (-σ)) 0 hsum (rpow_tend_zero N hN σ hσ)
  simpa using this

noncomputable def emTail (N : ℕ) (s : ℂ) : ℂ := ∑' k : ℕ, emD ((N:ℝ) + k) s

theorem emD_shift_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) (k : ℕ) :
    ‖emD ((N:ℝ) + k) s‖ ≤ ‖s‖ / s.re * (((N:ℝ) + k) ^ (-s.re) - ((N:ℝ) + (k+1:ℕ)) ^ (-s.re)) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h := emD_bound_tele ((N:ℝ) + k) (by positivity) s hs0 hs
  refine h.trans (le_of_eq ?_)
  push_cast
  rw [show (N:ℝ) + (k + 1) = (N:ℝ) + k + 1 by ring]
  field_simp

theorem emTail_summable (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    Summable (fun k : ℕ => emD ((N:ℝ) + k) s) :=
  Summable.of_norm_bounded ((tele_real N hN s.re hs0).1.mul_left (‖s‖ / s.re))
    (emD_shift_bound N hN s hs0 hs)

/-- R2: the tail bound. -/
theorem emTail_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail N s‖ ≤ ‖s‖ * (N:ℝ) ^ (-s.re) / s.re := by
  have ht := tele_real N hN s.re hs0
  unfold emTail
  refine (norm_tsum_le_tsum_norm (emTail_summable N hN s hs0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum (emD_shift_bound N hN s hs0 hs) (emTail_summable N hN s hs0 hs).norm
    (ht.1.mul_left _)).trans (le_of_eq ?_)
  rw [tsum_mul_left, ht.2]; ring

noncomputable def emMain (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1) - emTail N s

theorem em_of_one_lt (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs : 1 < s.re) :
    riemannZeta s = emMain N s := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  set f : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) ^ s with hf
  have hfs : Summable f := by
    have := (Complex.summable_one_div_nat_cpow.2 hs)
    exact (summable_nat_add_iff 1).2 this |>.congr (fun n => by simp [hf])
  have hz : riemannZeta s = ∑' n, f n := zeta_eq_tsum_one_div_nat_add_one_cpow hs
  have hsplit := hfs.sum_add_tsum_nat_add N
  set B : ℕ → ℂ := fun k => ((((N:ℝ) + k + 1 : ℝ)) : ℂ) ^ (-s) with hB
  have hBf : ∀ k : ℕ, B k = f (k + N) := by
    intro k
    simp only [hB, hf]
    rw [Complex.cpow_neg]; push_cast; rw [one_div]; ring_nf
  have hBs : Summable B := ((summable_nat_add_iff N).2 hfs).congr (fun k => (hBf k).symm)
  set g : ℕ → ℂ := fun k => ((((N:ℝ) + k : ℝ)) : ℂ) ^ (1 - s) / (s - 1) with hg
  have hD : ∀ k : ℕ, emD ((N:ℝ) + k) s = (g k - g (k+1)) - B k := by
    intro k
    simp only [emD, hg, hB]
    push_cast
    rw [sub_div]; ring_nf
  have hDs := emTail_summable N hN s hs0 hs1
  have hAs : Summable (fun k => g k - g (k+1)) :=
    (hDs.add hBs).congr (fun k => by rw [hD k]; ring)
  have hgt : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have e : ∀ k : ℕ, ‖g k‖ = ((N:ℝ) + k) ^ (-(s.re - 1)) / ‖s - 1‖ := by
      intro k
      simp only [hg]
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      congr 2; simp
    simp_rw [e]
    have := (rpow_tend_zero N hN (s.re - 1) (by linarith)).div_const ‖s - 1‖
    simpa using this
  have hA := tele_tsum g 0 hAs hgt
  have hT : emTail N s = (∑' k, (g k - g (k+1))) - ∑' k, B k := by
    unfold emTail
    rw [← hAs.tsum_sub hBs]
    exact tsum_congr hD
  have hBsum : ∑' k, B k = ∑' k, f (k + N) := tsum_congr hBf
  unfold emMain
  rw [hT, hA, hBsum, hz]
  simp only [hg, sub_zero]
  push_cast
  simp only [add_zero]
  linear_combination (-1 : ℂ) * hsplit
theorem halfplane_ne_one_preconnected : IsPreconnected ({s : ℂ | 0 < s.re} \ {1}) := by
  have hA : IsPreconnected {z : ℂ | 0 < z.re ∧ 0 < z.im} :=
    (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected)
  have hB : IsPreconnected {z : ℂ | 0 < z.re ∧ z.im < 0} :=
    (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected)
  have hC : IsPreconnected {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected)
  have hD : IsPreconnected {z : ℂ | 1 < z.re} := (convex_halfSpace_re_gt 1).isPreconnected
  have hCA := hC.union (1/2 + Complex.I) (by norm_num) (by norm_num) hA
  have hCAB := hCA.union (1/2 - Complex.I) (Or.inl (by norm_num)) (by norm_num) hB
  have hall := hCAB.union (2 + Complex.I) (by simp only [Set.mem_union, Set.mem_setOf_eq]; norm_num) (by norm_num) hD
  convert hall using 1
  ext z
  simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff, Set.mem_union]
  constructor
  · rintro ⟨h0, h1⟩
    rcases lt_trichotomy z.re 1 with h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨h0, h⟩))
    · rcases lt_trichotomy z.im 0 with i | i | i
      · exact Or.inl (Or.inr ⟨h0, i⟩)
      · exact absurd (Complex.ext (by simpa using h) (by simpa using i)) h1
      · exact Or.inl (Or.inl (Or.inr ⟨h0, i⟩))
    · exact Or.inr h
  · rintro (((⟨h0, h⟩ | ⟨h0, h⟩) | ⟨h0, h⟩) | h)
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨by linarith, fun e => by rw [e] at h; simp at h⟩

theorem emTail_diff (N : ℕ) (hN : 1 ≤ N) : DifferentiableOn ℂ (emTail N) ({s : ℂ | 0 < s.re} \ {1}) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  intro z hz
  have hz0 : 0 < z.re := hz.1
  have hz1 : z ≠ 1 := hz.2
  set δ := z.re / 2
  set R := ‖z‖ + 1
  set U : Set ℂ := {s | δ < s.re ∧ ‖s‖ < R} \ {1}
  have hU : IsOpen U := ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)).sdiff isClosed_singleton
  have hzU : z ∈ U := ⟨⟨by simp only [δ]; linarith, by simp only [R]; linarith⟩, hz1⟩
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hsum : Summable (fun k : ℕ => R * ((k : ℝ) + 1) ^ (-(δ + 1))) := by
    apply Summable.mul_left
    have h := (Real.summable_nat_rpow (p := -(δ + 1))).2 (by linarith)
    have := (summable_nat_add_iff 1).2 h
    simpa using this
  have hd : DifferentiableOn ℂ (emTail N) U := by
    apply differentiableOn_tsum_of_summable_norm hsum
    · intro k s hs
      have hs1 : s ≠ 1 := hs.2
      have hpos : (0:ℝ) < (N:ℝ) + k := by positivity
      have hpos1 : (0:ℝ) < (N:ℝ) + k + 1 := by positivity
      unfold emD
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.sub
      · refine DifferentiableAt.div ?_ (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.2 hs1)
        · apply DifferentiableAt.sub
          · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow
              (Or.inl (by exact_mod_cast hpos.ne'))
          · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow
              (Or.inl (by exact_mod_cast hpos1.ne'))
      · exact (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast hpos1.ne'))
    · exact hU
    · intro k s hs
      have hsre : δ < s.re := hs.1.1
      have hR : ‖s‖ < R := hs.1.2
      have hpos : (0:ℝ) < (N:ℝ) + k := by positivity
      refine (emD_bound_pt ((N:ℝ) + k) hpos s (by linarith) hs.2).trans ?_
      have e1 : ((N:ℝ) + k) ^ (-(s.re + 1)) ≤ ((N:ℝ) + k) ^ (-(δ + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) (by linarith)
      have e2 : ((N:ℝ) + k) ^ (-(δ + 1)) ≤ ((k:ℝ) + 1) ^ (-(δ + 1)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have hp : 0 ≤ ((N:ℝ) + k) ^ (-(s.re + 1)) := by positivity
      calc ‖s‖ * ((N:ℝ) + k) ^ (-(s.re + 1)) ≤ R * ((N:ℝ) + k) ^ (-(s.re + 1)) := by gcongr
        _ ≤ R * ((k:ℝ) + 1) ^ (-(δ + 1)) := by
          have : 0 ≤ R := le_trans (norm_nonneg _) hR.le
          gcongr; exact e1.trans e2
  exact ((hd z hzU).differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

/-- R1: first-order Euler–Maclaurin on Re s > 0, s ≠ 1. -/
theorem zeta_euler_maclaurin (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)
      - ∑' k : ℕ, emD ((N:ℝ) + k) s := by
  have hU : IsOpen ({s : ℂ | 0 < s.re} \ {1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hg : AnalyticOnNhd ℂ (emMain N) ({s : ℂ | 0 < s.re} \ {1}) := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    have hz1 : z ≠ 1 := hz.2
    have hN0 : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have dS : DifferentiableAt ℂ (fun s : ℂ => ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s) z := by
      apply DifferentiableAt.fun_sum
      intro n _
      apply DifferentiableAt.div (differentiableAt_const _)
      · exact differentiableAt_id.const_cpow (Or.inl (by
          have : (0:ℝ) < (n:ℝ) + 1 := by positivity
          exact_mod_cast this.ne'))
      · intro h
        rw [Complex.cpow_eq_zero_iff] at h
        have hn : ((n:ℂ) + 1) ≠ 0 := by
          have : (0:ℝ) < (n:ℝ) + 1 := by positivity
          exact_mod_cast this.ne'
        exact hn h.1
    have dP : DifferentiableAt ℂ (fun s : ℂ => (N : ℂ) ^ (1 - s) / (s - 1)) z :=
      (((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl hN0)).div
        (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.2 hz1)
    have dT : DifferentiableAt ℂ (emTail N) z :=
      (emTail_diff N hN z hz).differentiableAt (hU.mem_nhds hz)
    exact ((dS.add dP).sub dT).differentiableWithinAt
  have hf : AnalyticOnNhd ℂ riemannZeta ({s : ℂ | 0 < s.re} \ {1}) := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    exact (differentiableAt_riemannZeta hz.2).differentiableWithinAt
  have hev : Filter.EventuallyEq (nhds (2:ℂ)) riemannZeta (emMain N) := by
    have : ∀ᶠ z in nhds (2 : ℂ), 1 < z.re :=
      (Complex.continuous_re.tendsto (2 : ℂ)).eventually
        (lt_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))
    filter_upwards [this] with z hz
    exact em_of_one_lt N hN z hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg halfplane_ne_one_preconnected
    (show (2:ℂ) ∈ ({s : ℂ | 0 < s.re} \ {1}) from ⟨by simp, by norm_num⟩) hev ⟨h0, h1⟩

/-- R4: the certified-check criterion. -/
theorem zeta_ne_zero_of_main_gt (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s‖ * (N:ℝ) ^ (-s.re) / s.re <
      ‖∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)‖) :
    riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin N hN s h0 h1
  rw [hz] at e
  have hb := emTail_bound N hN s h0 h1
  have : ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1) = emTail N s := by
    unfold emTail; linear_combination -e
  rw [this] at h
  linarith

theorem emD_bound_strict (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ < ‖s‖ * ((a ^ (-s.re) - (a + 1) ^ (-s.re)) / s.re) := by
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at hs0)
  rw [emD_integral a ha s hs, norm_mul]
  apply mul_lt_mul_of_pos_left _ hsn
  have hc1 : ContinuousOn (fun u : ℝ => (u - a) * u ^ (-(s.re + 1))) (Set.Icc a (a+1)) := by
    intro u hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact ((continuousAt_id.sub continuousAt_const).mul
      (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne'))).continuousWithinAt
  have hc2 : ContinuousOn (fun u : ℝ => u ^ (-(s.re + 1))) (Set.Icc a (a+1)) := by
    intro u hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne')).continuousWithinAt
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1))
    (g := fun u : ℝ => (u - a) * u ^ (-(s.re + 1))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hu.1])]
      have : (-s - 1).re = -(s.re + 1) := by simp; ring
      rw [this]))
    (hc1.intervalIntegrable_of_Icc (by linarith))
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (show a < a + 1 by linarith) hc1 hc2
    (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      have hp : 0 ≤ u ^ (-(s.re + 1)) := by positivity
      nlinarith [hu.2])
    ⟨a, ⟨le_rfl, by linarith⟩, by simp; positivity⟩
  refine lt_of_le_of_lt hle (lt_of_lt_of_le hlt (le_of_eq ?_))
  rw [integral_rpow (Or.inr ⟨by linarith, by
    rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)]
  have : -(s.re + 1) + 1 = -s.re := by ring
  rw [this]
  field_simp
  ring

theorem emTail_bound_strict (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail N s‖ < ‖s‖ * (N:ℝ) ^ (-s.re) / s.re := by
  have ht := tele_real N hN s.re hs0
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  unfold emTail
  refine lt_of_le_of_lt (norm_tsum_le_tsum_norm (emTail_summable N hN s hs0 hs).norm) ?_
  have h0 : ‖emD ((N:ℝ) + (0:ℕ)) s‖ <
      ‖s‖ / s.re * (((N:ℝ) + (0:ℕ)) ^ (-s.re) - ((N:ℝ) + (0+1:ℕ)) ^ (-s.re)) := by
    have := emD_bound_strict ((N:ℝ) + (0:ℕ)) (by simp; linarith) s hs0 hs
    refine this.trans_le (le_of_eq ?_)
    push_cast; ring_nf
  refine lt_of_lt_of_le (Summable.tsum_lt_tsum (i := 0) (emD_shift_bound N hN s hs0 hs) h0
    (emTail_summable N hN s hs0 hs).norm (ht.1.mul_left _)) (le_of_eq ?_)
  rw [tsum_mul_left, ht.2]; ring

/-- R3 (general form): ζ(s) ≠ 0 when 0 < Re s, s ≠ 1 and ‖s - 1‖ ≤ Re s. -/
theorem zeta_ne_zero_of_norm_sub_one_le (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s - 1‖ ≤ s.re) : riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin 1 le_rfl s h0 h1
  rw [hz] at e
  have hb := emTail_bound_strict 1 le_rfl s h0 h1
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hT : emTail 1 s = s / (s - 1) := by
    unfold emTail
    simp only [Nat.cast_one] at e ⊢
    simp at e
    have eT : ∑' (k : ℕ), emD (1 + (k:ℝ)) s = 1 + (s - 1)⁻¹ := by linear_combination e
    rw [eT, eq_div_iff hs1]
    field_simp
    ring
  rw [hT, norm_div] at hb
  simp at hb
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.2 hs1
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at h0)
  rw [div_lt_div_iff₀ hn1 h0] at hb
  nlinarith

/-- R3 (THE CARVE): a parabola-shaped zero-free region inside Q. -/
theorem zeta_ne_zero_parabola (s : ℂ) (h1 : 1 / 2 < s.re) (h2 : s.re < 1)
    (h3 : s.im ^ 2 ≤ 2 * s.re - 1) : riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_norm_sub_one_le s (by linarith) hs1
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hn := norm_nonneg (s - 1)
  nlinarith


theorem zeta_line_bound (t : ℝ) :
    ‖riemannZeta (1/2 + (t : ℂ) * Complex.I)‖ ≤ 4 * (1 + |t|) := by
  set s : ℂ := 1/2 + (t : ℂ) * Complex.I with hs
  have h0 : 0 < s.re := by rw [hs, line_re]; norm_num
  have h1 : s ≠ 1 := fun e => line_one_ne t (sub_eq_zero.mpr e.symm)
  have hem := zeta_euler_maclaurin 1 le_rfl s h0 h1
  have htail : (∑' k : ℕ, emD (((1:ℕ):ℝ) + k) s) = emTail 1 s := rfl
  rw [htail] at hem
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, Complex.one_cpow, Nat.cast_one,
    div_one] at hem
  have hT := emTail_bound 1 le_rfl s h0 h1
  have hre : s.re = 1/2 := by rw [hs, line_re]
  rw [hre, Nat.cast_one, Real.one_rpow] at hT
  have hsn : ‖s‖ ≤ 1/2 + |t| := by
    rw [hs]
    calc ‖(1/2 : ℂ) + (t : ℂ) * Complex.I‖ ≤ ‖(1/2 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = 1/2 + |t| := by simp [Complex.norm_real]
  have hs1 : (1:ℝ)/2 ≤ ‖s - 1‖ := by
    have := Complex.abs_re_le_norm (s - 1)
    rw [Complex.sub_re, hre, Complex.one_re] at this
    norm_num at this ⊢
    linarith
  have hinv : ‖1 / (s - 1)‖ ≤ 2 := by
    rw [norm_div, norm_one, div_le_iff₀ (by linarith)]
    linarith
  rw [hem]
  calc ‖1 + 1 / (s - 1) - emTail 1 s‖ ≤ ‖(1:ℂ) + 1 / (s - 1)‖ + ‖emTail 1 s‖ := norm_sub_le _ _
    _ ≤ (‖(1:ℂ)‖ + ‖1 / (s - 1)‖) + ‖emTail 1 s‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (1 + 2) + ‖s‖ * 1 / (1/2) := by rw [norm_one]; gcongr
    _ ≤ 4 * (1 + |t|) := by
      have : ‖s‖ * 1 / (1/2) = 2 * ‖s‖ := by ring
      rw [this]; nlinarith [abs_nonneg t]

/-- Gamma-factor decay on the critical line (Stirling; not in Mathlib). -/
def GammaRDecay : Prop :=
  ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖Complex.Gammaℝ (1/2 + (t : ℂ) * Complex.I)‖ ≤ C * Real.exp (-(Real.pi/4) * t)

theorem xiDecay_of_gamma (hG : GammaRDecay) : XiDecay := by
  obtain ⟨C, hC⟩ := hG
  refine ⟨4 * C, fun t ht => ?_⟩
  set s : ℂ := 1/2 + (t : ℂ) * Complex.I with hs
  have hΓ : Complex.Gammaℝ s ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by rw [hs, line_re]; norm_num)
  have hz : riemannZeta s = completedRiemannZeta s / Complex.Gammaℝ s :=
    riemannZeta_def_of_ne_zero (line_ne_zero t)
  have hL : completedRiemannZeta s = riemannZeta s * Complex.Gammaℝ s := by
    rw [hz, div_mul_cancel₀ _ hΓ]
  have hX : |Xi t| = ‖riemannZeta s‖ * ‖Complex.Gammaℝ s‖ := by
    rw [← norm_mul, ← hL, hs, Xi_ofReal_eq, Complex.norm_real, Real.norm_eq_abs]
  rw [hX]
  have hzb := zeta_line_bound t
  rw [abs_of_nonneg ht] at hzb
  calc ‖riemannZeta s‖ * ‖Complex.Gammaℝ s‖ ≤ (4 * (1 + t)) * (C * Real.exp (-(Real.pi/4) * t)) :=
        mul_le_mul hzb (hC t ht) (norm_nonneg _) (by linarith)
    _ = 4 * C * (1 + t) * Real.exp (-(Real.pi/4) * t) := by ring

theorem hardy_of_gamma_decay_and_sign (hG : GammaRDecay) (hS : HardySignInput) :
    Set.Infinite {t : ℝ | riemannZeta (1/2 + t * Complex.I) = 0} :=
  hardy_of_decay_and_sign (xiDecay_of_gamma hG) hS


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


theorem gammaRDecay_holds : GammaRDecay := gammaR_line_decay

theorem xiDecay_holds : XiDecay := xiDecay_of_gamma gammaRDecay_holds

theorem hardy_of_sign (hS : HardySignInput) :
    Set.Infinite {t : ℝ | riemannZeta (1/2 + t * Complex.I) = 0} :=
  hardy_of_decay_and_sign xiDecay_holds hS


/-- Hardy's boundary limit (1914): with M n α = ∫ t^(2n) (t^2+1/4) cosh(α t) Λ(1/2+it) dt
    = -2 ∫ t^(2n) cosh(α t) Ξ(t) dt, the limit as α → π/4⁻ is (-1)^(n+1) c_n with c_n > 0. -/
def HardyLimitInput : Prop :=
  ∀ n : ℕ, ∃ c : ℝ, 0 < c ∧
    Filter.Tendsto (fun α => ∫ t in Ioi 0, t^(2*n) * (hw α t * Xi t))
      (nhdsWithin (Real.pi/4) (Iio (Real.pi/4))) (nhds ((-1)^(n+1) * c))

theorem exists_alpha_of_limit (n : ℕ) (L : ℝ)
    (h : Filter.Tendsto (fun α => ∫ t in Ioi 0, t^(2*n) * (hw α t * Xi t))
      (nhdsWithin (Real.pi/4) (Iio (Real.pi/4))) (nhds L)) :
    (L < 0 → ∃ α ∈ Ico 0 (Real.pi/4), ∫ t in Ioi 0, t^(2*n) * (hw α t * Xi t) < 0) ∧
    (0 < L → ∃ α ∈ Ico 0 (Real.pi/4), 0 < ∫ t in Ioi 0, t^(2*n) * (hw α t * Xi t)) := by
  have hI : Ioo 0 (Real.pi/4) ∈ nhdsWithin (Real.pi/4) (Iio (Real.pi/4)) :=
    Ioo_mem_nhdsLT (by positivity)
  constructor
  · intro hL
    obtain ⟨α, h1, h2⟩ := ((h.eventually (gt_mem_nhds hL)).and hI).exists
    exact ⟨α, ⟨h2.1.le, h2.2⟩, h1⟩
  · intro hL
    obtain ⟨α, h1, h2⟩ := ((h.eventually (lt_mem_nhds hL)).and hI).exists
    exact ⟨α, ⟨h2.1.le, h2.2⟩, h1⟩

theorem sign_of_limit (H : HardyLimitInput) : HardySignInput := by
  intro N
  constructor
  · obtain ⟨c, hc, hl⟩ := H (2*N)
    have hneg : (-1:ℝ)^(2*N+1) * c < 0 := by
      rw [pow_succ, pow_mul]; norm_num; exact hc
    obtain ⟨α, hα, h⟩ := (exists_alpha_of_limit _ _ hl).1 hneg
    exact ⟨2*N, by omega, α, hα, h⟩
  · obtain ⟨c, hc, hl⟩ := H (2*N+1)
    have hpos : 0 < (-1:ℝ)^(2*N+1+1) * c := by
      rw [show 2*N+1+1 = 2*(N+1) by ring, pow_mul]; norm_num; exact hc
    obtain ⟨α, hα, h⟩ := (exists_alpha_of_limit _ _ hl).2 hpos
    exact ⟨2*N+1, by omega, α, hα, h⟩

theorem hardy_of_limit (H : HardyLimitInput) :
    Set.Infinite {t : ℝ | riemannZeta (1/2 + t * Complex.I) = 0} :=
  hardy_of_sign (sign_of_limit H)



/-! ## Corrected Hardy route: PLAIN cosh weight (Hardy-Titchmarsh 2.16 uses Ξ/(t²+1/4) = -Λ/2). -/

theorem hyc_tail_moments_pos (f : ℝ → ℝ) (hf : Continuous f)
    (hnz : ∀ T, ∃ t, T < t ∧ f t ≠ 0) (T : ℝ) (hpos0 : ∀ t, T ≤ t → 0 ≤ f t)
    (hint : ∀ n : ℕ, ∀ α ∈ Ico 0 (Real.pi/4),
      IntegrableOn (fun t => t^(2*n) * (Real.cosh (α * t) * f t)) (Ioi 0)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ α ∈ Ico 0 (Real.pi/4), 0 < ∫ t in Ioi 0, t^(2*n) * (Real.cosh (α * t) * f t) := by
  set T' := max T 0 with hT'
  have hT'0 : 0 ≤ T' := le_max_right _ _
  have hpos : ∀ t, T' ≤ t → 0 ≤ f t := fun t ht => hpos0 t ((le_max_left _ _).trans ht)
  obtain ⟨t0, ht0, hft0⟩ := hnz T'
  have hf0 : 0 < f t0 := lt_of_le_of_ne (hpos t0 ht0.le) (Ne.symm hft0)
  obtain ⟨δ, hδ, hδf⟩ : ∃ δ > 0, ∀ t, |t - t0| < δ → f t0 / 2 < f t := by
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.mp hf t0 (f t0 / 2) (by linarith)
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have := h t (by rwa [Real.dist_eq])
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.1]
  set s := max (t0 - δ/2) ((T' + t0)/2) with hs
  have hsT : T' < s := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hst : s < t0 := max_lt (by linarith) (by linarith)
  obtain ⟨K0, hK0⟩ : ∃ K, ∀ t ∈ Icc 0 T', ‖f t‖ ≤ K :=
    isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  have hK00 : 0 ≤ K0 := (norm_nonneg _).trans (hK0 0 ⟨le_rfl, hT'0⟩)
  have hpi : Real.pi / 4 ≤ 1 := by linarith [Real.pi_le_four]
  have := moment_family_pos (ι := {α : ℝ // α ∈ Ico 0 (Real.pi/4)})
    (fun i t => Real.cosh (i.1 * t) * f t) T' s t0
    (Real.cosh T' * K0) (f t0 / 2) hT'0 hsT hst (by positivity)
    (by have := Real.cosh_pos T'; positivity)
    (by
      intro i t ht
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
      have h2 : Real.cosh (i.1 * t) ≤ Real.cosh T' := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg i.2.1 ht.1), abs_of_nonneg hT'0]
        nlinarith [i.2.1, i.2.2, ht.1, ht.2]
      exact mul_le_mul h2 (hK0 t ht) (norm_nonneg _) (Real.cosh_pos _).le)
    (by
      intro i t ht
      exact mul_nonneg (Real.cosh_pos _).le (hpos t ht))
    (by
      intro i t ht
      have hft : f t0 / 2 < f t := hδf t (by
        rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, le_max_left (t0 - δ/2) ((T' + t0)/2)])
      have h2 : (1:ℝ) ≤ Real.cosh (i.1 * t) := Real.one_le_cosh _
      show f t0 / 2 ≤ Real.cosh (i.1 * t) * f t
      nlinarith)
    (fun n i => hint n i.1 i.2)
  obtain ⟨N, hN⟩ := this
  exact ⟨N, fun n hn α hα => hN n hn ⟨α, hα⟩⟩

theorem hyc_moments_integrable :
    ∀ n : ℕ, ∀ α ∈ Ico 0 (Real.pi/4),
      IntegrableOn (fun t => t^(2*n) * (Real.cosh (α * t) * Xi t)) (Ioi 0) := by
  intro n α hα
  have h := moments_integrable_of_decay xiDecay_holds n α hα
  have hcont : Continuous (fun t => t^(2*n) * (Real.cosh (α * t) * Xi t)) := by
    exact (continuous_pow _).mul ((by fun_prop : Continuous fun t : ℝ =>
      Real.cosh (α * t)).mul Xi_continuous)
  refine (h.norm.const_mul 4).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hc : 0 < Real.cosh (α * t) := Real.cosh_pos _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, hw, abs_mul,
    abs_of_pos hc, abs_of_pos (show (0:ℝ) < t^2 + 1/4 by positivity)]
  have hq : (1:ℝ) ≤ 4 * (t^2 + 1/4) := by nlinarith
  have hA := mul_nonneg (abs_nonneg (t^(2*n))) (abs_nonneg (Xi t))
  nlinarith [mul_nonneg hA hc.le]

/-- CORRECTED analytic input (Hardy 1914 / Titchmarsh 2.16): plain cosh moments of Ξ-on-the-line.
    Numerically the limit is (-1)^(n+1) * 2π cos(π/8) / 4^n. -/
def HardyLimitInputC : Prop :=
  ∀ n : ℕ, ∃ c : ℝ, 0 < c ∧
    Filter.Tendsto (fun α => ∫ t in Ioi 0, t^(2*n) * (Real.cosh (α * t) * Xi t))
      (nhdsWithin (Real.pi/4) (Iio (Real.pi/4))) (nhds ((-1)^(n+1) * c))

theorem hyc_exists_alpha (n : ℕ) (L : ℝ)
    (h : Filter.Tendsto (fun α => ∫ t in Ioi 0, t^(2*n) * (Real.cosh (α * t) * Xi t))
      (nhdsWithin (Real.pi/4) (Iio (Real.pi/4))) (nhds L)) :
    (L < 0 → ∃ α ∈ Ico 0 (Real.pi/4), ∫ t in Ioi 0, t^(2*n) * (Real.cosh (α * t) * Xi t) < 0) ∧
    (0 < L → ∃ α ∈ Ico 0 (Real.pi/4), 0 < ∫ t in Ioi 0, t^(2*n) * (Real.cosh (α * t) * Xi t)) := by
  have hI : Ioo 0 (Real.pi/4) ∈ nhdsWithin (Real.pi/4) (Iio (Real.pi/4)) :=
    Ioo_mem_nhdsLT (by positivity)
  constructor
  · intro hL
    obtain ⟨α, h1, h2⟩ := ((h.eventually (gt_mem_nhds hL)).and hI).exists
    exact ⟨α, ⟨h2.1.le, h2.2⟩, h1⟩
  · intro hL
    obtain ⟨α, h1, h2⟩ := ((h.eventually (lt_mem_nhds hL)).and hI).exists
    exact ⟨α, ⟨h2.1.le, h2.2⟩, h1⟩

theorem hardy_of_limitC (H : HardyLimitInputC) :
    Set.Infinite {t : ℝ | riemannZeta (1/2 + t * Complex.I) = 0} := by
  apply hardy_of_no_one_signed_tail
  intro T hT
  have hint := hyc_moments_integrable
  rcases hT with hp | hn
  · obtain ⟨N, hN⟩ := hyc_tail_moments_pos Xi Xi_continuous Xi_tail_nonzero T hp hint
    obtain ⟨c, hc, hl⟩ := H (2*N)
    have hneg : (-1:ℝ)^(2*N+1) * c < 0 := by
      rw [pow_succ, pow_mul]; norm_num; exact hc
    obtain ⟨α, hα, hlt⟩ := (hyc_exists_alpha _ _ hl).1 hneg
    linarith [hN (2*N) (by omega) α hα]
  · have hint' : ∀ n : ℕ, ∀ α ∈ Ico 0 (Real.pi/4),
        IntegrableOn (fun t => t^(2*n) * (Real.cosh (α * t) * (-Xi t))) (Ioi 0) := by
      intro n α hα
      have := (hint n α hα).neg
      refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
      simp only [Pi.neg_apply]; ring
    have hnz : ∀ T, ∃ t, T < t ∧ -Xi t ≠ 0 := fun T => by
      obtain ⟨t, ht, h⟩ := Xi_tail_nonzero T
      exact ⟨t, ht, neg_ne_zero.mpr h⟩
    obtain ⟨N, hN⟩ := hyc_tail_moments_pos (fun t => -Xi t) Xi_continuous.neg hnz T
      (fun t ht => neg_nonneg.mpr (hn t ht)) hint'
    obtain ⟨c, hc, hl⟩ := H (2*N+1)
    have hpos : 0 < (-1:ℝ)^(2*N+1+1) * c := by
      rw [show 2*N+1+1 = 2*(N+1) by ring, pow_mul]; norm_num; exact hc
    obtain ⟨α, hα, hgt⟩ := (hyc_exists_alpha _ _ hl).2 hpos
    have h := hN (2*N+1) (by omega) α hα
    have e : ∫ t in Ioi 0, t^(2*(2*N+1)) * (Real.cosh (α * t) * (-Xi t))
        = -∫ t in Ioi 0, t^(2*(2*N+1)) * (Real.cosh (α * t) * Xi t) := by
      rw [← integral_neg]; congr 1; funext t; ring
    linarith


open HurwitzZeta Asymptotics Filter Topology Set

/-- Riemann's strip kernel: θ(ix) - 1 - x^{-1/2}  (= 2ψ(x) - x^{-1/2}). -/
noncomputable def hyH (x : ℝ) : ℂ :=
  (((evenKernel 0 x : ℝ) : ℂ) - 1) - ((x ^ (-(1/2:ℝ)) : ℝ) : ℂ)

lemma hyA_top (r : ℝ) :
    (fun x : ℝ => ((evenKernel 0 x : ℝ) : ℂ) - 1) =O[atTop] (fun x : ℝ => x ^ r) := by
  have := (hurwitzEvenFEPair 0).hf_top r
  simpa [hurwitzEvenFEPair] using this

lemma hy_ofReal_rpow_isBigO (l : Filter ℝ) (r : ℝ) :
    (fun x : ℝ => ((x ^ r : ℝ) : ℂ)) =O[l] (fun x : ℝ => x ^ r) :=
  IsBigO.of_bound 1 (Eventually.of_forall fun x => by simp)

lemma hyH_top : hyH =O[atTop] (fun x : ℝ => x ^ (-(1/2:ℝ))) := by
  have h1 := hyA_top (-(1/2:ℝ))
  have h2 := hy_ofReal_rpow_isBigO atTop (-(1/2:ℝ))
  exact h1.sub h2

lemma hy_evenKernel_FE (x : ℝ) (hx : 0 < x) :
    evenKernel 0 x = x ^ (-(1/2:ℝ)) * evenKernel 0 x⁻¹ := by
  have h := evenKernel_functional_equation 0 x
  rw [← evenKernel_eq_cosKernel_of_zero] at h
  rw [h, Real.rpow_neg hx.le, one_div, one_div, one_div]

lemma hyH_zero : hyH =O[𝓝[>] 0] (fun x : ℝ => x ^ (-(0:ℝ))) := by
  have h1 : (fun x : ℝ => ((evenKernel 0 x⁻¹ : ℝ) : ℂ) - 1) =O[𝓝[>] 0]
      (fun x : ℝ => x⁻¹ ^ (-(1/2:ℝ))) :=
    (hyA_top (-(1/2:ℝ))).comp_tendsto tendsto_inv_nhdsGT_zero
  have h2 := hy_ofReal_rpow_isBigO (𝓝[>] (0:ℝ)) (-(1/2:ℝ))
  have h3 := h2.mul h1
  have hev : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  have h4 : (fun x : ℝ => ((x ^ (-(1/2:ℝ)) : ℝ) : ℂ) * (((evenKernel 0 x⁻¹ : ℝ) : ℂ) - 1))
      =O[𝓝[>] 0] (fun _ : ℝ => (1:ℝ)) := by
    refine h3.congr' (EventuallyEq.refl _ _) ?_
    filter_upwards [hev] with x hx
    rw [Real.inv_rpow hx.le]
    have : 0 < x ^ (-(1/2:ℝ)) := Real.rpow_pos_of_pos hx _
    field_simp
  have h5 : (fun _ : ℝ => (1:ℂ)) =O[𝓝[>] 0] (fun _ : ℝ => (1:ℝ)) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun x => by simp)
  have h6 := h4.sub h5
  have h7 : (fun x : ℝ => x ^ (-(0:ℝ))) = fun _ => (1:ℝ) := by
    funext x; simp
  rw [h7]
  refine h6.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [hev] with x hx
  simp only [hyH]
  rw [hy_evenKernel_FE x hx]
  push_cast
  ring

lemma hyH_contOn : ContinuousOn hyH (Ioi 0) := by
  unfold hyH
  apply ContinuousOn.sub
  · apply ContinuousOn.sub _ continuousOn_const
    exact Complex.continuous_ofReal.comp_continuousOn (continuousOn_evenKernel 0)
  · apply Complex.continuous_ofReal.comp_continuousOn
    exact ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (ne_of_gt hx))

theorem hyH_mellinConvergent (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1/2) :
    MellinConvergent hyH s :=
  mellinConvergent_of_isBigO_rpow (hyH_contOn.locallyIntegrableOn measurableSet_Ioi)
    hyH_top h1 hyH_zero h0


open MeasureTheory

noncomputable def hyB (x : ℝ) : ℂ := (Ioi (1:ℝ)).indicator (fun x : ℝ => ((x ^ (-(1/2:ℝ)) : ℝ) : ℂ)) x

lemma hyB_hasMellin (s : ℂ) (h1 : s.re < 1/2) : HasMellin hyB s (1 / (1/2 - s)) := by
  have hre : (s - 1 + (-(1/2:ℂ))).re < -1 := by simp; linarith
  have hint := integrableOn_Ioi_cpow_of_lt hre (show (0:ℝ) < 1 by norm_num)
  have hval := integral_Ioi_cpow_of_lt hre (show (0:ℝ) < 1 by norm_num)
  have key : ∀ t ∈ Ioi (0:ℝ), (t:ℂ) ^ (s - 1) • hyB t
      = (Ioi (1:ℝ)).indicator (fun t : ℝ => (t:ℂ) ^ (s - 1 + (-(1/2:ℂ)))) t := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    by_cases h : t ∈ Ioi (1:ℝ)
    · simp only [hyB, indicator_of_mem h, smul_eq_mul]
      rw [Complex.ofReal_cpow ht0.le, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht0.ne')]
      push_cast; ring_nf
    · simp [hyB, indicator_of_notMem h]
  have hsub : Ioi (1:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  constructor
  · unfold MellinConvergent
    refine (IntegrableOn.congr_fun ?_ (fun t ht => (key t ht).symm) measurableSet_Ioi)
    refine (integrable_indicator_iff measurableSet_Ioi).mpr ?_
    exact hint.mono_measure Measure.restrict_le_self
  · unfold mellin
    rw [setIntegral_congr_fun measurableSet_Ioi key]
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr hsub, hval]
    have hne : (s - 1 + (-(1/2:ℂ)) + 1) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hne2 : (1/2 - s) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    simp only [Complex.ofReal_one, Complex.one_cpow]
    field_simp
    ring_nf
    rw [show (1 - s*2) = -(-1 + s*2) by ring, inv_neg]

noncomputable def hyA (x : ℝ) : ℂ := (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℂ)) x

lemma hy_fmodif_ae :
    (hurwitzEvenFEPair 0).f_modif =ᵐ[MeasureTheory.volume.restrict (Ioi 0)]
      (fun x => hyH x + hyA x + hyB x) := by
  have hne : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Ioi (0:ℝ))), x ≠ 1 := by
    apply MeasureTheory.ae_restrict_of_ae
    have := (Set.countable_singleton (1:ℝ)).ae_notMem MeasureTheory.volume
    simpa using this
  filter_upwards [hne, MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx1 hx0
  have hx0' : (0:ℝ) < x := hx0
  simp only [WeakFEPair.f_modif, hyH, hyA, hyB, Pi.add_apply, hurwitzEvenFEPair]
  rcases lt_or_gt_of_ne hx1 with h | h
  · have m1 : x ∉ Ioi (1:ℝ) := by simp; linarith
    have m2 : x ∈ Ioo (0:ℝ) 1 := ⟨hx0', h⟩
    have m3 : x ∈ Ioc (0:ℝ) 1 := ⟨hx0', h.le⟩
    simp [indicator_of_notMem m1, indicator_of_mem m2, indicator_of_mem m3] <;> ring
  · have m1 : x ∈ Ioi (1:ℝ) := h
    have m2 : x ∉ Ioo (0:ℝ) 1 := by simp; intro _; linarith
    have m3 : x ∉ Ioc (0:ℝ) 1 := by simp; intro _; linarith
    simp [indicator_of_mem m1, indicator_of_notMem m2, indicator_of_notMem m3]

/-- On the strip 0 < Re s < 1/2 the Mellin transform of the strip kernel is the completed pair Λ. -/
theorem hyH_mellin (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1/2) :
    mellin hyH s = (hurwitzEvenFEPair 0).Λ s := by
  have hA : HasMellin hyA s (1 / s) := hasMellin_one_Ioc h0
  have hB := hyB_hasMellin s h1
  have hH := hyH_mellinConvergent s h0 h1
  have hHA := hasMellin_add hH hA.1
  have hHAB := hasMellin_add hHA.1 hB.1
  have hm : mellin (hurwitzEvenFEPair 0).f_modif s = mellin (fun x => hyH x + hyA x + hyB x) s := by
    unfold mellin
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioi ?_
    have := hy_fmodif_ae
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioi] at this
    filter_upwards [this] with x hx hx0
    rw [hx hx0]
  have e0 : (hurwitzEvenFEPair 0).Λ s = mellin (hurwitzEvenFEPair 0).f_modif s - 1/s - 1/(1/2 - s) := by
    rw [WeakFEPair.Λ, WeakFEPair.Λ₀]
    simp [hurwitzEvenFEPair]
  rw [e0, hm, hHAB.2, hHA.2, hA.2, hB.2]
  ring



/-! ## Mellin inversion on the critical line: Fourier transform of Xi = theta kernel -/

lemma hy_Lam_pair (w : ℂ) : (hurwitzEvenFEPair 0).Λ w = 2 * completedRiemannZeta (2*w) := by
  have : completedRiemannZeta (2*w) = (hurwitzEvenFEPair 0).Λ (2*w/2) / 2 := rfl
  rw [this, show 2*w/2 = w by ring]
  ring

lemma hy_mellin_line (y : ℝ) : mellin hyH (((1/4:ℝ):ℂ) + y * Complex.I) = 2 * (Xi (2*y) : ℂ) := by
  rw [hyH_mellin _ (by simp) (by simp; norm_num), hy_Lam_pair, ← Xi_ofReal_eq]
  congr 2
  push_cast
  ring

lemma hy_Xi_intOn : IntegrableOn Xi (Ioi 0) := by
  have h := hyc_moments_integrable 0 0 ⟨le_rfl, by positivity⟩
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp

lemma hy_Xi_int : Integrable Xi := by
  have hg : Integrable ((Ioi (0:ℝ)).indicator Xi) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hy_Xi_intOn
  have hg' : Integrable (fun t => (Ioi (0:ℝ)).indicator Xi (-t)) := hg.comp_neg
  refine (hg.add hg').congr ?_
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    have := (Set.countable_singleton (0:ℝ)).ae_notMem volume
    simpa using this
  filter_upwards [hne] with t ht
  rcases lt_or_gt_of_ne ht with h | h
  · have m1 : t ∉ Ioi (0:ℝ) := by simp; linarith
    have m2 : -t ∈ Ioi (0:ℝ) := by simp; linarith
    simp [indicator_of_notMem m1, indicator_of_mem m2, Xi_even]
  · have m1 : t ∈ Ioi (0:ℝ) := h
    have m2 : -t ∉ Ioi (0:ℝ) := by simp; linarith
    simp [indicator_of_mem m1, indicator_of_notMem m2]

lemma hy_vert_int : Complex.VerticalIntegrable (mellin hyH) (1/4) volume := by
  unfold Complex.VerticalIntegrable
  have h := ((hy_Xi_int.ofReal (𝕜 := ℂ)).comp_mul_left' (two_ne_zero (α := ℝ))).const_mul 2
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp only
  rw [hy_mellin_line]
  first | rfl | (push_cast; ring) | simp

lemma hy_cpow_exp (u : ℝ) (w : ℂ) : ((Real.exp (2*u) : ℝ) : ℂ) ^ w = Complex.exp (2*u*w) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
  push_cast; ring_nf

/-- Fourier transform of Xi on the real line is the theta kernel (Riemann/Hardy):
    ∫ e^{-iut} Ξ(t) dt = 2π e^{u/2} (θ(e^{2u}) - 1 - e^{-u}). -/
theorem hy_inversion (u : ℝ) :
    ∫ t : ℝ, Complex.exp (-Complex.I * u * t) * (Xi t : ℂ)
      = 2 * Real.pi * Complex.exp (u/2) * hyH (Real.exp (2*u)) := by
  have hx : 0 < Real.exp (2*u) := Real.exp_pos _
  have hc : ContinuousAt hyH (Real.exp (2*u)) := hyH_contOn.continuousAt (Ioi_mem_nhds hx)
  have hconv := hyH_mellinConvergent ((1/4:ℝ):ℂ) (by simp) (by simp; norm_num)
  have hinv := mellinInv_mellin_eq (1/4) hyH hx hconv hy_vert_int hc
  rw [← hinv, mellinInv]
  have e1 : ∀ y : ℝ, ((Real.exp (2*u) : ℝ) : ℂ) ^ (-(((1/4:ℝ):ℂ) + y * Complex.I)) •
      mellin hyH (((1/4:ℝ):ℂ) + y * Complex.I)
      = (2 * Complex.exp (-(u/2:ℂ))) *
          (fun t : ℝ => Complex.exp (-Complex.I * u * t) * (Xi t : ℂ)) (2 * y) := by
    intro y
    rw [hy_cpow_exp, hy_mellin_line, smul_eq_mul]
    simp only
    rw [show (2 * (u:ℂ) * -(((1/4:ℝ):ℂ) + y * Complex.I))
        = -(u/2:ℂ) + (-Complex.I * u * ((2*y : ℝ) : ℂ)) by push_cast; ring, Complex.exp_add]
    ring
  simp_rw [e1]
  rw [integral_const_mul, Measure.integral_comp_mul_left
    (fun t : ℝ => Complex.exp (-Complex.I * u * t) * (Xi t : ℂ)) 2]
  generalize (∫ t : ℝ, Complex.exp (-Complex.I * u * t) * (Xi t : ℂ)) = J
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hE : Complex.exp (u/2:ℂ) * Complex.exp (-(u/2:ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  simp only [Complex.real_smul, abs_inv, abs_two]
  push_cast
  field_simp
  first
  | linear_combination (-J) * hE
  | linear_combination J * hE
  | linear_combination (-2 * (Real.pi:ℂ) * J) * hE
  | linear_combination (2 * (Real.pi:ℂ) * J) * hE
  | linear_combination (-4 * (Real.pi:ℂ) * J) * hE
  | linear_combination (4 * (Real.pi:ℂ) * J) * hE
  | linear_combination (-2 * J) * hE
  | linear_combination (2 * J) * hE



/-! ## D: the Fourier-Laplace transform of Xi and its derivatives on the strip |Im z| < π/4 -/

lemma hy_even_int (f : ℝ → ℝ) (hf : ∀ t, f (-t) = f t) (h : IntegrableOn f (Ioi 0)) :
    Integrable f := by
  have hg : Integrable ((Ioi (0:ℝ)).indicator f) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr h
  have hg' : Integrable (fun t => (Ioi (0:ℝ)).indicator f (-t)) := hg.comp_neg
  refine (hg.add hg').congr ?_
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    have := (Set.countable_singleton (0:ℝ)).ae_notMem volume
    simpa using this
  filter_upwards [hne] with t ht
  rcases lt_or_gt_of_ne ht with h | h
  · have m1 : t ∉ Ioi (0:ℝ) := by simp; linarith
    have m2 : -t ∈ Ioi (0:ℝ) := by simp; linarith
    simp [indicator_of_notMem m1, indicator_of_mem m2, hf]
  · have m1 : t ∈ Ioi (0:ℝ) := h
    have m2 : -t ∉ Ioi (0:ℝ) := by simp; linarith
    simp [indicator_of_mem m1, indicator_of_notMem m2]

/-- weighted integrability: |t|^k e^{β|t|} |Ξ(t)| for 0 ≤ β < π/4 -/
lemma hy_wint (k : ℕ) (β : ℝ) (hβ0 : 0 ≤ β) (hβ : β < Real.pi/4) :
    Integrable (fun t : ℝ => |t|^k * Real.exp (β * |t|) * |Xi t|) := by
  apply hy_even_int
  · intro t; simp [Xi_even]
  · have h0 := hyc_moments_integrable 0 β ⟨hβ0, hβ⟩
    have h1 := hyc_moments_integrable k β ⟨hβ0, hβ⟩
    have hs := (h0.norm.add h1.norm).const_mul 2
    have hcont : Continuous (fun t : ℝ => |t|^k * Real.exp (β * |t|) * |Xi t|) := by
      have := Xi_continuous; fun_prop
    refine hs.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0:ℝ) < t := ht
    rw [abs_of_pos ht0]
    have hc : Real.exp (β * t) ≤ 2 * Real.cosh (β * t) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(β * t))]
    have hpow : t^k ≤ t^(2*0) + t^(2*k) := by
      rcases le_or_gt t 1 with h | h
      · have : t^k ≤ 1 := pow_le_one₀ ht0.le h
        simp; linarith [pow_nonneg ht0.le (2*k)]
      · have : t^k ≤ t^(2*k) := pow_le_pow_right₀ h.le (by omega)
        simp; linarith
    simp only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.cosh_pos _), abs_pow, abs_of_pos ht0]
    have hX := abs_nonneg (Xi t)
    have hC := Real.cosh_pos (β * t)
    have hE := Real.exp_pos (β * t)
    calc t^k * Real.exp (β * t) * |Xi t|
        ≤ (t^(2*0) + t^(2*k)) * (2 * Real.cosh (β * t)) * |Xi t| := by gcongr
      _ = 2 * (t^(2*0) * (Real.cosh (β * t) * |Xi t|) + t^(2*k) * (Real.cosh (β * t) * |Xi t|)) := by ring
      _ ≤ _ := by simp only [Pi.add_apply, abs_of_pos ht0]; exact le_rfl

noncomputable def hyR (m : ℕ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, (-I * t)^m * Complex.exp (-I * z * t) * (Xi t : ℂ)

lemma hy_norm_exp_le (z : ℂ) (β : ℝ) (hz : |z.im| ≤ β) (t : ℝ) :
    ‖Complex.exp (-I * z * t)‖ ≤ Real.exp (β * |t|) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have : (-I * z * t).re = z.im * t := by simp
  rw [this]
  calc z.im * t ≤ |z.im * t| := le_abs_self _
    _ = |z.im| * |t| := abs_mul _ _
    _ ≤ β * |t| := by gcongr

lemma hy_integrand_bound (m : ℕ) (z : ℂ) (β : ℝ) (hz : |z.im| ≤ β) (t : ℝ) :
    ‖(-I * t)^m * Complex.exp (-I * z * t) * (Xi t : ℂ)‖ ≤ |t|^m * Real.exp (β * |t|) * |Xi t| := by
  rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  gcongr
  exact hy_norm_exp_le z β hz t

theorem hyR_hasDerivAt (m : ℕ) (z₀ : ℂ) (hz : |z₀.im| < Real.pi/4) :
    HasDerivAt (hyR m) (hyR (m+1) z₀) z₀ := by
  set ε := (Real.pi/4 - |z₀.im|) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set β := |z₀.im| + ε with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β < Real.pi/4 := by rw [hβ, hε]; linarith
  have hball : ∀ z ∈ Metric.ball z₀ ε, |z.im| ≤ β := by
    intro z hzb
    have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
      rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
    have h2 : ‖z - z₀‖ < ε := by rwa [Metric.mem_ball, dist_eq_norm] at hzb
    have := abs_sub_abs_le_abs_sub z.im z₀.im
    rw [hβ]; linarith
  have hcont : ∀ k : ℕ, ∀ z : ℂ, Continuous (fun t : ℝ => (-I * t)^k * Complex.exp (-I * z * t) * (Xi t : ℂ)) := by
    intro k z
    have := Xi_continuous
    fun_prop
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z t => (-I * (t:ℂ))^m * Complex.exp (-I * z * t) * (Xi t : ℂ))
    (F' := fun z t => (-I * (t:ℂ))^(m+1) * Complex.exp (-I * z * t) * (Xi t : ℂ))
    (bound := fun t => |t|^(m+1) * Real.exp (β * |t|) * |Xi t|)
    (x₀ := z₀) (Metric.ball_mem_nhds z₀ hε0)
    (Eventually.of_forall fun z => (hcont m z).aestronglyMeasurable)
    ((hy_wint m (|z₀.im|) (abs_nonneg _) hz).mono' (hcont m z₀).aestronglyMeasurable
      (Eventually.of_forall fun t => hy_integrand_bound m z₀ _ le_rfl t))
    (hcont (m+1) z₀).aestronglyMeasurable
    (Eventually.of_forall fun t z hzb => hy_integrand_bound (m+1) z β (hball z hzb) t)
    (hy_wint (m+1) β hβ0 hβ1)
    (Eventually.of_forall fun t z _ => by
      have h1 : HasDerivAt (fun z : ℂ => -I * z * t) (-I * t) z := by
        have := ((hasDerivAt_id z).const_mul (-I)).mul_const (t:ℂ)
        simpa using this
      have h2 := h1.cexp
      have h3 := (h2.const_mul ((-I * (t:ℂ))^m)).mul_const (Xi t : ℂ)
      convert h3 using 1
      ring)
  exact key.2



/-! ## E: analytic continuation of the inversion identity to the strip -/

def hyS : Set ℂ := {z : ℂ | |z.im| < Real.pi/4}

lemma hyS_open : IsOpen hyS :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

lemma hyS_convex : Convex ℝ hyS := by
  intro x hx y hy a b ha hb hab
  simp only [hyS, mem_setOf_eq] at *
  have : (a • x + b • y).im = a * x.im + b * y.im := by simp
  rw [this]
  calc |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
    _ = a * |x.im| + b * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < a * (Real.pi/4) + b * (Real.pi/4) := by
      rcases ha.lt_or_eq with ha' | ha'
      · have := mul_lt_mul_of_pos_left hx ha'
        have := mul_le_mul_of_nonneg_left hy.le hb
        linarith
      · subst ha'
        have hb1 : b = 1 := by linarith
        subst hb1; simp; linarith
    _ = Real.pi/4 := by rw [← add_mul, hab, one_mul]

lemma hyR_iter (m : ℕ) : ∀ z ∈ hyS, iteratedDeriv m (hyR 0) z = hyR m z := by
  induction m with
  | zero => intro z _; simp
  | succ m ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (hyR 0) =ᶠ[𝓝 z] hyR m := by
      filter_upwards [hyS_open.mem_nhds hz] with w hw
      exact ih w hw
    rw [hev.deriv_eq]
    exact (hyR_hasDerivAt m z hz).deriv

lemma hyR_analytic : AnalyticOnNhd ℂ (hyR 0) hyS := by
  apply DifferentiableOn.analyticOnNhd _ hyS_open
  intro z hz
  exact (hyR_hasDerivAt 0 z hz).differentiableAt.differentiableWithinAt

/-- the theta kernel continued to the strip -/
noncomputable def hyK (z : ℂ) : ℂ :=
  2 * Real.pi * (Complex.exp (z/2) * jacobiTheta₂ 0 (I * Complex.exp (2*z))
    - Complex.exp (z/2) - Complex.exp (-(z/2)))

lemma hy_im_pos (z : ℂ) (hz : z ∈ hyS) : 0 < (I * Complex.exp (2*z)).im := by
  have h1 : (I * Complex.exp (2*z)).im = (Complex.exp (2*z)).re := by simp
  rw [h1, Complex.exp_re]
  apply mul_pos (Real.exp_pos _)
  apply Real.cos_pos_of_mem_Ioo
  simp only [hyS, mem_setOf_eq] at hz
  have : (2*z).im = 2 * z.im := by simp
  rw [this]
  constructor <;> [skip; skip] <;> cases abs_lt.mp hz <;> linarith

lemma hyK_analytic : AnalyticOnNhd ℂ hyK hyS := by
  apply DifferentiableOn.analyticOnNhd _ hyS_open
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  unfold hyK
  have hθ : DifferentiableAt ℂ (fun z : ℂ => jacobiTheta₂ 0 (I * Complex.exp (2*z))) z := by
    have h1 : DifferentiableAt ℂ (fun z : ℂ => I * Complex.exp (2*z)) z := by fun_prop
    exact (differentiableAt_jacobiTheta₂_snd 0 (hy_im_pos z hz)).comp z h1
  have := hθ
  fun_prop

lemma hy_evenKernel_theta (x : ℝ) : ((evenKernel 0 x : ℝ) : ℂ) = jacobiTheta₂ 0 (I * x) := by
  have h := evenKernel_def 0 x
  simp only [Complex.ofReal_zero, zero_mul, mul_zero, neg_zero, zero_pow two_ne_zero,
    Complex.exp_zero, one_mul] at h
  have h0 : ((0:ℝ) : UnitAddCircle) = 0 := by simp
  rw [h0] at h
  rw [h]

lemma hyR_eq_K_real (u : ℝ) : hyR 0 u = hyK u := by
  have h := hy_inversion u
  unfold hyR
  simp only [pow_zero, one_mul]
  rw [h, hyK, hyH, hy_evenKernel_theta]
  have hr : (Real.exp (2*u)) ^ (-(1/2:ℝ)) = Real.exp (-u) := by
    rw [← Real.exp_mul]; ring_nf
  rw [hr]
  push_cast
  have e1 : Complex.exp (u/2) * Complex.exp (-u) = Complex.exp (-(u/2)) := by
    rw [← Complex.exp_add]; ring_nf
  linear_combination (-2 * (Real.pi:ℂ)) * e1

theorem hyR_eq_K : Set.EqOn (hyR 0) hyK hyS := by
  have h0 : (0:ℂ) ∈ hyS := by simp [hyS]; positivity
  apply hyR_analytic.eqOn_of_preconnected_of_frequently_eq hyK_analytic hyS_convex.isPreconnected h0
  have ht : Filter.Tendsto (fun n : ℕ => ((1/((n:ℝ)+1) : ℝ) : ℂ)) Filter.atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 := (Complex.continuous_ofReal.tendsto 0).comp this
      rw [Complex.ofReal_zero] at h2
      exact h2
    · refine Eventually.of_forall fun n => ?_
      simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero]
      positivity
  apply ht.frequently
  exact Frequently.of_forall fun n => hyR_eq_K_real _



/-! ## F: Hardy moments are derivatives of the transform at iα -/

lemma hy_even_integral (f : ℝ → ℝ) (hf : ∀ t, f (-t) = f t) (h : IntegrableOn f (Ioi 0)) :
    ∫ t, f t = 2 * ∫ t in Ioi 0, f t := by
  have hg : Integrable ((Ioi (0:ℝ)).indicator f) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr h
  have hg' : Integrable (fun t => (Ioi (0:ℝ)).indicator f (-t)) := hg.comp_neg
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    have := (Set.countable_singleton (0:ℝ)).ae_notMem volume
    simpa using this
  have hae : f =ᵐ[volume] fun t => (Ioi (0:ℝ)).indicator f t + (Ioi (0:ℝ)).indicator f (-t) := by
    filter_upwards [hne] with t ht
    rcases lt_or_gt_of_ne ht with h | h
    · have m1 : t ∉ Ioi (0:ℝ) := by simp; linarith
      have m2 : -t ∈ Ioi (0:ℝ) := by simp; linarith
      simp [indicator_of_notMem m1, indicator_of_mem m2, hf]
    · have m1 : t ∈ Ioi (0:ℝ) := h
      have m2 : -t ∉ Ioi (0:ℝ) := by simp; linarith
      simp [indicator_of_mem m1, indicator_of_notMem m2]
  rw [integral_congr_ae hae, integral_add hg hg',
    integral_neg_eq_self (fun t => (Ioi (0:ℝ)).indicator f t), integral_indicator measurableSet_Ioi]
  ring

lemma hy_odd_integral (f : ℝ → ℝ) (hf : ∀ t, f (-t) = -f t) : ∫ t, f t = 0 := by
  have h := integral_neg_eq_self f volume
  simp only [hf, integral_neg] at h
  linarith

lemma hy_moment_real (n : ℕ) (α : ℝ) (hα0 : 0 ≤ α) (hα : α < Real.pi/4) :
    ∫ t : ℝ, t^(2*n) * Real.exp (α * t) * Xi t
      = 2 * ∫ t in Ioi 0, t^(2*n) * (Real.cosh (α * t) * Xi t) := by
  have hI := hy_wint (2*n) α hα0 hα
  have hcont : ∀ g : ℝ → ℝ, Continuous g → Continuous (fun t : ℝ => t^(2*n) * g t * Xi t) := by
    intro g hg; have := Xi_continuous; fun_prop
  have hdom : ∀ g : ℝ → ℝ, Continuous g → (∀ t, |g t| ≤ Real.exp (α * |t|)) →
      Integrable (fun t : ℝ => t^(2*n) * g t * Xi t) := by
    intro g hg hb
    refine hI.mono' (hcont g hg).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, pow_abs]
    gcongr
    exact hb t
  have hch : ∀ t : ℝ, |Real.cosh (α * t)| ≤ Real.exp (α * |t|) := by
    intro t
    rw [abs_of_pos (Real.cosh_pos _), ← Real.cosh_abs, abs_mul, abs_of_nonneg hα0]
    exact cosh_le_exp_of_nonneg _ (by positivity)
  have hsh : ∀ t : ℝ, |Real.sinh (α * t)| ≤ Real.exp (α * |t|) := by
    intro t
    rw [Real.abs_sinh, abs_mul, abs_of_nonneg hα0]
    have := Real.cosh_pos (α * |t|)
    rw [Real.sinh_eq, Real.exp_neg] at *
    have h1 := Real.exp_pos (α * |t|)
    have h2 : 0 < (Real.exp (α * |t|))⁻¹ := inv_pos.mpr h1
    linarith
  have hC := hdom (fun t => Real.cosh (α * t)) (by fun_prop) hch
  have hS := hdom (fun t => Real.sinh (α * t)) (by fun_prop) hsh
  have e : (fun t : ℝ => t^(2*n) * Real.exp (α * t) * Xi t)
      = fun t => t^(2*n) * Real.cosh (α * t) * Xi t + t^(2*n) * Real.sinh (α * t) * Xi t := by
    funext t; rw [← Real.cosh_add_sinh (α * t)]; ring
  rw [e, integral_add hC hS]
  rw [hy_odd_integral (fun t => t^(2*n) * Real.sinh (α * t) * Xi t) (by
    intro t; simp only [mul_neg, Real.sinh_neg, Xi_even, Even.neg_pow (even_two_mul n)]; ring)]
  rw [add_zero, hy_even_integral (fun t => t^(2*n) * Real.cosh (α * t) * Xi t) (by
    intro t; simp only [mul_neg, Real.cosh_neg, Xi_even, Even.neg_pow (even_two_mul n)])
    (hC.integrableOn)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => by ring)

theorem hy_moment_eq (n : ℕ) (α : ℝ) (hα0 : 0 ≤ α) (hα : α < Real.pi/4) :
    ((∫ t in Ioi 0, t^(2*n) * (Real.cosh (α * t) * Xi t) : ℝ) : ℂ)
      = (-1)^n / 2 * iteratedDeriv (2*n) hyK (I * α) := by
  have hz : I * (α:ℂ) ∈ hyS := by
    simp [hyS, abs_of_nonneg hα0]; exact hα
  have hK : iteratedDeriv (2*n) hyK (I * α) = hyR (2*n) (I * α) := by
    have hev : hyK =ᶠ[𝓝 (I * (α:ℂ))] hyR 0 := by
      filter_upwards [hyS_open.mem_nhds hz] with w hw
      exact (hyR_eq_K hw).symm
    rw [hev.iteratedDeriv_eq, hyR_iter (2*n) _ hz]
  rw [hK, hyR]
  have hpt : ∀ t : ℝ, (-I * t)^(2*n) * Complex.exp (-I * (I * α) * t) * (Xi t : ℂ)
      = (-1)^n * ((t^(2*n) * Real.exp (α * t) * Xi t : ℝ) : ℂ) := by
    intro t
    have h1 : (-I * (t:ℂ))^(2*n) = (-1)^n * (t:ℂ)^(2*n) := by
      rw [pow_mul, pow_mul, show (-I * (t:ℂ))^2 = -1 * (t:ℂ)^2 by
        rw [mul_pow, neg_pow, Complex.I_sq]; ring, mul_pow]
    have h2 : -I * (I * (α:ℂ)) * t = ((α * t : ℝ) : ℂ) := by
      push_cast; rw [show -I * (I * (α:ℂ)) * t = -(I*I) * α * t by ring, Complex.I_mul_I]; ring
    rw [h1, h2, ← Complex.ofReal_exp]
    push_cast; ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_complex_ofReal, hy_moment_real n α hα0 hα]
  have hn : ((-1:ℂ))^n * (-1)^n = 1 := by rw [← mul_pow]; norm_num
  push_cast
  linear_combination (-(((∫ t in Ioi 0, t^(2*n) * (Real.cosh (α * t) * Xi t) : ℝ) : ℂ))) * hn


open Complex

/-- the constant: ∑ over ℤ of exp(-π n² + π n) -/
noncomputable def hyC : ℝ := ∑' n : ℤ, Real.exp (-Real.pi * (n:ℝ)^2 + Real.pi * n)

lemma hy_term_norm_one (n : ℤ) :
    ‖jacobiTheta₂_term n (-I/2) I‖ = Real.exp (-Real.pi * (n:ℝ)^2 + Real.pi * n) := by
  rw [norm_jacobiTheta₂_term]
  congr 1
  simp
  ring

lemma hy_summable_C : Summable (fun n : ℤ => Real.exp (-Real.pi * (n:ℝ)^2 + Real.pi * n)) := by
  have h : Summable (fun n : ℤ => jacobiTheta₂_term n (-I/2) I) :=
    (summable_jacobiTheta₂_term_iff _ _).mpr (by simp)
  have h2 := summable_norm_iff.mpr h
  simpa [hy_term_norm_one] using h2

lemma hy_int_nonneg (n : ℤ) : (0:ℝ) ≤ (n:ℝ)^2 - n := by
  have : (0:ℤ) ≤ n^2 - n := by nlinarith [sq_nonneg (n:ℤ), sq_nonneg (n-1)]
  rcases le_or_gt n 0 with h | h
  · have h0 : (n:ℝ) ≤ 0 := by exact_mod_cast h
    nlinarith [sq_nonneg (n:ℝ)]
  · have h1 : (1:ℝ) ≤ n := by exact_mod_cast h
    nlinarith

lemma hy_term_bound (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (n : ℤ) :
    ‖jacobiTheta₂_term n (-I / (2*δ)) (I / δ)‖ ≤ Real.exp (-Real.pi * (n:ℝ)^2 + Real.pi * n) := by
  rw [norm_jacobiTheta₂_term]
  apply Real.exp_le_exp.mpr
  have him1 : (I / (δ:ℂ)).im = 1/δ := by
    rw [show I / (δ:ℂ) = ((1/δ : ℝ) : ℂ) * I by push_cast; ring]
    simp
  have him2 : (-I / (2*(δ:ℂ))).im = -(1/(2*δ)) := by
    rw [show -I / (2*(δ:ℂ)) = ((-(1/(2*δ)) : ℝ) : ℂ) * I by push_cast; ring]
    simp
  rw [him1, him2]
  have hn := hy_int_nonneg n
  have hinv : 1 ≤ 1/δ := by rw [le_div_iff₀ hδ]; linarith
  have e : -Real.pi * (n:ℝ)^2 * (1/δ) - 2 * Real.pi * n * (-(1/(2*δ)))
      = -(Real.pi * ((n:ℝ)^2 - n)) * (1/δ) := by field_simp; ring
  rw [e]
  have hp : 0 ≤ Real.pi * ((n:ℝ)^2 - n) := mul_nonneg Real.pi_pos.le hn
  nlinarith

lemma hy_theta_dual_bound (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ‖jacobiTheta₂ (-I / (2*δ)) (I / δ)‖ ≤ hyC := by
  have him : 0 < (I / (δ:ℂ)).im := by
    rw [show I / (δ:ℂ) = ((1/δ : ℝ) : ℂ) * I by push_cast; ring]
    simp; positivity
  have hs : Summable (fun n : ℤ => jacobiTheta₂_term n (-I / (2*δ)) (I / δ)) :=
    (summable_jacobiTheta₂_term_iff _ _).mpr him
  rw [jacobiTheta₂]
  calc ‖∑' n : ℤ, jacobiTheta₂_term n (-I / (2*δ)) (I / δ)‖
      ≤ ∑' n : ℤ, ‖jacobiTheta₂_term n (-I / (2*δ)) (I / δ)‖ :=
        norm_tsum_le_tsum_norm (summable_norm_iff.mpr hs)
    _ ≤ hyC := Summable.tsum_le_tsum (fun n => hy_term_bound δ hδ hδ1 n)
        (summable_norm_iff.mpr hs) hy_summable_C

/-- Theta boundary behaviour at the cusp 1: the alternating theta sum
    θ₂(1/2, iδ) = ∑ (-1)^n e^{-π n² δ} is O(δ^{-1/2} e^{-π/(4δ)}). -/
theorem hy_theta_half_bound (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ‖jacobiTheta₂ (1/2) (I * δ)‖ ≤ hyC * Real.exp (-Real.pi / (4*δ)) / Real.sqrt δ := by
  have hδc : (δ:ℂ) ≠ 0 := ofReal_ne_zero.mpr hδ.ne'
  rw [jacobiTheta₂_functional_equation]
  have e1 : -I * (I * (δ:ℂ)) = (δ:ℂ) := by
    have : -I * (I * (δ:ℂ)) = -(I*I) * δ := by ring
    rw [this, I_mul_I]; ring
  have e2 : (1/2:ℂ) / (I * δ) = -I / (2*δ) := by
    field_simp
    ring_nf
    rw [I_sq]; ring
  have e3 : (-1:ℂ) / (I * δ) = I / δ := by
    field_simp
    ring_nf
    rw [I_sq]
  have e4 : -(Real.pi:ℂ) * I * (1/2)^2 / (I * δ) = ((-Real.pi / (4*δ) : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [e1, e2, e3, e4]
  have hsq : ‖(δ:ℂ) ^ (1/2:ℂ)‖ = Real.sqrt δ := by
    rw [norm_cpow_eq_rpow_re_of_pos hδ]
    simp [Real.sqrt_eq_rpow]
  rw [norm_mul, norm_mul, norm_div, norm_one, hsq, norm_exp_ofReal]
  have hb := hy_theta_dual_bound δ hδ hδ1
  have hsp : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hE := Real.exp_pos (-Real.pi / (4*δ))
  rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hsp]
  nlinarith [norm_nonneg (jacobiTheta₂ (-I / (2*δ)) (I / δ))]



/-! ## G1/G2: theta at the cusp, general σ in the upper half-plane -/

lemma hy_term_shift (n : ℤ) (τ : ℂ) :
    jacobiTheta₂_term n 0 τ = jacobiTheta₂_term n (1/2) (τ + 1) := by
  unfold jacobiTheta₂_term
  have h : ∃ k : ℤ, (n:ℤ)^2 + n = 2 * k := by
    rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨n * k + k, by subst hk; ring⟩
    · exact ⟨n * (k + 1), by subst hk; ring⟩
  obtain ⟨k, hk⟩ := h
  have hk' : ((n:ℂ))^2 + n = 2 * k := by exact_mod_cast hk
  have : 2 * ↑Real.pi * I * (n:ℂ) * (1/2) + ↑Real.pi * I * (n:ℂ)^2 * (τ + 1)
      = (2 * ↑Real.pi * I * (n:ℂ) * 0 + ↑Real.pi * I * (n:ℂ)^2 * τ) + (k:ℂ) * (2 * ↑Real.pi * I) := by
    linear_combination (↑Real.pi * I) * hk'
  rw [this, Complex.exp_add (2 * ↑Real.pi * I * (n:ℂ) * 0 + ↑Real.pi * I * (n:ℂ)^2 * τ),
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem hy_theta_shift (τ : ℂ) : jacobiTheta₂ 0 τ = jacobiTheta₂ (1/2) (τ + 1) := by
  unfold jacobiTheta₂
  exact tsum_congr (fun n => hy_term_shift n τ)

lemma hy_term_bound_gen (σ : ℂ) (Y : ℝ) (hY : Y = (-1/σ).im) (hY1 : 1 ≤ Y) (n : ℤ) :
    ‖jacobiTheta₂_term n ((1/2) / σ) (-1/σ)‖ ≤ Real.exp (-Real.pi * (n:ℝ)^2 + Real.pi * n) := by
  rw [norm_jacobiTheta₂_term]
  apply Real.exp_le_exp.mpr
  have him2 : ((1/2) / σ).im = -(Y/2) := by
    rw [hY, show (1/2:ℂ)/σ = -(1/2) * (-1/σ) by ring]
    simp <;> ring
  rw [← hY, him2]
  have hn := hy_int_nonneg n
  have e : -Real.pi * (n:ℝ)^2 * Y - 2 * Real.pi * n * (-(Y/2))
      = -(Real.pi * ((n:ℝ)^2 - n)) * Y := by ring
  rw [e]
  have hp : 0 ≤ Real.pi * ((n:ℝ)^2 - n) := mul_nonneg Real.pi_pos.le hn
  nlinarith

theorem hy_theta_half_gen (σ : ℂ) (hσ : 0 < σ.im) (hY1 : 1 ≤ (-1/σ).im) :
    ‖jacobiTheta₂ (1/2) σ‖ ≤ hyC * Real.exp (-(Real.pi/4) * (-1/σ).im) / ‖-I * σ‖ ^ (1/2:ℝ) := by
  have hσ0 : σ ≠ 0 := by intro h; rw [h] at hσ; simp at hσ
  rw [jacobiTheta₂_functional_equation]
  have hs : Summable (fun n : ℤ => jacobiTheta₂_term n ((1/2) / σ) (-1/σ)) :=
    (summable_jacobiTheta₂_term_iff _ _).mpr (by linarith)
  have hb : ‖jacobiTheta₂ ((1/2) / σ) (-1/σ)‖ ≤ hyC := by
    rw [jacobiTheta₂]
    calc ‖∑' n : ℤ, jacobiTheta₂_term n ((1/2) / σ) (-1/σ)‖
        ≤ ∑' n : ℤ, ‖jacobiTheta₂_term n ((1/2) / σ) (-1/σ)‖ :=
          norm_tsum_le_tsum_norm (summable_norm_iff.mpr hs)
      _ ≤ hyC := Summable.tsum_le_tsum (fun n => hy_term_bound_gen σ _ rfl hY1 n)
          (summable_norm_iff.mpr hs) hy_summable_C
  have hE : ‖Complex.exp (-↑Real.pi * I * (1/2) ^ 2 / σ)‖ = Real.exp (-(Real.pi/4) * (-1/σ).im) := by
    rw [Complex.norm_exp]
    congr 1
    rw [show -↑Real.pi * I * (1/2:ℂ) ^ 2 / σ = ((Real.pi/4 : ℝ) : ℂ) * (I * (-1/σ)) by
      push_cast; field_simp; ring]
    rw [Complex.re_ofReal_mul]
    simp
  have hnz : (-I * σ) ≠ 0 := mul_ne_zero (by simp) hσ0
  have hpow : ‖(-I * σ) ^ (1/2:ℂ)‖ = ‖-I * σ‖ ^ (1/2:ℝ) := by
    have hre : (0:ℝ) < (-I * σ).re := by simp; exact hσ
    rw [Complex.norm_cpow_of_ne_zero hnz]
    have harg : |(-I * σ).arg| < Real.pi / 2 := by
      rw [Complex.abs_arg_lt_pi_div_two_iff]; left; exact hre
    simp
  rw [norm_mul, norm_mul, norm_div, norm_one, hpow, hE]
  have hp : 0 < ‖-I * σ‖ ^ (1/2:ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hnz) _
  have hE0 := Real.exp_pos (-(Real.pi/4) * (-1/σ).im)
  rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hp]
  nlinarith [norm_nonneg (jacobiTheta₂ ((1/2) / σ) (-1/σ))]



/-! ## G3: geometry of σ(z) = I e^{2z} + 1 near the boundary point z = iπ/4 -/

noncomputable def hySig (z : ℂ) : ℂ := I * Complex.exp (2 * z) + 1

lemma hySig_eq (δ : ℝ) (w : ℂ) :
    hySig (I * ((Real.pi/4 - δ : ℝ) : ℂ) + w) = 1 - Complex.exp (-2 * I * δ + 2 * w) := by
  unfold hySig
  have h : 2 * (I * ((Real.pi/4 - δ : ℝ) : ℂ) + w) = ((Real.pi/2 : ℝ) : ℂ) * I + (-2 * I * δ + 2 * w) := by
    push_cast; ring
  rw [h, Complex.exp_add]
  have hI : Complex.exp (((Real.pi/2 : ℝ) : ℂ) * I) = I := by
    rw [show ((Real.pi/2 : ℝ) : ℂ) * I = (Real.pi/2 : ℂ) * I by push_cast; ring]
    rw [Complex.exp_mul_I]
    rw [show (Real.pi/2 : ℂ) = ((Real.pi/2 : ℝ) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [hI]
  have : I * (I * Complex.exp (-2 * I * δ + 2 * w)) = -(Complex.exp (-2 * I * δ + 2 * w)) := by
    rw [← mul_assoc, Complex.I_mul_I]; ring
  rw [this]; ring

theorem hySig_bounds (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1/32) (w : ℂ) (hw : ‖w‖ ≤ δ/2) :
    δ/2 ≤ (hySig (I * ((Real.pi/4 - δ : ℝ) : ℂ) + w)).im ∧
    ‖hySig (I * ((Real.pi/4 - δ : ℝ) : ℂ) + w)‖ ≤ 4 * δ := by
  rw [hySig_eq]
  set ζ : ℂ := -2 * I * δ + 2 * w with hζ
  have hζn : ‖ζ‖ ≤ 3 * δ := by
    calc ‖ζ‖ ≤ ‖-2 * I * (δ:ℂ)‖ + ‖2 * w‖ := norm_add_le _ _
      _ = 2 * δ + 2 * ‖w‖ := by
        rw [norm_mul, norm_mul, norm_mul, norm_neg]; simp [abs_of_pos hδ]
      _ ≤ 3 * δ := by linarith
  have hζ1 : ‖ζ‖ ≤ 1 := by linarith
  have hE := Complex.norm_exp_sub_one_sub_id_le hζ1
  set E := Complex.exp ζ - 1 - ζ with hEdef
  have hσ : 1 - Complex.exp ζ = -ζ - E := by rw [hEdef]; ring
  rw [hσ]
  have hEn : ‖E‖ ≤ 9 * δ^2 := by
    calc ‖E‖ ≤ ‖ζ‖^2 := hE
      _ ≤ (3*δ)^2 := by gcongr
      _ = 9 * δ^2 := by ring
  constructor
  · have hEim : E.im ≤ 9 * δ^2 := (Complex.im_le_norm E).trans hEn
    have hwim : w.im ≤ δ/2 := (Complex.im_le_norm w).trans hw
    have hzim : ζ.im = -2 * δ + 2 * w.im := by rw [hζ]; simp
    have : (-ζ - E).im = 2 * δ - 2 * w.im - E.im := by simp [hzim]; ring
    rw [this]
    nlinarith
  · calc ‖-ζ - E‖ ≤ ‖-ζ‖ + ‖E‖ := norm_sub_le _ _
      _ ≤ 3 * δ + 9 * δ^2 := by rw [norm_neg]; linarith
      _ ≤ 4 * δ := by nlinarith

theorem hySig_Y (σ : ℂ) (δ : ℝ) (hδ : 0 < δ) (h1 : δ/2 ≤ σ.im) (h2 : ‖σ‖ ≤ 4 * δ) :
    1 / (32 * δ) ≤ (-1/σ).im := by
  have hpos : 0 < σ.im := by linarith
  have hσ0 : σ ≠ 0 := by intro h; rw [h] at hpos; simp at hpos
  have hn : 0 < ‖σ‖ := norm_pos_iff.mpr hσ0
  have e : (-1/σ).im = σ.im / ‖σ‖^2 := by
    rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, Complex.normSq_eq_norm_sq]
    ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have : ‖σ‖^2 ≤ 16 * δ^2 := by nlinarith [norm_nonneg σ]
  nlinarith



/-! ## G: the boundary limit at α → π/4 (theta at the cusp + Cauchy estimates) -/

noncomputable def hyT (z : ℂ) : ℂ := Complex.exp (z/2) * jacobiTheta₂ 0 (I * Complex.exp (2*z))

lemma hyT_diffAt (z : ℂ) (hz : 0 < (I * Complex.exp (2*z)).im) : DifferentiableAt ℂ hyT z := by
  unfold hyT
  have hθ : DifferentiableAt ℂ (fun z : ℂ => jacobiTheta₂ 0 (I * Complex.exp (2*z))) z := by
    have h1 : DifferentiableAt ℂ (fun z : ℂ => I * Complex.exp (2*z)) z := by fun_prop
    exact (differentiableAt_jacobiTheta₂_snd 0 hz).comp z h1
  have := hθ
  fun_prop

lemma hyT_analytic : AnalyticOnNhd ℂ hyT hyS := by
  apply DifferentiableOn.analyticOnNhd _ hyS_open
  intro z hz
  exact (hyT_diffAt z (hy_im_pos z hz)).differentiableWithinAt

lemma hySig_im (z : ℂ) : (hySig z).im = (I * Complex.exp (2*z)).im := by
  simp [hySig]

lemma hyT_eq_sig (z : ℂ) : hyT z = Complex.exp (z/2) * jacobiTheta₂ (1/2) (hySig z) := by
  unfold hyT hySig
  rw [hy_theta_shift]

lemma hyK_split : hyK = fun z => (2 * Real.pi : ℂ) * hyT z - (2 * Real.pi : ℂ) * Complex.exp ((1/2:ℂ) * z)
    - (2 * Real.pi : ℂ) * Complex.exp ((-1/2:ℂ) * z) := by
  funext z
  unfold hyK hyT
  rw [show z/2 = (1/2:ℂ) * z by ring, show -((1/2:ℂ) * z) = (-1/2:ℂ) * z by ring]
  ring

lemma hy_iter_cmul (m : ℕ) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) (hf : ContDiffAt ℂ m f z) :
    iteratedDeriv m (fun z => c * f z) z = c * iteratedDeriv m f z := by
  have : (fun z => c * f z) = c • f := by funext w; simp [smul_eq_mul]
  rw [this, iteratedDeriv_const_smul hf c, smul_eq_mul]

lemma hyK_iter (m : ℕ) (z : ℂ) (hz : z ∈ hyS) :
    iteratedDeriv m hyK z = (2 * Real.pi : ℂ) * iteratedDeriv m hyT z
      - (2 * Real.pi : ℂ) * ((1/2:ℂ)^m * Complex.exp ((1/2:ℂ) * z))
      - (2 * Real.pi : ℂ) * ((-1/2:ℂ)^m * Complex.exp ((-1/2:ℂ) * z)) := by
  have hT : ContDiffAt ℂ m hyT z := (hyT_analytic z hz).contDiffAt
  have hE1 : ContDiffAt ℂ m (fun z : ℂ => Complex.exp ((1/2:ℂ) * z)) z := by fun_prop
  have hE2 : ContDiffAt ℂ m (fun z : ℂ => Complex.exp ((-1/2:ℂ) * z)) z := by fun_prop
  have h1 : ContDiffAt ℂ m (fun z => (2 * Real.pi : ℂ) * hyT z) z := hT.const_smul (2 * Real.pi : ℂ)
  have h2 : ContDiffAt ℂ m (fun z => (2 * Real.pi : ℂ) * Complex.exp ((1/2:ℂ) * z)) z :=
    hE1.const_smul (2 * Real.pi : ℂ)
  have h3 : ContDiffAt ℂ m (fun z => (2 * Real.pi : ℂ) * Complex.exp ((-1/2:ℂ) * z)) z :=
    hE2.const_smul (2 * Real.pi : ℂ)
  have e : hyK = ((fun z => (2 * Real.pi : ℂ) * hyT z) - (fun z => (2 * Real.pi : ℂ) * Complex.exp ((1/2:ℂ) * z)))
      - (fun z => (2 * Real.pi : ℂ) * Complex.exp ((-1/2:ℂ) * z)) := by
    rw [hyK_split]; rfl
  have h12 : ContDiffAt ℂ m ((fun z => (2 * Real.pi : ℂ) * hyT z) - (fun z => (2 * Real.pi : ℂ) * Complex.exp ((1/2:ℂ) * z))) z := h1.sub h2
  rw [e, iteratedDeriv_sub h12 h3, iteratedDeriv_sub h1 h2,
    hy_iter_cmul _ _ _ _ hT, hy_iter_cmul _ _ _ _ hE1, hy_iter_cmul _ _ _ _ hE2,
    iteratedDeriv_cexp_const_mul, iteratedDeriv_cexp_const_mul]

lemma hyT_sphere (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1/32) (z : ℂ)
    (hz : ‖z - I * ((Real.pi/4 - δ : ℝ) : ℂ)‖ ≤ δ/2) :
    0 < (I * Complex.exp (2*z)).im ∧
    ‖hyT z‖ ≤ Real.exp 1 * hyC * Real.exp (-(Real.pi/128) * (1/δ)) / (δ/2) := by
  set w := z - I * ((Real.pi/4 - δ : ℝ) : ℂ) with hw
  have hzw : z = I * ((Real.pi/4 - δ : ℝ) : ℂ) + w := by rw [hw]; ring
  obtain ⟨hIm, hN⟩ := hySig_bounds δ hδ hδ1 w hz
  rw [← hzw] at hIm hN
  have hY := hySig_Y (hySig z) δ hδ hIm hN
  have hpos : 0 < (hySig z).im := by linarith
  refine ⟨by rw [← hySig_im]; exact hpos, ?_⟩
  have hY1 : 1 ≤ (-1 / hySig z).im := by
    have : 1 ≤ 1 / (32 * δ) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hθ := hy_theta_half_gen (hySig z) hpos hY1
  rw [hyT_eq_sig, norm_mul]
  have hC0 : 0 ≤ hyC := tsum_nonneg (fun n => (Real.exp_pos _).le)
  have hexp : ‖Complex.exp (z/2)‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have h1 : (z/2).re = z.re / 2 := by simp
    have h2 : z.re = w.re := by rw [hzw]; simp
    have h3 : w.re ≤ δ/2 := (Complex.re_le_norm w).trans hz
    rw [h1, h2]; linarith
  have hE : Real.exp (-(Real.pi/4) * (-1 / hySig z).im) ≤ Real.exp (-(Real.pi/128) * (1/δ)) := by
    apply Real.exp_le_exp.mpr
    have : (Real.pi/128) * (1/δ) = (Real.pi/4) * (1 / (32 * δ)) := by field_simp; ring
    nlinarith [Real.pi_pos]
  have hσn : δ/2 ≤ ‖-I * hySig z‖ := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact hIm.trans (Complex.im_le_norm _)
  have hd1 : δ/2 ≤ 1 := by linarith
  have hd0 : 0 < δ/2 := by positivity
  have hpow : δ/2 ≤ ‖-I * hySig z‖ ^ (1/2:ℝ) := by
    calc δ/2 = (δ/2) ^ (1:ℝ) := (Real.rpow_one _).symm
      _ ≤ (δ/2) ^ (1/2:ℝ) := Real.rpow_le_rpow_of_exponent_ge hd0 hd1 (by norm_num)
      _ ≤ ‖-I * hySig z‖ ^ (1/2:ℝ) := Real.rpow_le_rpow hd0.le hσn (by norm_num)
  have hθ' : ‖jacobiTheta₂ (1/2) (hySig z)‖ ≤ hyC * Real.exp (-(Real.pi/128) * (1/δ)) / (δ/2) := by
    refine hθ.trans ?_
    have hp : 0 < ‖-I * hySig z‖ ^ (1/2:ℝ) := lt_of_lt_of_le hd0 hpow
    rw [div_le_div_iff₀ hp hd0]
    have := mul_le_mul_of_nonneg_left hE hC0
    have hq : 0 ≤ hyC * Real.exp (-(Real.pi/128) * (1/δ)) := by positivity
    nlinarith
  calc ‖Complex.exp (z/2)‖ * ‖jacobiTheta₂ (1/2) (hySig z)‖
      ≤ Real.exp 1 * (hyC * Real.exp (-(Real.pi/128) * (1/δ)) / (δ/2)) :=
        mul_le_mul hexp hθ' (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp 1 * hyC * Real.exp (-(Real.pi/128) * (1/δ)) / (δ/2) := by ring

theorem hyT_cauchy (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1/32) :
    ‖iteratedDeriv m hyT (I * ((Real.pi/4 - δ : ℝ) : ℂ))‖
      ≤ (m.factorial * Real.exp 1 * hyC * 2^(m+1)) * ((1/δ)^(m+1) * Real.exp (-(Real.pi/128) * (1/δ))) := by
  have hr : 0 < δ/2 := by positivity
  have hD : DiffContOnCl ℂ hyT (Metric.ball (I * ((Real.pi/4 - δ : ℝ) : ℂ)) (δ/2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    exact (hyT_diffAt z (hyT_sphere δ hδ hδ1 z hz).1).differentiableWithinAt
  have hS : ∀ z ∈ Metric.sphere (I * ((Real.pi/4 - δ : ℝ) : ℂ)) (δ/2),
      ‖hyT z‖ ≤ Real.exp 1 * hyC * Real.exp (-(Real.pi/128) * (1/δ)) / (δ/2) := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    exact (hyT_sphere δ hδ hδ1 z hz.le).2
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n := m) hr hD hS
  refine h.trans (le_of_eq ?_)
  have hδ0 : δ ≠ 0 := hδ.ne'
  field_simp
  have a1 : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ0
  have a2 : δ^m * δ⁻¹^m = 1 := by rw [← mul_pow, mul_inv_cancel₀ hδ0, one_pow]
  have a3 : (1/2:ℝ)^m * 2^m = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-(2 * hyC * (δ^m * δ⁻¹^m) * ((1/2:ℝ)^m * 2^m))) * a1
    + (-(2 * hyC * ((1/2:ℝ)^m * 2^m))) * a2 + (-(2 * hyC)) * a3

lemma hy_xpow_lim (k : ℕ) (b : ℝ) (hb : 0 < b) :
    Tendsto (fun x : ℝ => x^k * Real.exp (-b * x)) atTop (𝓝 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) b hb
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.rpow_natCast]

theorem hyT_lim (m : ℕ) :
    Tendsto (fun α : ℝ => iteratedDeriv m hyT (I * α)) (𝓝[<] (Real.pi/4)) (𝓝 0) := by
  have hδ : Tendsto (fun α : ℝ => Real.pi/4 - α) (𝓝[<] (Real.pi/4)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun α : ℝ => Real.pi/4 - α) (𝓝 (Real.pi/4)) (𝓝 (Real.pi/4 - Real.pi/4)) :=
        (continuous_const.sub continuous_id).tendsto _
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with α hα
      simp only [mem_Ioi]; simp only [mem_Iio] at hα; linarith
  have hx : Tendsto (fun α : ℝ => 1 / (Real.pi/4 - α)) (𝓝[<] (Real.pi/4)) atTop := by
    simp only [one_div]
    exact tendsto_inv_nhdsGT_zero.comp hδ
  have hB := ((hy_xpow_lim (m+1) (Real.pi/128) (by positivity)).comp hx).const_mul
    ((m.factorial : ℝ) * Real.exp 1 * hyC * 2^(m+1))
  rw [mul_zero] at hB
  apply squeeze_zero_norm' _ hB
  have hev : ∀ᶠ α in 𝓝[<] (Real.pi/4), 0 < Real.pi/4 - α ∧ Real.pi/4 - α ≤ 1/32 := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ ≤ 1/32 := by
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0:ℝ) < 1/32 by norm_num)] with δ h0 h1
      exact ⟨h0, h1.2.le⟩
    exact hδ.eventually h1
  filter_upwards [hev] with α ⟨h0, h1⟩
  have e : (I * (α:ℂ)) = I * ((Real.pi/4 - (Real.pi/4 - α) : ℝ) : ℂ) := by
    congr 2; push_cast; ring
  rw [e]
  exact hyT_cauchy m _ h0 h1



/-! ## H: Hardy's boundary limit, and Hardy's theorem -/

theorem hy_limit (n : ℕ) :
    Tendsto (fun α => ∫ t in Ioi 0, t^(2*n) * (Real.cosh (α * t) * Xi t))
      (𝓝[<] (Real.pi/4)) (𝓝 ((-1)^(n+1) * (2 * Real.pi * Real.cos (Real.pi/8) / 4^n))) := by
  set F : ℝ → ℂ := fun α => (-1:ℂ)^n / 2 * ((2 * Real.pi : ℂ) * iteratedDeriv (2*n) hyT (I * α)
      - (2 * Real.pi : ℂ) * ((1/2:ℂ)^(2*n) * Complex.exp ((1/2:ℂ) * (I * α)))
      - (2 * Real.pi : ℂ) * ((-1/2:ℂ)^(2*n) * Complex.exp ((-1/2:ℂ) * (I * α)))) with hF
  have hev : ∀ᶠ α in 𝓝[<] (Real.pi/4),
      ((∫ t in Ioi 0, t^(2*n) * (Real.cosh (α * t) * Xi t) : ℝ) : ℂ) = F α := by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < Real.pi/4 by positivity)] with α hα
    have hz : I * (α:ℂ) ∈ hyS := by
      simp [hyS, abs_of_pos hα.1]; exact hα.2
    rw [hy_moment_eq n α hα.1.le hα.2, hyK_iter (2*n) _ hz]
  have hc1 : Continuous (fun α : ℝ => Complex.exp ((1/2:ℂ) * (I * α))) := by fun_prop
  have hc2 : Continuous (fun α : ℝ => Complex.exp ((-1/2:ℂ) * (I * α))) := by fun_prop
  have hT := hyT_lim (2*n)
  have hFlim : Tendsto F (𝓝[<] (Real.pi/4)) (𝓝 ((-1:ℂ)^n / 2 * ((2 * Real.pi : ℂ) * 0
      - (2 * Real.pi : ℂ) * ((1/2:ℂ)^(2*n) * Complex.exp ((1/2:ℂ) * (I * ((Real.pi/4 : ℝ) : ℂ))))
      - (2 * Real.pi : ℂ) * ((-1/2:ℂ)^(2*n) * Complex.exp ((-1/2:ℂ) * (I * ((Real.pi/4 : ℝ) : ℂ))))))) := by
    have t1 := (hc1.tendsto (Real.pi/4)).mono_left (nhdsWithin_le_nhds (s := Iio (Real.pi/4)))
    have t2 := (hc2.tendsto (Real.pi/4)).mono_left (nhdsWithin_le_nhds (s := Iio (Real.pi/4)))
    exact (((hT.const_mul _).sub ((t1.const_mul _).const_mul _)).sub
      ((t2.const_mul _).const_mul _)).const_mul _
  have hL : (-1:ℂ)^n / 2 * ((2 * Real.pi : ℂ) * 0
      - (2 * Real.pi : ℂ) * ((1/2:ℂ)^(2*n) * Complex.exp ((1/2:ℂ) * (I * ((Real.pi/4 : ℝ) : ℂ))))
      - (2 * Real.pi : ℂ) * ((-1/2:ℂ)^(2*n) * Complex.exp ((-1/2:ℂ) * (I * ((Real.pi/4 : ℝ) : ℂ)))))
      = (((-1)^(n+1) * (2 * Real.pi * Real.cos (Real.pi/8) / 4^n) : ℝ) : ℂ) := by
    have hcos : 2 * Complex.cos ((Real.pi/8 : ℝ) : ℂ)
        = Complex.exp ((1/2:ℂ) * (I * ((Real.pi/4 : ℝ) : ℂ)))
          + Complex.exp ((-1/2:ℂ) * (I * ((Real.pi/4 : ℝ) : ℂ))) := by
      rw [Complex.two_cos]
      congr 2 <;> push_cast <;> ring
    have hp1 : (1/2:ℂ)^(2*n) = (1/4:ℂ)^n := by rw [pow_mul]; norm_num
    have hp2 : (-1/2:ℂ)^(2*n) = (1/4:ℂ)^n := by rw [pow_mul]; norm_num
    have h4 : ((4:ℝ)^n : ℂ) * (1/4:ℂ)^n = 1 := by
      push_cast; rw [← mul_pow]; norm_num
    rw [hp1, hp2]
    rw [← Complex.ofReal_cos] at hcos
    generalize Complex.exp ((1/2:ℂ) * (I * ((Real.pi/4 : ℝ) : ℂ))) = E1 at hcos ⊢
    generalize Complex.exp ((-1/2:ℂ) * (I * ((Real.pi/4 : ℝ) : ℂ))) = E2 at hcos ⊢
    generalize hCdef : Real.cos (Real.pi/8) = C at hcos ⊢
    push_cast
    rw [div_eq_mul_one_div (2 * (Real.pi:ℂ) * (C:ℂ)) ((4:ℂ)^n), ← one_div_pow]
    linear_combination ((-1:ℂ)^n * (Real.pi:ℂ) * (1/4:ℂ)^n) * hcos
  rw [hL] at hFlim
  have hC : Tendsto (fun α => ((∫ t in Ioi 0, t^(2*n) * (Real.cosh (α * t) * Xi t) : ℝ) : ℂ))
      (𝓝[<] (Real.pi/4)) (𝓝 (((-1)^(n+1) * (2 * Real.pi * Real.cos (Real.pi/8) / 4^n) : ℝ) : ℂ)) :=
    hFlim.congr' (EventuallyEq.symm hev)
  have hre := (Complex.continuous_re.tendsto _).comp hC
  rw [Complex.ofReal_re] at hre
  exact hre.congr (fun α => Complex.ofReal_re _)

theorem hy_hardy_limit_input : HardyLimitInputC := by
  intro n
  refine ⟨2 * Real.pi * Real.cos (Real.pi/8) / 4^n, ?_, hy_limit n⟩
  have : 0 < Real.cos (Real.pi/8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  positivity

/-- HARDY'S THEOREM (1914), unconditional: infinitely many zeros of ζ on the critical line. -/
theorem hy_full_shot_5 : Set.Infinite {t : ℝ | riemannZeta (1/2 + t * Complex.I) = 0} :=
  hardy_of_limitC hy_hardy_limit_input




namespace EM
open Complex

noncomputable def emD (a : ℝ) (s : ℂ) : ℂ :=
  (((a:ℝ):ℂ) ^ (1 - s) - (((a + 1 : ℝ)) : ℂ) ^ (1 - s)) / (s - 1) - (((a + 1 : ℝ)) : ℂ) ^ (-s)

theorem emD_integral (a : ℝ) (ha : 0 < a) (s : ℂ) (hs : s ≠ 1) :
    emD a s = s * ∫ u in a..(a+1), (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1) := by
  have h1s : (1 - s) ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  set F : ℝ → ℂ := fun u => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s) - (u : ℂ) ^ (1 - s) / (1 - s)
  have hF : ∀ x ∈ Set.uIcc a (a+1), HasDerivAt F (-s * ((((x - a : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1))) x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    have hsl := Complex.ofReal_mem_slitPlane.2 hxp
    have d1 := (Complex.hasStrictDerivAt_cpow_const (c := -s) hsl).hasDerivAt.comp_ofReal
    have d2 := (Complex.hasStrictDerivAt_cpow_const (c := 1 - s) hsl).hasDerivAt.comp_ofReal
    have d0 : HasDerivAt (fun u : ℝ => (((u - a : ℝ)) : ℂ)) 1 x := by
      have := ((hasDerivAt_id x).sub_const a).ofReal_comp
      simpa using this
    have := (d0.mul d1).sub (d2.div_const (1 - s))
    convert this using 1
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hxp.ne'
    have e1 : (1 - s - 1) = -s := by ring
    have e2 : (x : ℂ) ^ (-s) = (x : ℂ) ^ (-s - 1) * x := by
      rw [show -s = (-s - 1) + 1 by ring, Complex.cpow_add _ _ hx0, Complex.cpow_one]; ring_nf
    rw [e1, e2]
    field_simp
    push_cast
    ring
  have hcont : ContinuousOn (fun x : ℝ => -s * ((((x - a : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1))) (Set.uIcc a (a+1)) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.mul (by fun_prop)
    exact (Complex.hasStrictDerivAt_cpow_const (c := -s - 1) (Complex.ofReal_mem_slitPlane.2 hxp)).hasDerivAt.continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable)
  rw [intervalIntegral.integral_const_mul] at hI
  have key : s * ∫ u in a..(a+1), (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1) = F a - F (a+1) := by
    linear_combination (-1 : ℂ) * hI
  rw [key]
  simp only [F, emD]
  have : (s - 1) = -(1 - s) := by ring
  rw [this]
  field_simp
  push_cast
  ring_nf

theorem emI_pt (a : ℝ) (ha : 0 < a) (s : ℂ) (u : ℝ) (hu : u ∈ Set.Icc a (a+1)) :
    ‖(((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤ u ^ (-(s.re + 1)) := by
  have hup : 0 < u := lt_of_lt_of_le ha hu.1
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [hu.1])]
  have : (-s - 1).re = -(s.re + 1) := by simp; ring
  rw [this]
  have hp : 0 ≤ u ^ (-(s.re + 1)) := by positivity
  nlinarith [hu.2]

theorem emD_bound_tele (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ ≤ ‖s‖ * ((a ^ (-s.re) - (a + 1) ^ (-s.re)) / s.re) := by
  rw [emD_integral a ha s hs, norm_mul]
  gcongr
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1))
    (g := fun u : ℝ => u ^ (-(s.re + 1))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => emI_pt a ha s u ⟨hu.1.le, hu.2⟩)) ?_
  · refine hle.trans (le_of_eq ?_)
    rw [integral_rpow (Or.inr ⟨by linarith, by
      rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)]
    have : -(s.re + 1) + 1 = -s.re := by ring
    rw [this]
    field_simp
    ring
  · apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne')).continuousWithinAt

theorem emD_bound_pt (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ ≤ ‖s‖ * a ^ (-(s.re + 1)) := by
  rw [emD_integral a ha s hs, norm_mul]
  gcongr
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + 1)
    (C := a ^ (-(s.re + 1)))
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1)) (by
      intro u hu
      rw [Set.uIoc_of_le (by linarith)] at hu
      refine (emI_pt a ha s u ⟨hu.1.le, hu.2⟩).trans ?_
      exact Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith))
  refine this.trans (le_of_eq ?_)
  rw [show a + 1 - a = 1 by ring]; simp

open Filter Topology

theorem tele_tsum {E : Type*} [NormedAddCommGroup E] (f : ℕ → E) (l : E)
    (hs : Summable (fun n => f n - f (n+1))) (h : Tendsto f atTop (𝓝 l)) :
    ∑' n, (f n - f (n+1)) = f 0 - l := by
  have h1 := hs.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n => ∑ i ∈ Finset.range n, (f i - f (i+1))) atTop (𝓝 (f 0 - l)) := by
    simp_rw [Finset.sum_range_sub']; exact tendsto_const_nhds.sub h
  exact tendsto_nhds_unique h1 h2

theorem rpow_tend_zero (N : ℕ) (hN : 1 ≤ N) (σ : ℝ) (hσ : 0 < σ) :
    Tendsto (fun k : ℕ => ((N:ℝ) + k) ^ (-σ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => ((N:ℝ) + k)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_neg_atTop hσ).comp h1

theorem tele_real (N : ℕ) (hN : 1 ≤ N) (σ : ℝ) (hσ : 0 < σ) :
    Summable (fun k : ℕ => ((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ)) ∧
    ∑' k : ℕ, (((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ)) = (N:ℝ) ^ (-σ) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hnn : ∀ k : ℕ, 0 ≤ ((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ) := by
    intro k
    have : ((N:ℝ) + (k+1:ℕ)) ^ (-σ) ≤ ((N:ℝ) + k) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
    linarith
  have hsum : Summable (fun k : ℕ => ((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ)) := by
    apply summable_of_sum_range_le hnn (c := (N:ℝ) ^ (-σ))
    intro n
    have := Finset.sum_range_sub' (fun k : ℕ => ((N:ℝ) + k) ^ (-σ)) n
    rw [this]
    simp only [Nat.cast_zero, add_zero, sub_le_self_iff]
    positivity
  refine ⟨hsum, ?_⟩
  have := tele_tsum (fun k : ℕ => ((N:ℝ) + k) ^ (-σ)) 0 hsum (rpow_tend_zero N hN σ hσ)
  simpa using this

noncomputable def emTail (N : ℕ) (s : ℂ) : ℂ := ∑' k : ℕ, emD ((N:ℝ) + k) s

theorem emD_shift_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) (k : ℕ) :
    ‖emD ((N:ℝ) + k) s‖ ≤ ‖s‖ / s.re * (((N:ℝ) + k) ^ (-s.re) - ((N:ℝ) + (k+1:ℕ)) ^ (-s.re)) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h := emD_bound_tele ((N:ℝ) + k) (by positivity) s hs0 hs
  refine h.trans (le_of_eq ?_)
  push_cast
  rw [show (N:ℝ) + (k + 1) = (N:ℝ) + k + 1 by ring]
  field_simp

theorem emTail_summable (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    Summable (fun k : ℕ => emD ((N:ℝ) + k) s) :=
  Summable.of_norm_bounded ((tele_real N hN s.re hs0).1.mul_left (‖s‖ / s.re))
    (emD_shift_bound N hN s hs0 hs)

/-- R2: the tail bound. -/
theorem emTail_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail N s‖ ≤ ‖s‖ * (N:ℝ) ^ (-s.re) / s.re := by
  have ht := tele_real N hN s.re hs0
  unfold emTail
  refine (norm_tsum_le_tsum_norm (emTail_summable N hN s hs0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum (emD_shift_bound N hN s hs0 hs) (emTail_summable N hN s hs0 hs).norm
    (ht.1.mul_left _)).trans (le_of_eq ?_)
  rw [tsum_mul_left, ht.2]; ring

noncomputable def emMain (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1) - emTail N s

theorem em_of_one_lt (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs : 1 < s.re) :
    riemannZeta s = emMain N s := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  set f : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) ^ s with hf
  have hfs : Summable f := by
    have := (Complex.summable_one_div_nat_cpow.2 hs)
    exact (summable_nat_add_iff 1).2 this |>.congr (fun n => by simp [hf])
  have hz : riemannZeta s = ∑' n, f n := zeta_eq_tsum_one_div_nat_add_one_cpow hs
  have hsplit := hfs.sum_add_tsum_nat_add N
  set B : ℕ → ℂ := fun k => ((((N:ℝ) + k + 1 : ℝ)) : ℂ) ^ (-s) with hB
  have hBf : ∀ k : ℕ, B k = f (k + N) := by
    intro k
    simp only [hB, hf]
    rw [Complex.cpow_neg]; push_cast; rw [one_div]; ring_nf
  have hBs : Summable B := ((summable_nat_add_iff N).2 hfs).congr (fun k => (hBf k).symm)
  set g : ℕ → ℂ := fun k => ((((N:ℝ) + k : ℝ)) : ℂ) ^ (1 - s) / (s - 1) with hg
  have hD : ∀ k : ℕ, emD ((N:ℝ) + k) s = (g k - g (k+1)) - B k := by
    intro k
    simp only [emD, hg, hB]
    push_cast
    rw [sub_div]; ring_nf
  have hDs := emTail_summable N hN s hs0 hs1
  have hAs : Summable (fun k => g k - g (k+1)) :=
    (hDs.add hBs).congr (fun k => by rw [hD k]; ring)
  have hgt : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have e : ∀ k : ℕ, ‖g k‖ = ((N:ℝ) + k) ^ (-(s.re - 1)) / ‖s - 1‖ := by
      intro k
      simp only [hg]
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      congr 2; simp
    simp_rw [e]
    have := (rpow_tend_zero N hN (s.re - 1) (by linarith)).div_const ‖s - 1‖
    simpa using this
  have hA := tele_tsum g 0 hAs hgt
  have hT : emTail N s = (∑' k, (g k - g (k+1))) - ∑' k, B k := by
    unfold emTail
    rw [← hAs.tsum_sub hBs]
    exact tsum_congr hD
  have hBsum : ∑' k, B k = ∑' k, f (k + N) := tsum_congr hBf
  unfold emMain
  rw [hT, hA, hBsum, hz]
  simp only [hg, sub_zero]
  push_cast
  simp only [add_zero]
  linear_combination (-1 : ℂ) * hsplit
theorem halfplane_ne_one_preconnected : IsPreconnected ({s : ℂ | 0 < s.re} \ {1}) := by
  have hA : IsPreconnected {z : ℂ | 0 < z.re ∧ 0 < z.im} :=
    (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected)
  have hB : IsPreconnected {z : ℂ | 0 < z.re ∧ z.im < 0} :=
    (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected)
  have hC : IsPreconnected {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected)
  have hD : IsPreconnected {z : ℂ | 1 < z.re} := (convex_halfSpace_re_gt 1).isPreconnected
  have hCA := hC.union (1/2 + Complex.I) (by norm_num) (by norm_num) hA
  have hCAB := hCA.union (1/2 - Complex.I) (Or.inl (by norm_num)) (by norm_num) hB
  have hall := hCAB.union (2 + Complex.I) (by simp only [Set.mem_union, Set.mem_setOf_eq]; norm_num) (by norm_num) hD
  convert hall using 1
  ext z
  simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff, Set.mem_union]
  constructor
  · rintro ⟨h0, h1⟩
    rcases lt_trichotomy z.re 1 with h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨h0, h⟩))
    · rcases lt_trichotomy z.im 0 with i | i | i
      · exact Or.inl (Or.inr ⟨h0, i⟩)
      · exact absurd (Complex.ext (by simpa using h) (by simpa using i)) h1
      · exact Or.inl (Or.inl (Or.inr ⟨h0, i⟩))
    · exact Or.inr h
  · rintro (((⟨h0, h⟩ | ⟨h0, h⟩) | ⟨h0, h⟩) | h)
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨by linarith, fun e => by rw [e] at h; simp at h⟩

theorem emTail_diff (N : ℕ) (hN : 1 ≤ N) : DifferentiableOn ℂ (emTail N) ({s : ℂ | 0 < s.re} \ {1}) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  intro z hz
  have hz0 : 0 < z.re := hz.1
  have hz1 : z ≠ 1 := hz.2
  set δ := z.re / 2
  set R := ‖z‖ + 1
  set U : Set ℂ := {s | δ < s.re ∧ ‖s‖ < R} \ {1}
  have hU : IsOpen U := ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)).sdiff isClosed_singleton
  have hzU : z ∈ U := ⟨⟨by simp only [δ]; linarith, by simp only [R]; linarith⟩, hz1⟩
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hsum : Summable (fun k : ℕ => R * ((k : ℝ) + 1) ^ (-(δ + 1))) := by
    apply Summable.mul_left
    have h := (Real.summable_nat_rpow (p := -(δ + 1))).2 (by linarith)
    have := (summable_nat_add_iff 1).2 h
    simpa using this
  have hd : DifferentiableOn ℂ (emTail N) U := by
    apply differentiableOn_tsum_of_summable_norm hsum
    · intro k s hs
      have hs1 : s ≠ 1 := hs.2
      have hpos : (0:ℝ) < (N:ℝ) + k := by positivity
      have hpos1 : (0:ℝ) < (N:ℝ) + k + 1 := by positivity
      unfold emD
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.sub
      · refine DifferentiableAt.div ?_ (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.2 hs1)
        · apply DifferentiableAt.sub
          · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow
              (Or.inl (by exact_mod_cast hpos.ne'))
          · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow
              (Or.inl (by exact_mod_cast hpos1.ne'))
      · exact (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast hpos1.ne'))
    · exact hU
    · intro k s hs
      have hsre : δ < s.re := hs.1.1
      have hR : ‖s‖ < R := hs.1.2
      have hpos : (0:ℝ) < (N:ℝ) + k := by positivity
      refine (emD_bound_pt ((N:ℝ) + k) hpos s (by linarith) hs.2).trans ?_
      have e1 : ((N:ℝ) + k) ^ (-(s.re + 1)) ≤ ((N:ℝ) + k) ^ (-(δ + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) (by linarith)
      have e2 : ((N:ℝ) + k) ^ (-(δ + 1)) ≤ ((k:ℝ) + 1) ^ (-(δ + 1)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have hp : 0 ≤ ((N:ℝ) + k) ^ (-(s.re + 1)) := by positivity
      calc ‖s‖ * ((N:ℝ) + k) ^ (-(s.re + 1)) ≤ R * ((N:ℝ) + k) ^ (-(s.re + 1)) := by gcongr
        _ ≤ R * ((k:ℝ) + 1) ^ (-(δ + 1)) := by
          have : 0 ≤ R := le_trans (norm_nonneg _) hR.le
          gcongr; exact e1.trans e2
  exact ((hd z hzU).differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

/-- R1: first-order Euler–Maclaurin on Re s > 0, s ≠ 1. -/
theorem zeta_euler_maclaurin (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)
      - ∑' k : ℕ, emD ((N:ℝ) + k) s := by
  have hU : IsOpen ({s : ℂ | 0 < s.re} \ {1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hg : AnalyticOnNhd ℂ (emMain N) ({s : ℂ | 0 < s.re} \ {1}) := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    have hz1 : z ≠ 1 := hz.2
    have hN0 : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have dS : DifferentiableAt ℂ (fun s : ℂ => ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s) z := by
      apply DifferentiableAt.fun_sum
      intro n _
      apply DifferentiableAt.div (differentiableAt_const _)
      · exact differentiableAt_id.const_cpow (Or.inl (by
          have : (0:ℝ) < (n:ℝ) + 1 := by positivity
          exact_mod_cast this.ne'))
      · intro h
        rw [Complex.cpow_eq_zero_iff] at h
        have hn : ((n:ℂ) + 1) ≠ 0 := by
          have : (0:ℝ) < (n:ℝ) + 1 := by positivity
          exact_mod_cast this.ne'
        exact hn h.1
    have dP : DifferentiableAt ℂ (fun s : ℂ => (N : ℂ) ^ (1 - s) / (s - 1)) z :=
      (((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl hN0)).div
        (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.2 hz1)
    have dT : DifferentiableAt ℂ (emTail N) z :=
      (emTail_diff N hN z hz).differentiableAt (hU.mem_nhds hz)
    exact ((dS.add dP).sub dT).differentiableWithinAt
  have hf : AnalyticOnNhd ℂ riemannZeta ({s : ℂ | 0 < s.re} \ {1}) := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    exact (differentiableAt_riemannZeta hz.2).differentiableWithinAt
  have hev : Filter.EventuallyEq (nhds (2:ℂ)) riemannZeta (emMain N) := by
    have : ∀ᶠ z in nhds (2 : ℂ), 1 < z.re :=
      (Complex.continuous_re.tendsto (2 : ℂ)).eventually
        (lt_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))
    filter_upwards [this] with z hz
    exact em_of_one_lt N hN z hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg halfplane_ne_one_preconnected
    (show (2:ℂ) ∈ ({s : ℂ | 0 < s.re} \ {1}) from ⟨by simp, by norm_num⟩) hev ⟨h0, h1⟩

/-- R4: the certified-check criterion. -/
theorem zeta_ne_zero_of_main_gt (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s‖ * (N:ℝ) ^ (-s.re) / s.re <
      ‖∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)‖) :
    riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin N hN s h0 h1
  rw [hz] at e
  have hb := emTail_bound N hN s h0 h1
  have : ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1) = emTail N s := by
    unfold emTail; linear_combination -e
  rw [this] at h
  linarith

theorem emD_bound_strict (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ < ‖s‖ * ((a ^ (-s.re) - (a + 1) ^ (-s.re)) / s.re) := by
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at hs0)
  rw [emD_integral a ha s hs, norm_mul]
  apply mul_lt_mul_of_pos_left _ hsn
  have hc1 : ContinuousOn (fun u : ℝ => (u - a) * u ^ (-(s.re + 1))) (Set.Icc a (a+1)) := by
    intro u hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact ((continuousAt_id.sub continuousAt_const).mul
      (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne'))).continuousWithinAt
  have hc2 : ContinuousOn (fun u : ℝ => u ^ (-(s.re + 1))) (Set.Icc a (a+1)) := by
    intro u hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne')).continuousWithinAt
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1))
    (g := fun u : ℝ => (u - a) * u ^ (-(s.re + 1))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hu.1])]
      have : (-s - 1).re = -(s.re + 1) := by simp; ring
      rw [this]))
    (hc1.intervalIntegrable_of_Icc (by linarith))
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (show a < a + 1 by linarith) hc1 hc2
    (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      have hp : 0 ≤ u ^ (-(s.re + 1)) := by positivity
      nlinarith [hu.2])
    ⟨a, ⟨le_rfl, by linarith⟩, by simp; positivity⟩
  refine lt_of_le_of_lt hle (lt_of_lt_of_le hlt (le_of_eq ?_))
  rw [integral_rpow (Or.inr ⟨by linarith, by
    rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)]
  have : -(s.re + 1) + 1 = -s.re := by ring
  rw [this]
  field_simp
  ring

theorem emTail_bound_strict (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail N s‖ < ‖s‖ * (N:ℝ) ^ (-s.re) / s.re := by
  have ht := tele_real N hN s.re hs0
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  unfold emTail
  refine lt_of_le_of_lt (norm_tsum_le_tsum_norm (emTail_summable N hN s hs0 hs).norm) ?_
  have h0 : ‖emD ((N:ℝ) + (0:ℕ)) s‖ <
      ‖s‖ / s.re * (((N:ℝ) + (0:ℕ)) ^ (-s.re) - ((N:ℝ) + (0+1:ℕ)) ^ (-s.re)) := by
    have := emD_bound_strict ((N:ℝ) + (0:ℕ)) (by simp; linarith) s hs0 hs
    refine this.trans_le (le_of_eq ?_)
    push_cast; ring_nf
  refine lt_of_lt_of_le (Summable.tsum_lt_tsum (i := 0) (emD_shift_bound N hN s hs0 hs) h0
    (emTail_summable N hN s hs0 hs).norm (ht.1.mul_left _)) (le_of_eq ?_)
  rw [tsum_mul_left, ht.2]; ring

/-- R3 (general form): ζ(s) ≠ 0 when 0 < Re s, s ≠ 1 and ‖s - 1‖ ≤ Re s. -/
theorem zeta_ne_zero_of_norm_sub_one_le (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s - 1‖ ≤ s.re) : riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin 1 le_rfl s h0 h1
  rw [hz] at e
  have hb := emTail_bound_strict 1 le_rfl s h0 h1
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hT : emTail 1 s = s / (s - 1) := by
    unfold emTail
    simp only [Nat.cast_one] at e ⊢
    simp at e
    have eT : ∑' (k : ℕ), emD (1 + (k:ℝ)) s = 1 + (s - 1)⁻¹ := by linear_combination e
    rw [eT, eq_div_iff hs1]
    field_simp
    ring
  rw [hT, norm_div] at hb
  simp at hb
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.2 hs1
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at h0)
  rw [div_lt_div_iff₀ hn1 h0] at hb
  nlinarith

/-- R3 (THE CARVE): a parabola-shaped zero-free region inside Q. -/
theorem zeta_ne_zero_parabola (s : ℂ) (h1 : 1 / 2 < s.re) (h2 : s.re < 1)
    (h3 : s.im ^ 2 ≤ 2 * s.re - 1) : riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_norm_sub_one_le s (by linarith) hs1
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hn := norm_nonneg (s - 1)
  nlinarith

end EM

open Complex

theorem zeta_growth_raw (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 1 + 1 / ‖s - 1‖ + ‖s‖ / s.re := by
  have h := EM.zeta_euler_maclaurin 1 le_rfl s h0 h1
  have ht := EM.emTail_bound 1 le_rfl s h0 h1
  have he : EM.emTail 1 s = ∑' k : ℕ, EM.emD (((1:ℕ):ℝ) + k) s := rfl
  rw [h, ← he]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_one, Nat.cast_zero, zero_add,
    one_cpow, div_one] at ht ⊢
  simp only [Real.one_rpow, mul_one] at ht
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  calc ‖1 + 1 / (s - 1) - EM.emTail 1 s‖ ≤ ‖(1:ℂ)‖ + ‖1 / (s - 1)‖ + ‖EM.emTail 1 s‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ 1 + 1 / ‖s - 1‖ + ‖s‖ / s.re := by
        rw [norm_one, norm_div, norm_one]; linarith

theorem zeta_two_line_lower (γ : ℝ) :
    2 - Real.pi ^ 2 / 6 ≤ ‖riemannZeta (2 + (γ:ℂ) * I)‖ := by
  set s : ℂ := 2 + (γ:ℂ) * I with hsdef
  have hre : s.re = 2 := by simp [hsdef]
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow (s := s) (by rw [hre]; norm_num)
  have hnorm : ∀ n : ℕ, ‖1 / ((n:ℂ) + 1 + 1) ^ s‖ = 1 / ((n:ℝ) + 2) ^ (2:ℝ) := by
    intro n
    have : ((n:ℂ) + 1 + 1) = (((n:ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hre]
  have hS : HasSum (fun n : ℕ => 1 / ((n:ℝ) + 2) ^ (2:ℝ)) (Real.pi ^ 2 / 6 - 1) := by
    have h2 := hasSum_zeta_two
    rw [← hasSum_nat_add_iff' 2] at h2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one] at h2
    norm_num at h2
    convert h2 using 1
    funext n; rw [Real.rpow_two, one_div]
  have hsum : Summable (fun n : ℕ => 1 / ((n:ℂ) + 1 + 1) ^ s) := by
    refine Summable.of_norm ?_
    simp_rw [hnorm]; exact hS.summable
  have hsplit := hsum.tsum_eq_zero_add
  have hsum0 : Summable (fun n : ℕ => 1 / ((n:ℂ) + 1) ^ s) := by
    exact (summable_nat_add_iff 1).mp (by simpa using hsum)
  rw [hz, hsum0.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, one_cpow, div_one, Nat.cast_add, Nat.cast_one]
  have hb : ‖∑' n : ℕ, 1 / ((n:ℂ) + 1 + 1) ^ s‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    refine (norm_tsum_le_tsum_norm (by simp_rw [hnorm]; exact hS.summable)).trans (le_of_eq ?_)
    simp_rw [hnorm]; exact hS.tsum_eq
  have := norm_sub_norm_le (1:ℂ) (-(∑' n : ℕ, 1 / ((n:ℂ) + 1 + 1) ^ s))
  rw [norm_one, norm_neg, sub_neg_eq_add] at this
  linarith

noncomputable def gz : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1

lemma gz_of_ne {z : ℂ} (h : z ≠ 1) : gz z = (z - 1) * riemannZeta z := by
  simp [gz, Function.update_of_ne h]

lemma gz_one : gz 1 = 1 := by simp [gz]

lemma gz_eventually {z : ℂ} (h : z ≠ 1) :
    gz =ᶠ[nhds z] (fun s => (s - 1) * riemannZeta s) := by
  filter_upwards [isOpen_compl_singleton.mem_nhds h] with w hw
  exact gz_of_ne hw

lemma gz_diffAt_ne {z : ℂ} (h : z ≠ 1) : DifferentiableAt ℂ gz z := by
  refine ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta h)).congr_of_eventuallyEq
    (gz_eventually h)

lemma gz_differentiable : Differentiable ℂ gz := by
  intro z
  by_cases h : z = 1
  · subst h
    have hc : ContinuousAt gz 1 := by
      unfold gz
      rw [continuousAt_update_same]
      exact riemannZeta_residue_one
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hc).differentiableAt
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact gz_diffAt_ne hw
  · exact gz_diffAt_ne h

lemma gz_logderiv {z : ℂ} (h : z ≠ 1) (hz : riemannZeta z ≠ 0) :
    -deriv gz z / gz z = -deriv riemannZeta z / riemannZeta z - 1 / (z - 1) := by
  rw [(gz_eventually h).deriv_eq, gz_of_ne h]
  have hd : deriv (fun s => (s - 1) * riemannZeta s) z = riemannZeta z + (z - 1) * deriv riemannZeta z := by
    have h0 : HasDerivAt (fun s : ℂ => s - 1) 1 z := (hasDerivAt_id z).sub_const 1
    have := h0.mul (differentiableAt_riemannZeta h).hasDerivAt
    have h2 : HasDerivAt (fun s => (s - 1) * riemannZeta s)
        (1 * riemannZeta z + (z - 1) * deriv riemannZeta z) z := this
    rw [h2.deriv]; ring
  rw [hd]
  have h1 : z - 1 ≠ 0 := sub_ne_zero.mpr h
  field_simp
  ring

lemma gz_zero {w : ℂ} (h : gz w = 0) : w ≠ 1 ∧ riemannZeta w = 0 := by
  have hw : w ≠ 1 := by rintro rfl; simp [gz_one] at h
  refine ⟨hw, ?_⟩
  rw [gz_of_ne hw] at h
  rcases mul_eq_zero.mp h with h' | h'
  · exact absurd (sub_eq_zero.mp h') hw
  · exact h'

/-- Landau / Borel–Carathéodory local zero-sum lemma (Titchmarsh §3.9 Lemma α, general radii),
  stated for an arbitrary analytic function on a closed disk; no zeta in it. Keeps the
  (nonnegative) zero terms: either all dropped, or one kept. -/
def LandauLemma : Prop :=
  ∀ r1 r2 R : ℝ, 0 < r1 → r1 < r2 → r2 < R → ∃ K : ℝ, ∀ (f : ℂ → ℂ) (s0 : ℂ) (M : ℝ),
    AnalyticOnNhd ℂ f (Metric.closedBall s0 R) → f s0 ≠ 0 →
    (∀ w ∈ Metric.closedBall s0 R, ‖f w‖ ≤ Real.exp M * ‖f s0‖) →
    ∀ z : ℂ, ‖z - s0‖ ≤ r1 → (∀ w ∈ Metric.closedBall s0 r2, f w = 0 → w.re < z.re) →
      (-deriv f z / f z).re ≤ K * (M + 1) ∧
      ∀ ρ ∈ Metric.closedBall s0 r2, f ρ = 0 →
        (-deriv f z / f z).re ≤ K * (M + 1) - (1 / (z - ρ)).re

lemma gz_disk_bound (γ : ℝ) (hγ : 2 ≤ |γ|) :
    ∀ w ∈ Metric.closedBall ((2:ℂ) + (γ:ℂ) * I) (9/5),
      ‖gz w‖ ≤ Real.exp (Real.log (250 * |γ|)) * ‖gz ((2:ℂ) + (γ:ℂ) * I)‖ := by
  intro w hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  set s0 : ℂ := (2:ℂ) + (γ:ℂ) * I with hs0
  have hγ0 : 0 < |γ| := by linarith
  rw [Real.exp_log (by positivity)]
  have hre := Complex.abs_re_le_norm (w - s0)
  have him := Complex.abs_im_le_norm (w - s0)
  have hre' : (w - s0).re = w.re - 2 := by simp [hs0]
  have him' : (w - s0).im = w.im - γ := by simp [hs0]
  rw [hre'] at hre; rw [him'] at him
  have hwre1 : 1/5 ≤ w.re := by have := (abs_le.mp (hre.trans hw)).1; linarith
  have hwim : 1/5 ≤ |w.im| := by
    have h1 : |γ| ≤ |w.im| + |w.im - γ| := by
      have := abs_sub_abs_le_abs_sub γ w.im
      rw [abs_sub_comm γ w.im] at this; linarith
    linarith
  have hw1 : w ≠ 1 := by
    intro h; rw [h] at hwim; simp at hwim; linarith
  have hnw : ‖w‖ ≤ |γ| + 4 := by
    have h1 : ‖w‖ ≤ ‖s0‖ + ‖w - s0‖ := by
      have := norm_add_le s0 (w - s0); simpa using this
    have h2 : ‖s0‖ ≤ 2 + |γ| := by
      rw [hs0]; refine (norm_add_le _ _).trans ?_
      simp
    linarith
  have hwm1 : 1/5 ≤ ‖w - 1‖ := by
    have := Complex.abs_im_le_norm (w - 1); simp at this; linarith
  have hwm1' : ‖w - 1‖ ≤ |γ| + 5 := by
    have := norm_sub_le w 1; rw [norm_one] at this; linarith
  have hz := zeta_growth_raw w (by linarith) hw1
  have hz2 : ‖riemannZeta w‖ ≤ 5 * |γ| + 26 := by
    have a : 1 / ‖w - 1‖ ≤ 5 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have b : ‖w‖ / w.re ≤ 5 * (|γ| + 4) := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ ‖w‖ := norm_nonneg _
      nlinarith
    linarith
  have hg : ‖gz w‖ ≤ (|γ| + 5) * (5 * |γ| + 26) := by
    rw [gz_of_ne hw1, norm_mul]
    exact mul_le_mul hwm1' hz2 (norm_nonneg _) (by linarith)
  have hs01 : s0 ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp [hs0] at this; rw [this] at hγ; simp at hγ; linarith
  have hlow := zeta_two_line_lower γ
  have hpi := Real.pi_lt_d2
  have hc : (0.346:ℝ) ≤ 2 - Real.pi ^ 2 / 6 := by nlinarith [Real.pi_pos]
  have hn1 : |γ| ≤ ‖s0 - 1‖ := by
    have := Complex.abs_im_le_norm (s0 - 1); simpa [hs0] using this
  have hgs0 : |γ| * 0.346 ≤ ‖gz s0‖ := by
    rw [gz_of_ne hs01, norm_mul]
    exact mul_le_mul hn1 (hc.trans hlow) (by norm_num) (norm_nonneg _)
  calc ‖gz w‖ ≤ (|γ| + 5) * (5 * |γ| + 26) := hg
    _ ≤ 250 * |γ| * (|γ| * 0.346) := by nlinarith
    _ ≤ 250 * |γ| * ‖gz s0‖ := by gcongr

noncomputable def zH (s : ℂ) : ℂ :=
  ((s - 1) * (completedRiemannZeta₀ s - 1 / s) + 1) / Complex.Gammaℝ s

lemma gammaR_diffAt_em {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Complex.Gammaℝ s := by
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

lemma zH_diffOn : DifferentiableOn ℂ zH {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs'
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold zH
  refine DifferentiableAt.div ?_ (gammaR_diffAt_em hs') (Complex.Gammaℝ_ne_zero_of_re_pos hs')
  have := differentiable_completedZeta₀ s
  fun_prop (disch := exact hs0)

lemma zeta_eq_zH {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) : riemannZeta s = zH s / (s - 1) := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hg := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hs1' : 1 - s ≠ 0 := by intro h; apply hs1; linear_combination -h
  rw [riemannZeta_def_of_ne_zero hs0, completedRiemannZeta_eq, zH]
  field_simp
  ring

lemma zH_one : zH 1 = 1 := by simp [zH, Complex.Gammaℝ_one]

lemma zH_ne_zero_real {σ : ℝ} (h1 : 1 ≤ σ) : zH (σ:ℂ) ≠ 0 := by
  rcases h1.eq_or_lt with h | h
  · subst h; simp [zH_one]
  · intro hz
    have hre : 0 < ((σ:ℂ)).re := by simp; linarith
    have hne : (σ:ℂ) ≠ 1 := by
      intro e; have := congrArg Complex.re e; simp at this; linarith
    have := zeta_eq_zH hre hne
    rw [hz, zero_div] at this
    exact riemannZeta_ne_zero_of_one_le_re (s := (σ:ℂ)) (by simp; linarith) this

lemma zH_deriv_cont : ContinuousOn (deriv zH) {s : ℂ | 0 < s.re} := by
  have hop : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  exact ((zH_diffOn.analyticOnNhd hop).deriv).continuousOn

lemma neg_logderiv_eq {σ : ℝ} (h1 : 1 < σ) :
    -deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)
      = 1 / ((σ:ℂ) - 1) - deriv zH (σ:ℂ) / zH (σ:ℂ) := by
  have hre : 0 < ((σ:ℂ)).re := by simp; linarith
  have hne : (σ:ℂ) - 1 ≠ 0 := by
    intro e; have := congrArg Complex.re e; simp at this; linarith
  have hzH : zH (σ:ℂ) ≠ 0 := zH_ne_zero_real h1.le
  have hU : {s : ℂ | 0 < s.re ∧ s ≠ 1} ∈ nhds (σ:ℂ) := by
    have o1 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have o2 : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
    exact (o1.inter o2).mem_nhds ⟨hre, by intro e; have := congrArg Complex.re e; simp at this; linarith⟩
  have hev : riemannZeta =ᶠ[nhds (σ:ℂ)] fun s => zH s / (s - 1) := by
    filter_upwards [hU] with s hs using zeta_eq_zH hs.1 hs.2
  have hd : DifferentiableAt ℂ zH (σ:ℂ) := zH_diffOn.differentiableAt (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds hre)
  have hder : HasDerivAt (fun s => zH s / (s - 1))
      ((deriv zH (σ:ℂ) * ((σ:ℂ) - 1) - zH (σ:ℂ) * 1) / ((σ:ℂ) - 1) ^ 2) (σ:ℂ) :=
    hd.hasDerivAt.div ((hasDerivAt_id _).sub_const 1) hne
  rw [hev.deriv_eq, hder.deriv, hev.eq_of_nhds]
  field_simp
  ring

theorem zetaHyp1_proof : ∃ C1 : ℝ, ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    (-deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)).re ≤ 1 / (σ - 1) + C1 := by
  have hK : IsCompact (Complex.ofReal '' Set.Icc (1:ℝ) 2) := isCompact_Icc.image Complex.continuous_ofReal
  have hsub : Complex.ofReal '' Set.Icc (1:ℝ) 2 ⊆ {s : ℂ | 0 < s.re} := by
    rintro _ ⟨x, hx, rfl⟩; simp; linarith [hx.1]
  have hc : ContinuousOn (fun s => deriv zH s / zH s) (Complex.ofReal '' Set.Icc (1:ℝ) 2) := by
    refine ContinuousOn.div (zH_deriv_cont.mono hsub) ((zH_diffOn.continuousOn).mono hsub) ?_
    rintro _ ⟨x, hx, rfl⟩; exact zH_ne_zero_real hx.1
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨M, fun σ h1 h2 => ?_⟩
  rw [neg_logderiv_eq h1]
  have hb := hM (σ:ℂ) ⟨σ, ⟨h1.le, h2⟩, rfl⟩
  have hre : (deriv zH (σ:ℂ) / zH (σ:ℂ)).re ≥ -M := by
    have := Complex.abs_re_le_norm (deriv zH (σ:ℂ) / zH (σ:ℂ))
    have := neg_abs_le (deriv zH (σ:ℂ) / zH (σ:ℂ)).re
    linarith
  have hr : (1 / ((σ:ℂ) - 1)).re = 1 / (σ - 1) := by
    have : (1 / ((σ:ℂ) - 1)) = ((1 / (σ - 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [Complex.sub_re, hr]; linarith


open Real

theorem L1_trig' (θ : ℝ) : 0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ) := by
  rw [Real.cos_two_mul]
  nlinarith [sq_nonneg (1 + Real.cos θ)]

lemma lam_term_re (σ t : ℝ) (n : ℕ) :
    (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((σ:ℂ) + t * Complex.I) n).re
      = ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (t * Real.log n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n:ℝ) ≠ 0 := by positivity
    have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [LSeries.term_of_ne_zero hn.ne', Complex.cpow_def_of_ne_zero hnc, div_eq_mul_inv,
      ← Complex.exp_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
    rw [Complex.re_ofReal_mul, Complex.exp_re, Real.rpow_def_of_pos (by positivity)]
    simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [Real.cos_neg]
    ring_nf


lemma neg_logderiv_re (σ t : ℝ) (hσ : 1 < σ) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (t * Real.log n)) ∧
    (-deriv riemannZeta ((σ:ℂ) + t * Complex.I) / riemannZeta ((σ:ℂ) + t * Complex.I)).re
      = ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (t * Real.log n) := by
  have hre : 1 < ((σ:ℂ) + t * Complex.I).re := by simpa using hσ
  have hs := ArithmeticFunction.LSeriesSummable_vonMangoldt hre
  have hsum : Summable (fun n : ℕ => (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((σ:ℂ) + t * Complex.I) n).re) :=
    hs.mapL Complex.reCLM
  simp_rw [lam_term_re] at hsum
  refine ⟨hsum, ?_⟩
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre, LSeries,
    Complex.re_tsum hs]
  exact tsum_congr (fun n => lam_term_re σ t n)

theorem logderiv_341 {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)).re
      + 4 * (-deriv riemannZeta ((σ:ℂ) + t * Complex.I) / riemannZeta ((σ:ℂ) + t * Complex.I)).re
      + (-deriv riemannZeta ((σ:ℂ) + (2*t:ℝ) * Complex.I) / riemannZeta ((σ:ℂ) + (2*t:ℝ) * Complex.I)).re := by
  have h0 := neg_logderiv_re σ 0 hσ
  have h1 := neg_logderiv_re σ t hσ
  have h2 := neg_logderiv_re σ (2*t) hσ
  simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_mul, Real.cos_zero, mul_one] at h0
  rw [h0.2, h1.2, h2.2, ← tsum_mul_left, ← tsum_mul_left,
    ← (h0.1.mul_left 3).tsum_add (h1.1.mul_left 4),
    ← ((h0.1.mul_left 3).add (h1.1.mul_left 4)).tsum_add h2.1]
  refine tsum_nonneg (fun n => ?_)
  have hc := L1_trig' (t * Real.log n)
  have hp : 0 ≤ ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have : 3 * (ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ))
      + 4 * (ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (t * Real.log n))
      + ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (2 * t * Real.log n)
      = (ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ)) * (3 + 4 * Real.cos (t * Real.log n) + Real.cos (2 * (t * Real.log n))) := by
    rw [show 2 * t * Real.log n = 2 * (t * Real.log n) by ring]; ring
  show 0 ≤ 3 * (ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ))
      + 4 * (ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (t * Real.log n))
      + ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (2 * t * Real.log n)
  rw [this]; exact mul_nonneg hp hc


def ZetaHyp1 : Prop := ∃ C1 : ℝ, ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
  (-deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)).re ≤ 1 / (σ - 1) + C1

def ZetaHyp3 : Prop := ∃ C : ℝ, ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ β : ℝ, 1 < σ → σ ≤ 2 → β < σ →
  riemannZeta ((β:ℂ) + (γ:ℂ) * Complex.I) = 0 →
  (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
    ≤ C * Real.log |γ| - 1 / (σ - β)

def ZetaHyp3b : Prop := ∃ C : ℝ, ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
  (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
    ≤ C * Real.log |γ|

theorem zeta_zero_free_of_hyp (H1 : ZetaHyp1) (H3 : ZetaHyp3) (H3b : ZetaHyp3b) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 2 ≤ |t| → 1 - c / Real.log |t| < σ →
      riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  obtain ⟨C1, h1⟩ := H1
  obtain ⟨C3, h3⟩ := H3
  obtain ⟨C4, h4⟩ := H3b
  set K : ℝ := 6 * |C1| + 4 * |C3| + 2 * |C4| + 1 with hK
  have hK1 : 1 ≤ K := by
    have := abs_nonneg C1; have := abs_nonneg C3; have := abs_nonneg C4; linarith
  have hKpos : 0 < K := by linarith
  refine ⟨1 / (14 * K), by positivity, ?_⟩
  intro β t ht hβ hz
  have hlog2 : (1:ℝ)/2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hL2 : Real.log 2 ≤ Real.log |t| := Real.log_le_log (by norm_num) ht
  set L := Real.log |t| with hL
  have hLpos : 0 < L := by linarith
  by_cases hb1 : 1 ≤ β
  · exact riemannZeta_ne_zero_of_one_le_re (s := (β:ℂ) + (t:ℂ) * Complex.I) (by simpa using hb1) hz
  push Not at hb1
  set a : ℝ := 1 / (2 * K * L) with ha
  have hapos : 0 < a := by positivity
  have hKL : 0 < K * L := by positivity
  have hσ1 : 1 < 1 + a := by linarith
  have hale : a ≤ 1 := by
    rw [ha, div_le_one (by positivity)]; nlinarith
  set σ : ℝ := 1 + a with hσ
  have hσ2 : σ ≤ 2 := by linarith
  have hβσ : β < σ := by linarith
  have e3 := logderiv_341 (σ := σ) (by linarith) t
  have hA := h1 σ (by linarith) hσ2
  have hB := h3 t ht σ β (by linarith) hσ2 hβσ hz
  have ht2 : 2 ≤ |2 * t| := by rw [abs_mul]; norm_num; linarith
  have hD := h4 (2*t) ht2 σ (by linarith) hσ2
  have hlog2t : Real.log |2 * t| ≤ 2 * L := by
    rw [abs_mul, Real.log_mul (by norm_num) (by positivity)]
    have : |(2:ℝ)| = 2 := by norm_num
    rw [this]; linarith
  have hsub : σ - 1 = a := by rw [hσ]; ring
  have hinv : 1 / (σ - 1) = 2 * K * L := by rw [hsub, ha]; field_simp
  rw [hinv] at hA
  have hd : 0 < σ - β := by linarith
  have hC1 : C1 ≤ 2 * |C1| * L := by
    have := le_abs_self C1; have := abs_nonneg C1; nlinarith
  have hC3 : C3 * L ≤ |C3| * L := mul_le_mul_of_nonneg_right (le_abs_self C3) hLpos.le
  have hC4 : C4 * Real.log |2 * t| ≤ |C4| * (2 * L) := by
    calc C4 * Real.log |2 * t| ≤ |C4| * Real.log |2 * t| :=
          mul_le_mul_of_nonneg_right (le_abs_self C4) (by linarith [Real.log_nonneg (show (1:ℝ) ≤ |2*t| by linarith)])
      _ ≤ |C4| * (2 * L) := mul_le_mul_of_nonneg_left hlog2t (abs_nonneg _)
  have hKe : K * L = 6 * |C1| * L + 4 * |C3| * L + 2 * |C4| * L + L := by rw [hK]; ring
  have hq : 4 * (1 / (σ - β)) ≤ 7 * K * L := by nlinarith
  have hqd : 4 ≤ 7 * K * L * (σ - β) := by
    have h1' : (1 / (σ - β)) * (σ - β) = 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right hq hd.le]
  have hx : 1 / (14 * K) / L = 1 / (14 * K * L) := by field_simp
  rw [hx] at hβ
  have hlt : σ - β < 4 / (7 * K * L) := by
    have : 4 / (7 * K * L) = 1 / (2 * K * L) + 1 / (14 * K * L) := by field_simp; norm_num
    rw [this]; linarith
  rw [lt_div_iff₀ (by positivity)] at hlt
  nlinarith


theorem zeta_zero_free_region_of_hyp3 (H3 : ZetaHyp3) (H3b : ZetaHyp3b) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 2 ≤ |t| → 1 - c / Real.log |t| < σ →
      riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 :=
  zeta_zero_free_of_hyp zetaHyp1_proof H3 H3b


lemma log_bounds (γ : ℝ) (hγ : 2 ≤ |γ|) :
    1/2 ≤ Real.log |γ| ∧ Real.log (250 * |γ|) + 1 ≤ 15 * Real.log |γ| := by
  have hl2 : 1/2 ≤ Real.log |γ| := by
    have := Real.log_le_log (by norm_num) hγ
    have := Real.log_two_gt_d9; linarith
  refine ⟨hl2, ?_⟩
  have h250 : Real.log 250 < 6 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he := Real.exp_one_gt_d9
    have : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7) (by linarith : (2.7:ℝ) ≤ Real.exp 1) 6]
  rw [Real.log_mul (by norm_num) (by positivity)]
  linarith

lemma landau_zeta_core (HL : LandauLemma) : ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * I)).re ≤ C * Real.log |γ| ∧
    ∀ β : ℝ, |2 - β| ≤ 7/5 → β < σ → riemannZeta ((β:ℂ) + (γ:ℂ) * I) = 0 →
      (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * I)).re
        ≤ C * Real.log |γ| - 1 / (σ - β) := by
  obtain ⟨K, hK⟩ := HL 1 (7/5) (9/5) one_pos (by norm_num) (by norm_num)
  refine ⟨15 * |K| + 1, by positivity, ?_⟩
  intro γ hγ σ hσ1 hσ2
  set s0 : ℂ := (2:ℂ) + (γ:ℂ) * I with hs0
  set z : ℂ := (σ:ℂ) + (γ:ℂ) * I with hz
  obtain ⟨hl2, hlM⟩ := log_bounds γ hγ
  have hγ0 : 0 < |γ| := by linarith
  have hgs0 : gz s0 ≠ 0 := by
    have := gz_disk_bound γ hγ s0 (Metric.mem_closedBall_self (by norm_num))
    intro h; rw [h] at this
    have hs01 : s0 ≠ 1 := by
      intro h'; have := congrArg Complex.im h'; simp [hs0] at this; rw [this] at hγ; simp at hγ; linarith
    rw [gz_of_ne hs01] at h
    rcases mul_eq_zero.mp h with h' | h'
    · exact hs01 (sub_eq_zero.mp h')
    · exact riemannZeta_ne_zero_of_one_le_re (by simp [hs0]) h'
  have han : AnalyticOnNhd ℂ gz (Metric.closedBall s0 (9/5)) :=
    fun w _ => gz_differentiable.analyticAt w
  have hzs : z - s0 = ((σ - 2 : ℝ) : ℂ) := by rw [hz, hs0]; push_cast; ring
  have hzd : ‖z - s0‖ ≤ 1 := by
    rw [hzs, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hzre : z.re = σ := by simp [hz]
  have hzeros : ∀ w ∈ Metric.closedBall s0 (7/5), gz w = 0 → w.re < z.re := by
    intro w _ hw0
    obtain ⟨_, hzw⟩ := gz_zero hw0
    rw [hzre]
    by_contra hc
    exact riemannZeta_ne_zero_of_one_le_re (by linarith) hzw
  obtain ⟨hA, hB⟩ := hK gz s0 _ han hgs0 (gz_disk_bound γ hγ) z hzd hzeros
  have hz1 : z ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp [hz] at this; rw [this] at hγ; simp at hγ; linarith
  have hzz : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hzre]; linarith)
  have hrel := gz_logderiv hz1 hzz
  have hlog : (-deriv riemannZeta z / riemannZeta z).re = (-deriv gz z / gz z).re + (1 / (z - 1)).re := by
    rw [hrel]; simp
  have hr1 : (1 / (z - 1)).re ≤ 1/2 := by
    have h1 : |γ| ≤ ‖z - 1‖ := by
      have := Complex.abs_im_le_norm (z - 1); simpa [hz] using this
    have h2 : (1 / (z - 1)).re ≤ ‖1 / (z - 1)‖ := Complex.re_le_norm _
    rw [norm_div, norm_one] at h2
    have h3 : 1 / ‖z - 1‖ ≤ 1/2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hKM : K * (Real.log (250 * |γ|) + 1) ≤ 15 * |K| * Real.log |γ| := by
    have h0 : 0 ≤ Real.log (250 * |γ|) + 1 := by
      have := Real.log_nonneg (by nlinarith : (1:ℝ) ≤ 250 * |γ|); linarith
    calc K * (Real.log (250 * |γ|) + 1) ≤ |K| * (Real.log (250 * |γ|) + 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self K) h0
      _ ≤ |K| * (15 * Real.log |γ|) := mul_le_mul_of_nonneg_left hlM (abs_nonneg K)
      _ = 15 * |K| * Real.log |γ| := by ring
  refine ⟨?_, ?_⟩
  · rw [hlog]; nlinarith
  · intro β hβ hβσ hβz
    set ρ : ℂ := (β:ℂ) + (γ:ℂ) * I with hρ
    have hρs : ρ - s0 = ((β - 2 : ℝ) : ℂ) := by rw [hρ, hs0]; push_cast; ring
    have hρm : ρ ∈ Metric.closedBall s0 (7/5) := by
      rw [Metric.mem_closedBall, dist_eq_norm, hρs, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact hβ
    have hρ0 : gz ρ = 0 := by
      have hρ1 : ρ ≠ 1 := by
        intro h; have := congrArg Complex.im h; simp [hρ] at this; rw [this] at hγ; simp at hγ; linarith
      rw [gz_of_ne hρ1, hβz, mul_zero]
    have hb := hB ρ hρm hρ0
    have hzr : z - ρ = ((σ - β : ℝ) : ℂ) := by rw [hz, hρ]; push_cast; ring
    have hre1 : (1 / (z - ρ)).re = 1 / (σ - β) := by
      rw [hzr, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hre1] at hb
    rw [hlog]; nlinarith

theorem zetaHyp3b_of_landau (HL : LandauLemma) : ZetaHyp3b := by
  obtain ⟨C, _, hC⟩ := landau_zeta_core HL
  exact ⟨C, fun γ hγ σ h1 h2 => (hC γ hγ σ h1 h2).1⟩

theorem zetaHyp3_of_landau (HL : LandauLemma) : ZetaHyp3 := by
  obtain ⟨C, hC0, hC⟩ := landau_zeta_core HL
  refine ⟨C + 6, fun γ hγ σ β h1 h2 hβσ hβz => ?_⟩
  obtain ⟨hl2, _⟩ := log_bounds γ hγ
  obtain ⟨hA, hB⟩ := hC γ hγ σ h1 h2
  by_cases hβ : |2 - β| ≤ 7/5
  · have := hB β hβ hβσ hβz
    have : 0 ≤ 6 * Real.log |γ| := by linarith
    nlinarith
  · have hβ' : β < 3/5 := by
      by_contra hc; push_neg at hc
      exact hβ (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hpos : 0 < σ - β := by linarith
    have hinv : 1 / (σ - β) ≤ 5/2 := by
      rw [div_le_iff₀ hpos]; linarith
    nlinarith

/-- The classical de la Vallée-Poussin zero-free region, modulo ONLY the zeta-free
  Landau/Borel–Carathéodory disk lemma. -/
theorem zeta_zero_free_region_of_landau (HL : LandauLemma) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 2 ≤ |t| → 1 - c / Real.log |t| < σ →
      riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 :=
  zeta_zero_free_region_of_hyp3 (zetaHyp3_of_landau HL) (zetaHyp3b_of_landau HL)


namespace EM

/-- each Euler-Maclaurin block is a nonnegative real at real s = σ > 0 -/
theorem RM01_emD_real_nonneg (a σ : ℝ) (ha : 0 < a) (hσ : 0 < σ) (h1 : σ ≠ 1) :
    0 ≤ (emD a (σ:ℂ)).re ∧ (emD a (σ:ℂ)).im = 0 := by
  have hs : (σ:ℂ) ≠ 1 := by exact_mod_cast h1
  rw [emD_integral a ha (σ:ℂ) hs]
  have hI : (∫ u in a..(a+1), (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-(σ:ℂ) - 1))
      = ((∫ u in a..(a+1), (u - a) * u ^ (-σ - 1) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    have hu0 : 0 < u := by
      rw [Set.uIcc_of_le (by linarith)] at hu
      linarith [hu.1]
    simp only [Complex.ofReal_mul]
    congr 1
    rw [show (-(σ:ℂ) - 1) = (((-σ - 1 : ℝ)) : ℂ) by push_cast; ring]
    exact (Complex.ofReal_cpow hu0.le _).symm
  have hnn : 0 ≤ ∫ u in a..(a+1), (u - a) * u ^ (-σ - 1) := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro u hu
    exact mul_nonneg (by linarith [hu.1]) (Real.rpow_nonneg (by linarith [hu.1]) _)
  rw [hI, ← Complex.ofReal_mul]
  simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
  exact mul_nonneg hσ.le hnn

/-- W4 whole: zeta has no real zeros in (0,1); in fact ζ(σ) ≤ σ/(σ-1) < 0. -/
theorem RM01_zeta_real_unit_interval (σ : ℝ) (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta (σ : ℂ) ≠ 0 := by
  have hs1 : (σ:ℂ) ≠ 1 := by exact_mod_cast h1.ne
  have hre : 0 < (σ:ℂ).re := by simpa using h0
  have hEM := zeta_euler_maclaurin 1 le_rfl (σ:ℂ) hre hs1
  have hsum : Summable (fun k : ℕ => emD (((1:ℕ):ℝ) + k) (σ:ℂ)) := emTail_summable 1 le_rfl _ hre hs1
  have htail : 0 ≤ (∑' k : ℕ, emD (((1:ℕ):ℝ) + k) (σ:ℂ)).re := by
    rw [Complex.re_tsum hsum]
    exact tsum_nonneg (fun k => (RM01_emD_real_nonneg _ σ (by positivity) h0 h1.ne).1)
  intro hz
  have hEM' : riemannZeta (σ:ℂ) = (((1 + 1 / (σ - 1) : ℝ)) : ℂ)
      - ∑' k : ℕ, emD (((1:ℕ):ℝ) + k) (σ:ℂ) := by
    rw [hEM]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, Nat.cast_one, Complex.one_cpow, div_one]
    push_cast
    ring
  have hval : (riemannZeta (σ:ℂ)).re = 1 + 1 / (σ - 1) - (∑' k : ℕ, emD (((1:ℕ):ℝ) + k) (σ:ℂ)).re := by
    rw [hEM', Complex.sub_re, Complex.ofReal_re]
  have hneg : 1 + 1 / (σ - 1) < 0 := by
    have hc : σ - 1 < 0 := by linarith
    have : 1 / (σ - 1) < -1 := by
      rw [div_lt_iff_of_neg hc]
      linarith
    linarith
  rw [hz, Complex.zero_re] at hval
  set T := (∑' k : ℕ, emD (((1:ℕ):ℝ) + k) (σ:ℂ)).re with hT
  have key : (0:ℝ) = (1 + 1 / (σ - 1)) - T := hval
  have : (1 + 1 / (σ - 1)) - T < 0 := by linarith [htail, hneg]
  rw [← key] at this
  exact lt_irrefl 0 this

end EM


namespace EM

open Filter Topology

/-- T's remainder E: the weighted Euler–Maclaurin tail at w+1 is complex-differentiable on Re w > 0,
for any weights 0 ≤ A k ≤ K (k+1). -/
theorem RM10_T_remainder (A : ℕ → ℝ) (K : ℝ) (hA0 : ∀ k, 0 ≤ A k) (hAK : ∀ k, A k ≤ K * ((k:ℝ) + 1)) :
    DifferentiableOn ℂ (fun w : ℂ => ∑' k : ℕ, ((A k : ℝ) : ℂ) * emD ((k:ℝ) + 1) (w + 1))
      {w : ℂ | 0 < w.re} := by
  intro z hz
  have hz0 : 0 < z.re := hz
  set δ := z.re / 2
  set R := ‖z‖ + 2
  set U : Set ℂ := {s | δ < s.re ∧ ‖s‖ < ‖z‖ + 1}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hzU : z ∈ U := ⟨by simp only [δ]; linarith, by linarith⟩
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hK : 0 ≤ K := by
    have h := (hA0 0).trans (hAK 0); simp at h; exact h
  have hsum : Summable (fun k : ℕ => K * R * ((k : ℝ) + 1) ^ (-(δ + 1))) := by
    apply Summable.mul_left
    have h := (Real.summable_nat_rpow (p := -(δ + 1))).2 (by linarith)
    have := (summable_nat_add_iff 1).2 h
    simpa using this
  have hd : DifferentiableOn ℂ (fun w : ℂ => ∑' k : ℕ, ((A k : ℝ) : ℂ) * emD ((k:ℝ) + 1) (w + 1)) U := by
    apply Complex.differentiableOn_tsum_of_summable_norm hsum
    · intro k s hs
      have hs0 : s ≠ 0 := by
        intro e; have := hs.1; rw [e] at this; simp at this; linarith
      have hs1 : s + 1 ≠ 1 := by intro e; apply hs0; linear_combination e
      have hpos : (0:ℝ) < (k:ℝ) + 1 := by positivity
      have hpos1 : (0:ℝ) < (k:ℝ) + 1 + 1 := by positivity
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.const_mul
      unfold emD
      apply DifferentiableAt.sub
      · refine DifferentiableAt.div ?_ ((differentiableAt_id.add (differentiableAt_const _)).sub
          (differentiableAt_const _)) (sub_ne_zero.2 hs1)
        · apply DifferentiableAt.sub
          · exact ((differentiableAt_const _).sub (differentiableAt_id.add (differentiableAt_const _))).const_cpow
              (Or.inl (by exact_mod_cast hpos.ne'))
          · exact ((differentiableAt_const _).sub (differentiableAt_id.add (differentiableAt_const _))).const_cpow
              (Or.inl (by exact_mod_cast hpos1.ne'))
      · exact ((differentiableAt_id.add (differentiableAt_const _)).neg).const_cpow
          (Or.inl (by exact_mod_cast hpos1.ne'))
    · exact hU
    · intro k s hs
      have hsre : δ < s.re := hs.1
      have hR : ‖s‖ < ‖z‖ + 1 := hs.2
      have hs0 : s ≠ 0 := by
        intro e; rw [e] at hsre; simp at hsre; linarith
      have hs1 : s + 1 ≠ 1 := by intro e; apply hs0; linear_combination e
      have hre1 : (s + 1).re = s.re + 1 := by simp
      have hpos : (0:ℝ) < (k:ℝ) + 1 := by positivity
      have hb := emD_bound_pt ((k:ℝ) + 1) hpos (s + 1) (by rw [hre1]; linarith) hs1
      rw [hre1] at hb
      have hn1 : ‖s + 1‖ ≤ R := by
        calc ‖s + 1‖ ≤ ‖s‖ + ‖(1:ℂ)‖ := norm_add_le _ _
          _ ≤ R := by simp only [R, norm_one]; linarith
      have hAn : ‖((A k : ℝ) : ℂ)‖ = A k := by rw [Complex.norm_real, Real.norm_of_nonneg (hA0 k)]
      have hpow : ((k:ℝ) + 1) * ((k:ℝ) + 1) ^ (-(s.re + 1 + 1)) = ((k:ℝ) + 1) ^ (-(s.re + 1)) := by
        have := Real.rpow_add hpos 1 (-(s.re + 1 + 1))
        rw [Real.rpow_one] at this
        rw [← this]; congr 1; ring
      have e1 : ((k:ℝ) + 1) ^ (-(s.re + 1)) ≤ ((k:ℝ) + 1) ^ (-(δ + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) (by linarith)
      have hp : 0 ≤ ((k:ℝ) + 1) ^ (-(s.re + 1 + 1)) := by positivity
      have hR0 : 0 ≤ R := by simp only [R]; positivity
      rw [norm_mul, hAn]
      calc A k * ‖emD ((k:ℝ) + 1) (s + 1)‖
          ≤ (K * ((k:ℝ) + 1)) * (R * ((k:ℝ) + 1) ^ (-(s.re + 1 + 1))) := by
            gcongr
            · exact hAK k
            · exact hb.trans (by gcongr)
        _ = K * R * (((k:ℝ) + 1) * ((k:ℝ) + 1) ^ (-(s.re + 1 + 1))) := by ring
        _ = K * R * ((k:ℝ) + 1) ^ (-(s.re + 1)) := by rw [hpow]
        _ ≤ K * R * ((k:ℝ) + 1) ^ (-(δ + 1)) := by
            have : 0 ≤ K * R := mul_nonneg hK hR0
            gcongr
  exact ((hd z hzU).differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

end EM

open Filter Topology

/-- zeta has no zeros on a thin half-strip around the real ray (a, ∞), a > 0 (s = 1 excluded). -/
theorem RM10_zeta_strip (a : ℝ) (ha : 0 < a) :
    ∃ η > 0, ∀ s : ℂ, a - η < s.re → |s.im| < η → s ≠ 1 → riemannZeta s ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have hx : ∀ n : ℕ, ∃ s : ℂ, a - 1 / ((n:ℝ) + 1) < s.re ∧ |s.im| < 1 / ((n:ℝ) + 1) ∧ s ≠ 1 ∧
      riemannZeta s = 0 := fun n => hcon _ (by positivity)
  choose x hxre hxim hx1 hx0 using hx
  have hxlt : ∀ n, (x n).re < 1 := fun n => by
    by_contra h; push_neg at h; exact riemannZeta_ne_zero_of_one_le_re h (hx0 n)
  have hinv : ∀ n : ℕ, 1 / ((n:ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hB : ∀ n, x n ∈ Metric.closedBall (0:ℂ) (|a| + 3) := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := Complex.norm_le_abs_re_add_abs_im (x n)
    have hre : |(x n).re| ≤ |a| + 2 := by
      rw [abs_le]; constructor
      · have := hxre n; have := hinv n; have := neg_abs_le a; linarith
      · have := hxlt n; have := abs_nonneg a; linarith
    have him : |(x n).im| ≤ 1 := (hxim n).le.trans (hinv n)
    linarith
  obtain ⟨L, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hB
  have hre_lim : Tendsto (fun n => (x (φ n)).re) atTop (𝓝 L.re) :=
    (Complex.continuous_re.tendsto L).comp hlim
  have him_lim : Tendsto (fun n => (x (φ n)).im) atTop (𝓝 L.im) :=
    (Complex.continuous_im.tendsto L).comp hlim
  have hε : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hLre_ge : a ≤ L.re := by
    have h : Tendsto (fun n => a - 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (a - 0)) := tendsto_const_nhds.sub hε
    rw [sub_zero] at h
    exact le_of_tendsto_of_tendsto h hre_lim (Eventually.of_forall fun n => (hxre (φ n)).le)
  have hLre_le : L.re ≤ 1 := le_of_tendsto hre_lim (Eventually.of_forall fun n => (hxlt (φ n)).le)
  have hLim : L.im = 0 := by
    have habs : Tendsto (fun n => |(x (φ n)).im|) atTop (𝓝 0) :=
      squeeze_zero (fun n => abs_nonneg _) (fun n => (hxim (φ n)).le) hε
    have h2 : Tendsto (fun n => |(x (φ n)).im|) atTop (𝓝 |L.im|) := (continuous_abs.tendsto _).comp him_lim
    exact abs_eq_zero.1 (tendsto_nhds_unique h2 habs)
  rcases hLre_le.lt_or_eq with hlt | heq
  · have hL : L = ((L.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hLim])
    have hL1 : L ≠ 1 := by intro e; rw [e] at hlt; simp at hlt
    have hcont : ContinuousAt riemannZeta L := (differentiableAt_riemannZeta hL1).continuousAt
    have hz : Tendsto (fun n => riemannZeta (x (φ n))) atTop (𝓝 (riemannZeta L)) := hcont.tendsto.comp hlim
    have hz' : Tendsto (fun n => riemannZeta (x (φ n))) atTop (𝓝 0) := by
      simp only [hx0]; exact tendsto_const_nhds
    have hz0 : riemannZeta L = 0 := tendsto_nhds_unique hz hz'
    rw [hL] at hz0
    exact EM.RM01_zeta_real_unit_interval L.re (by linarith) hlt hz0
  · have hL : L = 1 := Complex.ext (by simp [heq]) (by simp [hLim])
    rw [hL] at hlim
    rw [heq] at hre_lim
    have hn : ∀ᶠ n in atTop, ‖x (φ n) - 1‖ < 1 / 2 :=
      (tendsto_iff_norm_sub_tendsto_zero.1 hlim).eventually (gt_mem_nhds (by norm_num))
    have hr : ∀ᶠ n in atTop, (1:ℝ) / 2 < (x (φ n)).re := hre_lim.eventually (lt_mem_nhds (by norm_num))
    obtain ⟨n, hn1, hn2⟩ := (hn.and hr).exists
    exact EM.zeta_ne_zero_of_norm_sub_one_le (x (φ n)) (by linarith) (hx1 _) (by linarith) (hx0 _)



/-- If f is analytic at ρ, not locally zero, and f' = K f near ρ with K continuous at ρ, then f ρ ≠ 0.
(T's last step: zeta' = K zeta with K analytic forbids a zero.) -/
theorem RM10b_no_zero_of_ode (f K : ℂ → ℂ) (ρ : ℂ) (hf : AnalyticAt ℂ f ρ) (hK : ContinuousAt K ρ)
    (hnz : ¬ ∀ᶠ z in 𝓝 ρ, f z = 0) (hode : ∀ᶠ z in 𝓝 ρ, deriv f z = K z * f z) : f ρ ≠ 0 := by
  intro h0
  obtain ⟨n, g, hg, hg0, hfg⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnz
  simp only [smul_eq_mul] at hfg
  have hn : n ≠ 0 := by
    rintro rfl
    have := hfg.self_of_nhds
    simp at this
    rw [this] at h0
    exact hg0 h0
  have hder : ∀ᶠ z in 𝓝 ρ, deriv f z = (n:ℂ) * (z - ρ) ^ (n - 1) * g z + (z - ρ) ^ n * deriv g z := by
    have hfg' := hfg.eventually_nhds
    have hgd := hg.eventually_analyticAt
    filter_upwards [hfg', hgd] with z hz hgz
    have hz' : f =ᶠ[𝓝 z] fun w => (w - ρ) ^ n * g w := hz
    rw [hz'.deriv_eq]
    have h1 : HasDerivAt (fun w => (w - ρ) ^ n) ((n:ℂ) * (z - ρ) ^ (n - 1) * 1) z :=
      ((hasDerivAt_id z).sub_const ρ).pow n
    have h2 := h1.mul hgz.differentiableAt.hasDerivAt
    rw [show (fun w => (w - ρ) ^ n * g w) = (fun w => (w - ρ) ^ n) * g from rfl, h2.deriv]; ring
  set h : ℂ → ℂ := fun z => (n:ℂ) * g z + (z - ρ) * deriv g z - K z * ((z - ρ) * g z) with hdef
  have hcont : ContinuousAt h ρ := by
    have hgc := hg.continuousAt
    have hdg := hg.deriv.continuousAt
    exact ((continuousAt_const.mul hgc).add ((continuousAt_id.sub continuousAt_const).mul hdg)).sub
      (hK.mul ((continuousAt_id.sub continuousAt_const).mul hgc))
  have hzero : ∀ᶠ z in 𝓝[≠] ρ, h z = 0 := by
    have hall := hder.and (hode.and hfg)
    filter_upwards [nhdsWithin_le_nhds hall, self_mem_nhdsWithin] with z hz hzne
    obtain ⟨hd, ho, hf'⟩ := hz
    have hzρ : z - ρ ≠ 0 := sub_ne_zero.2 hzne
    rw [ho, hf'] at hd
    have hpow : (z - ρ) ^ n = (z - ρ) ^ (n - 1) * (z - ρ) := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
    rw [hpow] at hd
    have hp : (z - ρ) ^ (n - 1) ≠ 0 := pow_ne_zero _ hzρ
    simp only [hdef]
    apply mul_left_cancel₀ hp
    linear_combination (-1 : ℂ) * hd
  have hlim : Tendsto h (𝓝[≠] ρ) (𝓝 (h ρ)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim0 : Tendsto h (𝓝[≠] ρ) (𝓝 0) :=
    tendsto_const_nhds.congr' (hzero.mono fun z hz => hz.symm)
  have heq := tendsto_nhds_unique hlim hlim0
  have hng : (n:ℂ) * g ρ = 0 := by simpa [hdef] using heq
  exact hg0 ((mul_eq_zero.1 hng).resolve_left (by exact_mod_cast hn))



/-- the binomial re-expansion of a nonnegative power series, whole: if the re-expanded coefficients at x sum
against t^k, then the original series converges at x + t. (Pringsheim's Tonelli step.) -/
theorem RM03_tonelli_binomial (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (x t : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t)
    (hb : Summable (fun k : ℕ => (∑' n : ℕ, a n * (n.choose k : ℝ) * x ^ (n - k)) * t ^ k))
    (hinner : ∀ k : ℕ, Summable (fun n : ℕ => a n * (n.choose k : ℝ) * x ^ (n - k))) :
    Summable (fun n : ℕ => a n * (x + t) ^ n) := by
  set F : ℕ × ℕ → ℝ := fun p => a p.2 * (p.2.choose p.1 : ℝ) * x ^ (p.2 - p.1) * t ^ p.1 with hF
  have hF0 : 0 ≤ F := fun p => by
    simp only [hF]; have := ha p.2; positivity
  -- summable over (k, n): inner in n, outer in k
  have hsum : Summable F := by
    rw [summable_prod_of_nonneg hF0]
    refine ⟨fun k => ?_, ?_⟩
    · simpa [hF, mul_comm, mul_assoc, mul_left_comm] using (hinner k).mul_right (t ^ k)
    · refine hb.congr (fun k => ?_)
      simp only [hF]
      rw [tsum_mul_right]
  -- swap to (n, k) and read the outer sum
  have hswap : Summable (F ∘ Prod.swap) := hsum.comp_injective Prod.swap_injective
  have hF0' : 0 ≤ F ∘ Prod.swap := fun p => hF0 (Prod.swap p)
  rw [summable_prod_of_nonneg hF0'] at hswap
  refine hswap.2.congr (fun n => ?_)
  -- for fixed n the k-sum is finite and equals a n * (x + t)^n
  have hzero : ∀ k ∉ Finset.range (n + 1), (F ∘ Prod.swap) (n, k) = 0 := by
    intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    simp [hF, Nat.choose_eq_zero_of_lt (by omega : n < k)]
  rw [tsum_eq_sum hzero]
  simp only [Function.comp, Prod.swap, hF]
  rw [add_comm x t, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  ring_nf


/-- the complex re-expansion of a nonnegative power series, whole: if Σ a_n (x + |y|)^n converges, then
Σ_k b_k y^k = Σ_n a_n (x + y)^n with b_k = Σ_n a_n C(n,k) x^(n-k). (Pringsheim's coefficient identity.) -/
theorem RM05_reexpand_complex (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (x : ℝ) (hx : 0 ≤ x) (y : ℂ)
    (hs : Summable (fun n : ℕ => a n * (x + ‖y‖) ^ n))
    (hinner : ∀ k : ℕ, Summable (fun n : ℕ => a n * (n.choose k : ℝ) * x ^ (n - k))) :
    HasSum (fun k : ℕ => (((∑' n : ℕ, a n * (n.choose k : ℝ) * x ^ (n - k) : ℝ)) : ℂ) * y ^ k)
      (∑' n : ℕ, ((a n : ℝ) : ℂ) * ((x : ℂ) + y) ^ n) := by
  -- the real majorant, indexed (n, k)
  set F : ℕ × ℕ → ℝ := fun p => a p.1 * (p.1.choose p.2 : ℝ) * x ^ (p.1 - p.2) * ‖y‖ ^ p.2 with hF
  have hF0 : 0 ≤ F := fun p => by simp only [hF]; have := ha p.1; positivity
  have hFrow : ∀ n : ℕ, HasSum (fun k => F (n, k)) (a n * (x + ‖y‖) ^ n) := by
    intro n
    have hz : ∀ k ∉ Finset.range (n + 1), F (n, k) = 0 := by
      intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      simp [hF, Nat.choose_eq_zero_of_lt (by omega : n < k)]
    convert hasSum_sum_of_ne_finset_zero hz using 1
    all_goals first | infer_instance | skip
    rw [add_comm x, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [hF]; ring
  have hFsum : Summable F := by
    rw [summable_prod_of_nonneg hF0]
    exact ⟨fun n => (hFrow n).summable, hs.congr (fun n => ((hFrow n).tsum_eq).symm)⟩
  -- the complex family, indexed (n, k)
  set G : ℕ × ℕ → ℂ := fun p =>
    (((a p.1 * (p.1.choose p.2 : ℝ) * x ^ (p.1 - p.2) : ℝ)) : ℂ) * y ^ p.2 with hG
  have hGnorm : ∀ p, ‖G p‖ = F p := by
    intro p
    simp only [hG, hF, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by have := ha p.1; positivity)]
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (p.1.choose p.2 : ℝ)), abs_of_nonneg hx]
  have hGsum : Summable G := Summable.of_norm (hFsum.congr (fun p => (hGnorm p).symm))
  -- rows (fixed n): finite, equal a n (x + y)^n
  have hGrow : ∀ n : ℕ, HasSum (fun k => G (n, k)) (((a n : ℝ) : ℂ) * ((x : ℂ) + y) ^ n) := by
    intro n
    have hz : ∀ k ∉ Finset.range (n + 1), G (n, k) = 0 := by
      intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      simp [hG, Nat.choose_eq_zero_of_lt (by omega : n < k)]
    convert hasSum_sum_of_ne_finset_zero hz using 1
    all_goals first | infer_instance | skip
    rw [add_comm (x : ℂ), add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [hG]; push_cast; ring
  -- columns (fixed k): Σ_n G(n,k) = b k * y^k
  have hGcol : ∀ k : ℕ, HasSum (fun n => G (n, k))
      ((((∑' n : ℕ, a n * (n.choose k : ℝ) * x ^ (n - k) : ℝ)) : ℂ) * y ^ k) := by
    intro k
    have := ((hinner k).hasSum.mapL Complex.ofRealCLM).mul_right (y ^ k)
    simpa [hG, Complex.ofReal_tsum] using this
  -- assemble: both iterated sums equal the total
  have htot_rows := hGsum.hasSum.prod_fiberwise hGrow
  have hGsum' : Summable (G ∘ Prod.swap) := hGsum.comp_injective Prod.swap_injective
  have htot_cols := hGsum'.hasSum.prod_fiberwise (fun k => hGcol k)
  have hswap : ∑' p : ℕ × ℕ, (G ∘ Prod.swap) p = ∑' p : ℕ × ℕ, G p :=
    (Equiv.prodComm ℕ ℕ).tsum_eq G
  rw [hswap] at htot_cols
  rw [htot_rows.tsum_eq]
  exact htot_cols


open Complex

/-- the geometry: a closed ball around z0 = r - h of radius 3h/2 sits inside ball(r, ε) when 4h ≤ ε -/
theorem RM02_ball_inside (r ε h : ℝ) (hh : 0 < h) (hhe : 4 * h ≤ ε) :
    Metric.closedBall (((r - h : ℝ)) : ℂ) (3 * h / 2) ⊆ Metric.ball (r : ℂ) ε := by
  intro w hw
  rw [Metric.mem_closedBall] at hw
  rw [Metric.mem_ball]
  have hd : dist (((r - h : ℝ)) : ℂ) (r : ℂ) = h := by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [show r - h - r = -h by ring, abs_neg, abs_of_pos hh]
  calc dist w (r : ℂ) ≤ dist w (((r - h : ℝ)) : ℂ) + dist (((r - h : ℝ)) : ℂ) (r : ℂ) := dist_triangle _ _ _
    _ ≤ 3 * h / 2 + h := by rw [hd]; linarith
    _ < ε := by linarith

/-- Pringsheim, whole: nonnegative coefficients + analytic across r => the series converges past r. -/
theorem RM02_pringsheim (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (r ε : ℝ) (hr : 0 < r) (hε : 0 < ε) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r ∪ Metric.ball (r:ℂ) ε))
    (hser : ∀ z ∈ Metric.ball (0:ℂ) r, HasSum (fun n => (a n : ℂ) * z ^ n) (f z)) :
    ∃ δ > 0, Summable (fun n => a n * (r + δ) ^ n) := by
  set h : ℝ := min r ε / 4 with hhdef
  have hm : 0 < min r ε := lt_min hr hε
  have hh0 : 0 < h := by positivity
  have hhr : h < r := by have := min_le_left r ε; linarith
  have hhe : 4 * h ≤ ε := by have := min_le_right r ε; linarith
  set z0 : ℝ := r - h with hz0
  have hz0pos : 0 < z0 := by linarith
  -- f is analytic on the closed ball of radius 3h/2 around z0
  have hd : DifferentiableOn ℂ f (Metric.closedBall (z0 : ℂ) (3 * h / 2)) :=
    hf.mono ((RM02_ball_inside r ε h hh0 hhe).trans Set.subset_union_right)
  set R : NNReal := ⟨3 * h / 2, by positivity⟩ with hR
  have hRpos : (0 : NNReal) < R := by
    rw [← NNReal.coe_pos]; show (0:ℝ) < 3 * h / 2; positivity
  have hps : HasFPowerSeriesOnBall f (cauchyPowerSeries f (z0 : ℂ) R) (z0 : ℂ) R :=
    hd.hasFPowerSeriesOnBall hRpos
  -- the Taylor coefficients at z0 are the nonnegative reals b k = Σ a n C(n,k) z0^(n-k)
  set b : ℕ → ℝ := fun k => ∑' n, a n * (n.choose k : ℝ) * z0 ^ (n - k) with hb
  -- real convergence of Σ a_n (z0 + s)^n for 0 ≤ s ≤ h/2 (inside the original radius r)
  have hreal : ∀ s : ℝ, 0 ≤ s → s ≤ h / 2 → Summable (fun n : ℕ => a n * (z0 + s) ^ n) := by
    intro s hs0 hs1
    have hz : (((z0 + s : ℝ)) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      rw [hz0]; linarith
    have hc := (hser _ hz).summable
    have hfun : (fun n : ℕ => (((a n * (z0 + s) ^ n : ℝ)) : ℂ))
        = fun n : ℕ => ((a n : ℝ) : ℂ) * (((z0 + s : ℝ)) : ℂ) ^ n := by
      funext n; push_cast; ring
    exact Complex.summable_ofReal.mp (hfun ▸ hc)
  -- the columns Σ_n a_n C(n,k) z0^(n-k) converge (comparison with s = h/2)
  have hinner0 : ∀ k : ℕ, Summable (fun n : ℕ => a n * (n.choose k : ℝ) * z0 ^ (n - k)) := by
    intro k
    have hs : (0 : ℝ) < h / 2 := by positivity
    refine Summable.of_nonneg_of_le (fun n => by have := ha n; positivity) (fun n => ?_)
      ((hreal (h / 2) hs.le le_rfl).mul_right (1 / (h / 2) ^ k))
    have hbin : (n.choose k : ℝ) * z0 ^ (n - k) * (h / 2) ^ k ≤ (z0 + h / 2) ^ n := by
      by_cases hk : k ≤ n
      · rw [add_pow]
        have hle := Finset.single_le_sum (f := fun m => z0 ^ m * (h / 2) ^ (n - m) * (n.choose m : ℝ))
          (fun m _ => by positivity) (Finset.mem_range.2 (by omega : n - k < n + 1))
        rw [Nat.sub_sub_self hk, Nat.choose_symm hk] at hle
        linarith [hle, show (n.choose k : ℝ) * z0 ^ (n - k) * (h / 2) ^ k
          = z0 ^ (n - k) * (h / 2) ^ k * (n.choose k : ℝ) by ring]
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp only [Nat.cast_zero, zero_mul]
        positivity
    have hpow : (0 : ℝ) < (h / 2) ^ k := by positivity
    calc a n * (n.choose k : ℝ) * z0 ^ (n - k)
        = a n * ((n.choose k : ℝ) * z0 ^ (n - k) * (h / 2) ^ k) / (h / 2) ^ k := by
          field_simp
      _ ≤ a n * (z0 + h / 2) ^ n / (h / 2) ^ k := by
          gcongr
          · exact ha n
      _ = a n * (z0 + h / 2) ^ n * (1 / (h / 2) ^ k) := by ring
  -- the series with coefficients b k represents f on the disc of radius h/2 around z0
  have hcoef : ∀ k, (cauchyPowerSeries f (z0 : ℂ) R).coeff k = (b k : ℂ) := by
    set q : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (fun k => ((b k : ℝ) : ℂ))
      with hq_def
    set ρ : NNReal := ⟨h / 2, by positivity⟩ with hρ
    have hρpos : (0 : NNReal) < ρ := by
      rw [← NNReal.coe_pos]; show (0:ℝ) < h / 2; positivity
    have hb0 : ∀ k, 0 ≤ b k := fun k => tsum_nonneg (fun n => by have := ha n; positivity)
    have hq : HasFPowerSeriesOnBall f q (z0 : ℂ) ρ := by
      refine ⟨?_, by simpa using hρpos, ?_⟩
      · -- radius: Σ ‖q n‖ (h/2)^n = Σ b n (h/2)^n converges
        apply FormalMultilinearSeries.le_radius_of_summable
        have hn2 : ‖(((h / 2 : ℝ)) : ℂ)‖ = h / 2 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < h / 2)]
        have H := RM05_reexpand_complex a ha z0 hz0pos.le (((h / 2 : ℝ)) : ℂ)
          (by rw [hn2]; exact hreal (h / 2) (by positivity) le_rfl) hinner0
        have hsC := H.summable
        have hfun : (fun k : ℕ => (((b k * (h / 2) ^ k : ℝ)) : ℂ))
            = fun k : ℕ => (((b k : ℝ)) : ℂ) * ((((h / 2 : ℝ)) : ℂ)) ^ k := by
          funext k; push_cast; ring
        have hsR : Summable (fun k : ℕ => b k * (h / 2) ^ k) :=
          Complex.summable_ofReal.mp (hfun ▸ hsC)
        refine hsR.congr (fun k => ?_)
        rw [hq_def, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hb0 k)]
        rfl
      · intro y hy
        have hny : ‖y‖ < h / 2 := by
          have := EMetric.mem_ball.1 hy
          rw [edist_zero_right] at this
          have h2 : (‖y‖₊ : ENNReal) < (ρ : ENNReal) := this
          rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at h2
          exact h2
        have hs := hreal ‖y‖ (norm_nonneg y) hny.le
        have H := RM05_reexpand_complex a ha z0 hz0pos.le y hs hinner0
        have hzy : (((z0 : ℝ)) : ℂ) + y ∈ Metric.ball (0 : ℂ) r := by
          rw [Metric.mem_ball, dist_zero_right]
          calc ‖(((z0 : ℝ)) : ℂ) + y‖ ≤ ‖(((z0 : ℝ)) : ℂ)‖ + ‖y‖ := norm_add_le _ _
            _ = z0 + ‖y‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz0pos]
            _ < r := by rw [hz0]; linarith
        rw [(hser _ hzy).tsum_eq] at H
        simp_rw [hq_def, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
        exact H
    have heq := hps.hasFPowerSeriesAt.eq_formalMultilinearSeries hq.hasFPowerSeriesAt
    intro k
    rw [heq, hq_def, FormalMultilinearSeries.coeff_ofScalars]
  -- the Taylor series converges at t = 5h/4 < 3h/2
  set t : ℝ := 5 * h / 4 with ht
  have htR : ((‖((t : ℝ) : ℂ)‖₊ : NNReal) : ENNReal) < (R : ENNReal) := by
    rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    simp only [nnnorm_real, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_mk]
    rw [abs_of_pos (by positivity)]
    change (5 * h / 4 : ℝ) < 3 * h / 2
    linarith
  have hbt : Summable (fun k => b k * t ^ k) := by
    have hb0 : ∀ k, 0 ≤ b k := fun k => tsum_nonneg (fun n => by have := ha n; positivity)
    have hmem : ((t : ℝ) : ℂ) ∈ EMetric.ball (0 : ℂ) (cauchyPowerSeries f (z0 : ℂ) R).radius :=
      EMetric.mem_ball.2 (lt_of_lt_of_le (by simpa [edist_zero_right] using htR) hps.r_le)
    have hn := (cauchyPowerSeries f (z0 : ℂ) R).summable_norm_apply hmem
    refine hn.congr (fun k => ?_)
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, hcoef k, smul_eq_mul, norm_mul, norm_pow,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (hb0 k), abs_of_pos (by positivity : (0:ℝ) < t)]
    ring
  -- Tonelli: Σ_k b_k t^k = Σ_n a_n (z0 + t)^n, all terms nonnegative
  have htonelli : Summable (fun n => a n * (z0 + t) ^ n) := by
    have hinner : ∀ k : ℕ, Summable (fun n : ℕ => a n * (n.choose k : ℝ) * z0 ^ (n - k)) := by
      intro k
      have hs : (0 : ℝ) < h / 2 := by positivity
      have hrs : Summable (fun n : ℕ => a n * (z0 + h / 2) ^ n) := by
        have hz : (((z0 + h / 2 : ℝ)) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity)]
          rw [hz0]; linarith
        have hc := (hser _ hz).summable
        have hfun : (fun n : ℕ => (((a n * (z0 + h / 2) ^ n : ℝ)) : ℂ))
            = fun n : ℕ => ((a n : ℝ) : ℂ) * (((z0 + h / 2 : ℝ)) : ℂ) ^ n := by
          funext n; push_cast; ring
        exact Complex.summable_ofReal.mp (hfun ▸ hc)
      refine Summable.of_nonneg_of_le (fun n => by have := ha n; positivity) (fun n => ?_)
        (hrs.mul_right (1 / (h / 2) ^ k))
      have hbin : (n.choose k : ℝ) * z0 ^ (n - k) * (h / 2) ^ k ≤ (z0 + h / 2) ^ n := by
        by_cases hk : k ≤ n
        · rw [add_pow]
          have hle := Finset.single_le_sum (f := fun m => z0 ^ m * (h / 2) ^ (n - m) * (n.choose m : ℝ))
            (fun m _ => by positivity) (Finset.mem_range.2 (by omega : n - k < n + 1))
          rw [Nat.sub_sub_self hk, Nat.choose_symm hk] at hle
          linarith [hle, show (n.choose k : ℝ) * z0 ^ (n - k) * (h / 2) ^ k
            = z0 ^ (n - k) * (h / 2) ^ k * (n.choose k : ℝ) by ring]
        · rw [Nat.choose_eq_zero_of_lt (by omega)]
          simp only [Nat.cast_zero, zero_mul]
          positivity
      have hpow : (0 : ℝ) < (h / 2) ^ k := by positivity
      calc a n * (n.choose k : ℝ) * z0 ^ (n - k)
          = a n * ((n.choose k : ℝ) * z0 ^ (n - k) * (h / 2) ^ k) / (h / 2) ^ k := by
            field_simp
        _ ≤ a n * (z0 + h / 2) ^ n / (h / 2) ^ k := by
            gcongr
            · exact ha n
        _ = a n * (z0 + h / 2) ^ n * (1 / (h / 2) ^ k) := by ring
    exact RM03_tonelli_binomial a ha z0 t hz0pos.le (by positivity) hbt hinner
  refine ⟨h / 4, by positivity, ?_⟩
  have : r + h / 4 = z0 + t := by rw [hz0, ht]; ring
  rw [this]
  exact htonelli


/-- the exponential re-expansion, whole: for nonnegative c n and L n, if Σ c_n exp(L_n |w|) converges then
Σ_k (Σ_n c_n L_n^k / k!) w^k = Σ_n c_n exp(L_n w). (Landau's coefficient identity, the Dirichlet twin of RM05.) -/
theorem RM06_exp_reexpand (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (L : ℕ → ℝ) (hL : ∀ n, 0 ≤ L n) (w : ℂ)
    (hs : Summable (fun n : ℕ => c n * Real.exp (L n * ‖w‖)))
    (hinner : ∀ k : ℕ, Summable (fun n : ℕ => c n * (L n ^ k / (k.factorial : ℝ)))) :
    HasSum (fun k : ℕ => (((∑' n : ℕ, c n * (L n ^ k / (k.factorial : ℝ)) : ℝ)) : ℂ) * w ^ k)
      (∑' n : ℕ, ((c n : ℝ) : ℂ) * Complex.exp (((L n : ℝ) : ℂ) * w)) := by
  -- the real majorant, indexed (n, k)
  set F : ℕ × ℕ → ℝ := fun p => c p.1 * (L p.1 ^ p.2 / (p.2.factorial : ℝ)) * ‖w‖ ^ p.2 with hF
  have hF0 : 0 ≤ F := fun p => by simp only [hF]; have := hc p.1; have := hL p.1; positivity
  have hFrow : ∀ n : ℕ, HasSum (fun k => F (n, k)) (c n * Real.exp (L n * ‖w‖)) := by
    intro n
    have he := NormedSpace.expSeries_div_hasSum_exp ((L n * ‖w‖ : ℝ))
    rw [← Real.exp_eq_exp_ℝ] at he
    convert he.mul_left (c n) using 1
    funext k
    simp only [hF]
    rw [mul_pow]
    ring
  have hFsum : Summable F := by
    rw [summable_prod_of_nonneg hF0]
    exact ⟨fun n => (hFrow n).summable, hs.congr (fun n => ((hFrow n).tsum_eq).symm)⟩
  -- the complex family
  set G : ℕ × ℕ → ℂ := fun p =>
    (((c p.1 * (L p.1 ^ p.2 / (p.2.factorial : ℝ)) : ℝ)) : ℂ) * w ^ p.2 with hG
  have hGnorm : ∀ p, ‖G p‖ = F p := by
    intro p
    simp only [hG, hF, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by have := hc p.1; have := hL p.1; positivity : (0:ℝ) ≤ c p.1)]
    rw [abs_of_nonneg (by have := hL p.1; positivity : (0:ℝ) ≤ L p.1 ^ p.2 / (p.2.factorial : ℝ))]
  have hGsum : Summable G := Summable.of_norm (hFsum.congr (fun p => (hGnorm p).symm))
  have hGrow : ∀ n : ℕ, HasSum (fun k => G (n, k)) (((c n : ℝ) : ℂ) * Complex.exp (((L n : ℝ) : ℂ) * w)) := by
    intro n
    have he := NormedSpace.expSeries_div_hasSum_exp ((((L n : ℝ) : ℂ) * w : ℂ))
    rw [← Complex.exp_eq_exp_ℂ] at he
    have := he.mul_left ((c n : ℝ) : ℂ)
    convert this using 1
    funext k
    simp only [hG]; push_cast; ring
  have hGcol : ∀ k : ℕ, HasSum (fun n => G (n, k))
      ((((∑' n : ℕ, c n * (L n ^ k / (k.factorial : ℝ)) : ℝ)) : ℂ) * w ^ k) := by
    intro k
    have := ((hinner k).hasSum.mapL Complex.ofRealCLM).mul_right (w ^ k)
    simpa [hG, Complex.ofReal_tsum] using this
  have htot_rows := hGsum.hasSum.prod_fiberwise hGrow
  have hGsum' : Summable (G ∘ Prod.swap) := hGsum.comp_injective Prod.swap_injective
  have htot_cols := hGsum'.hasSum.prod_fiberwise (fun k => hGcol k)
  have hswap : ∑' p : ℕ × ℕ, (G ∘ Prod.swap) p = ∑' p : ℕ × ℕ, G p :=
    (Equiv.prodComm ℕ ℕ).tsum_eq G
  rw [hswap] at htot_cols
  rw [htot_rows.tsum_eq]
  exact htot_cols

/-- the Dirichlet-to-exponential bridge, whole: (n+1)^(-s) = (n+1)^(-(σ0+1)) · exp(log(n+1) · ((σ0+1) - s)). -/
theorem RM06_cpow_exp_bridge (n : ℕ) (σ0 : ℝ) (s : ℂ) :
    (((n + 1 : ℕ) : ℂ)) ^ (-s)
      = ((((n + 1 : ℕ) : ℝ) ^ (-(σ0 + 1)) : ℝ) : ℂ)
        * Complex.exp (((Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (((σ0 + 1 : ℝ) : ℂ) - s)) := by
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hne : (((n + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast hpos.ne'
  have hlog : Complex.log (((n + 1 : ℕ) : ℂ)) = ((Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [show (((n + 1 : ℕ) : ℂ)) = ((((n + 1 : ℕ) : ℝ)) : ℂ) by push_cast; ring]
    exact (Complex.ofReal_log hpos.le).symm
  rw [Complex.cpow_def_of_ne_zero hne, hlog]
  rw [Real.rpow_def_of_pos hpos, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring


/-- LANDAU'S THEOREM for Dirichlet series with nonnegative coefficients, whole: if Σ c_n (n+1)^(-s) converges to F
for Re s > σ0 and F is analytic on a disc around the real point σ0, the series converges a little left of σ0. -/
theorem RM06_landau_dirichlet (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (σ0 ε : ℝ) (hε : 0 < ε) (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F (Set.preimage Complex.re (Set.Ioi σ0) ∪ Metric.ball (σ0 : ℂ) ε))
    (hser : ∀ s : ℂ, σ0 < s.re → HasSum (fun n : ℕ => (c n : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)) (F s)) :
    ∃ δ > 0, Summable (fun n : ℕ => c n * ((n + 1 : ℕ) : ℝ) ^ (-(σ0 - δ))) := by
  set N : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ) with hN
  have hNpos : ∀ n, 0 < N n := fun n => by simp only [hN]; positivity
  set L : ℕ → ℝ := fun n => Real.log (N n) with hLdef
  have hL : ∀ n, 0 ≤ L n := fun n => Real.log_nonneg (by simp only [hN]; exact_mod_cast Nat.succ_pos n)
  set c' : ℕ → ℝ := fun n => c n * N n ^ (-(σ0 + 1)) with hc'def
  have hc' : ∀ n, 0 ≤ c' n := fun n => mul_nonneg (hc n) (Real.rpow_nonneg (hNpos n).le _)
  -- the real identity c n N^(-(σ0+1-t)) = c' n exp(L t)
  have hreal_id : ∀ (n : ℕ) (t : ℝ), c n * N n ^ (-(σ0 + 1 - t)) = c' n * Real.exp (L n * t) := by
    intro n t
    simp only [hc'def, hLdef]
    rw [show -(σ0 + 1 - t) = -(σ0 + 1) + t by ring, Real.rpow_add (hNpos n),
      Real.rpow_def_of_pos (hNpos n) t]
    ring
  -- real convergence strictly right of σ0
  have hsR : ∀ t : ℝ, t < 1 → Summable (fun n : ℕ => c' n * Real.exp (L n * t)) := by
    intro t ht
    have hs := hser (((σ0 + 1 - t : ℝ)) : ℂ) (by simp; linarith)
    have hfun : (fun n : ℕ => (((c n * N n ^ (-(σ0 + 1 - t)) : ℝ)) : ℂ))
        = fun n : ℕ => ((c n : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-((((σ0 + 1 - t : ℝ)) : ℂ))) := by
      funext n
      rw [Complex.ofReal_mul, Complex.ofReal_cpow (hNpos n).le]
      simp [hN]
    have hR : Summable (fun n : ℕ => c n * N n ^ (-(σ0 + 1 - t))) :=
      Complex.summable_ofReal.mp (hfun ▸ hs.summable)
    exact hR.congr (fun n => hreal_id n t)
  -- columns: c' n L^k / k! <= c' n exp(L/2) 2^k
  have hinner : ∀ k : ℕ, Summable (fun n : ℕ => c' n * (L n ^ k / (k.factorial : ℝ))) := by
    intro k
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hc' n) (by have := hL n; positivity))
      (fun n => ?_) ((hsR (1 / 2) (by norm_num)).mul_right ((2 : ℝ) ^ k))
    have hb := Real.pow_div_factorial_le_exp (L n / 2) (by have := hL n; positivity) k
    have h2 : L n ^ k / (k.factorial : ℝ) = (L n / 2) ^ k / (k.factorial : ℝ) * 2 ^ k := by
      rw [div_pow]; field_simp
    rw [h2]
    calc c' n * ((L n / 2) ^ k / (k.factorial : ℝ) * 2 ^ k)
        ≤ c' n * (Real.exp (L n / 2) * 2 ^ k) := by
          gcongr
          · exact hc' n
      _ = c' n * Real.exp (L n * (1 / 2)) * 2 ^ k := by ring_nf
  -- the power series g(w) = F(σ0 + 1 - w)
  set a : ℕ → ℝ := fun k => ∑' n : ℕ, c' n * (L n ^ k / (k.factorial : ℝ)) with hadef
  have ha : ∀ k, 0 ≤ a k := fun k => tsum_nonneg (fun n => mul_nonneg (hc' n) (by have := hL n; positivity))
  set g : ℂ → ℂ := fun w => F ((((σ0 + 1 : ℝ)) : ℂ) - w) with hgdef
  have hg : DifferentiableOn ℂ g (Metric.ball 0 1 ∪ Metric.ball ((1 : ℝ) : ℂ) ε) := by
    refine hF.comp ((differentiableOn_const _).sub differentiableOn_id) ?_
    intro w hw
    rcases hw with hw | hw
    · left
      simp only [Set.mem_preimage, Set.mem_Ioi, Complex.sub_re, Complex.ofReal_re]
      rw [Metric.mem_ball, dist_zero_right] at hw
      have hre : w.re < 1 := lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt (Complex.abs_re_le_norm w) hw)
      linarith
    · right
      rw [Metric.mem_ball] at hw ⊢
      have hid : (((σ0 + 1 : ℝ)) : ℂ) - w - (σ0 : ℂ) = -(w - ((1 : ℝ) : ℂ)) := by push_cast; ring
      rw [dist_eq_norm, hid, norm_neg, ← dist_eq_norm]
      exact hw
  have hgser : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k => ((a k : ℝ) : ℂ) * w ^ k) (g w) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have H := RM06_exp_reexpand c' hc' L hL w (hsR ‖w‖ hw) hinner
    have hs := hser ((((σ0 + 1 : ℝ)) : ℂ) - w) (by
      simp only [Complex.sub_re, Complex.ofReal_re]
      have := lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt (Complex.abs_re_le_norm w) hw)
      linarith)
    have hterm : ∀ n : ℕ, ((c n : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-((((σ0 + 1 : ℝ)) : ℂ) - w))
        = ((c' n : ℝ) : ℂ) * Complex.exp (((L n : ℝ) : ℂ) * w) := by
      intro n
      rw [RM06_cpow_exp_bridge n σ0 ((((σ0 + 1 : ℝ)) : ℂ) - w)]
      simp only [hc'def, hLdef, hN]
      push_cast
      ring_nf
    rw [show g w = ∑' n : ℕ, ((c' n : ℝ) : ℂ) * Complex.exp (((L n : ℝ) : ℂ) * w) by
      rw [hgdef]; simp only; rw [← hs.tsum_eq]; exact tsum_congr hterm]
    exact H
  obtain ⟨δ, hδ, hsum⟩ := RM02_pringsheim a ha 1 ε one_pos hε g (by simpa using hg) hgser
  -- swap back: Σ_k a_k (1+δ)^k < ∞  =>  Σ_n c' n exp(L n (1+δ)) < ∞
  set G : ℕ × ℕ → ℝ := fun p => c' p.2 * (L p.2 ^ p.1 / (p.1.factorial : ℝ)) * (1 + δ) ^ p.1 with hGdef
  have hG0 : 0 ≤ G := fun p => by
    simp only [hGdef]; have := hc' p.2; have := hL p.2; positivity
  have hGs : Summable G := by
    rw [summable_prod_of_nonneg hG0]
    refine ⟨fun k => ?_, ?_⟩
    · have := (hinner k).mul_right ((1 + δ) ^ k)
      exact this
    · refine hsum.congr (fun k => ?_)
      show (∑' n : ℕ, c' n * (L n ^ k / (k.factorial : ℝ))) * (1 + δ) ^ k
        = ∑' n : ℕ, c' n * (L n ^ k / (k.factorial : ℝ)) * (1 + δ) ^ k
      rw [tsum_mul_right]
  have hGs' := hGs.comp_injective Prod.swap_injective
  rw [summable_prod_of_nonneg (f := G ∘ Prod.swap) (fun p => hG0 (Prod.swap p))] at hGs'
  refine ⟨δ, hδ, hGs'.2.congr (fun n => ?_)⟩
  have he := NormedSpace.expSeries_div_hasSum_exp ((L n * (1 + δ) : ℝ))
  rw [← Real.exp_eq_exp_ℝ] at he
  have he2 : HasSum (fun k => G (k, n)) (c' n * Real.exp (L n * (1 + δ))) := by
    convert he.mul_left (c' n) using 1
    funext k; simp only [hGdef]; rw [mul_pow]; ring
  simp only [Function.comp, Prod.swap]
  rw [he2.tsum_eq, ← hreal_id n (1 + δ)]
  congr 2
  ring

open Filter Topology

/-- Landau's abscissa theorem, whole: a nonnegative Dirichlet series whose sum continues analytically along a
thin strip around every real point right of θ converges at every real point right of θ. -/
theorem RM10_landau_abscissa (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (θ σ1 : ℝ) (hθ1 : θ < σ1)
    (h1 : Summable (fun n : ℕ => c n * ((n + 1 : ℕ) : ℝ) ^ (-σ1)))
    (Φ : ℂ → ℂ)
    (hΦ : ∀ a : ℝ, θ < a → ∃ η > 0, DifferentiableOn ℂ Φ {s : ℂ | a - η < s.re ∧ |s.im| < η})
    (hagree : ∀ s : ℂ, σ1 < s.re →
      HasSum (fun n : ℕ => (c n : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)) (Φ s)) :
    ∀ σ : ℝ, θ < σ → Summable (fun n : ℕ => c n * ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
  have hone : ∀ n : ℕ, (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := fun n => by exact_mod_cast Nat.le_add_left 1 n
  have mono : ∀ σ σ' : ℝ, σ ≤ σ' → Summable (fun n : ℕ => c n * ((n + 1 : ℕ) : ℝ) ^ (-σ)) →
      Summable (fun n : ℕ => c n * ((n + 1 : ℕ) : ℝ) ^ (-σ')) := by
    intro σ σ' h hs
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hc n) (by positivity)) (fun n => ?_) hs
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hone n) (by linarith)) (hc n)
  set S : Set ℝ := {σ : ℝ | θ < σ ∧ Summable (fun n : ℕ => c n * ((n + 1 : ℕ) : ℝ) ^ (-σ))} with hSdef
  have hSne : S.Nonempty := ⟨σ1, hθ1, h1⟩
  have hSbdd : BddBelow S := ⟨θ, fun x hx => hx.1.le⟩
  have hσs1 : sInf S ≤ σ1 := csInf_le hSbdd ⟨hθ1, h1⟩
  have above : ∀ σ : ℝ, sInf S < σ → Summable (fun n : ℕ => c n * ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
    intro σ hσ
    obtain ⟨x, hxS, hx⟩ := exists_lt_of_csInf_lt hSne hσ
    exact mono x σ hx.le hxS.2
  intro σ hσ
  by_cases hcase : sInf S < σ
  · exact above σ hcase
  exfalso
  set σs := sInf S with hσsdef
  have hθs : θ < σs := lt_of_lt_of_le hσ (not_lt.1 hcase)
  obtain ⟨η, hη, hΦd⟩ := hΦ σs hθs
  have hnorm : ∀ (n : ℕ) (s : ℂ), ‖(c n : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)‖
      = c n * ((n + 1 : ℕ) : ℝ) ^ (-s.re) := by
    intro n s
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc n),
      Complex.norm_natCast_cpow_of_pos (by omega : 0 < n + 1)]
    simp
  have hsumG : ∀ s : ℂ, σs < s.re → HasSum (fun n : ℕ => (c n : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s))
      (∑' n : ℕ, (c n : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
    intro s hs
    exact (Summable.of_norm ((above s.re hs).congr (fun n => (hnorm n s).symm))).hasSum
  have hGd : DifferentiableOn ℂ (fun s : ℂ => ∑' n : ℕ, (c n : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s))
      {s : ℂ | σs < s.re} := by
    intro z hz
    have hz' : σs < z.re := hz
    set U : Set ℂ := {s : ℂ | (σs + z.re) / 2 < s.re} with hUdef
    have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hzU : z ∈ U := by show (σs + z.re) / 2 < z.re; linarith
    have hd : DifferentiableOn ℂ (fun s : ℂ => ∑' n : ℕ, (c n : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)) U := by
      apply Complex.differentiableOn_tsum_of_summable_norm (above ((σs + z.re) / 2) (by linarith))
      · intro n s _
        apply DifferentiableAt.differentiableWithinAt
        apply DifferentiableAt.const_mul
        exact (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast (Nat.succ_pos n).ne'))
      · exact hU
      · intro n s hs
        have hs' : (σs + z.re) / 2 < s.re := hs
        rw [hnorm]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hone n) (by linarith)) (hc n)
    exact ((hd z hzU).differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt
  set G : ℂ → ℂ := fun s => ∑' n : ℕ, (c n : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s) with hGdef
  -- the identity theorem on the thin half-strip V
  set V : Set ℂ := {s : ℂ | σs < s.re} ∩ ({s : ℂ | s.im < η} ∩ {s : ℂ | -η < s.im}) with hVdef
  have hVo : IsOpen V := (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_im continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im))
  have hVc : IsPreconnected V := ((convex_halfSpace_re_gt σs).inter
    ((convex_halfSpace_im_lt η).inter (convex_halfSpace_im_gt (-η)))).isPreconnected
  have hVstrip : V ⊆ {s : ℂ | σs - η < s.re ∧ |s.im| < η} := by
    intro s hs
    exact ⟨by linarith [hs.1.out], abs_lt.2 ⟨hs.2.2.out, hs.2.1.out⟩⟩
  have hVhalf : V ⊆ {s : ℂ | σs < s.re} := fun s hs => hs.1
  have hz0 : ((σ1 + 1 : ℝ) : ℂ) ∈ V := by
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith
  have hev : G =ᶠ[𝓝 ((σ1 + 1 : ℝ) : ℂ)] Φ := by
    have hop : IsOpen {s : ℂ | σ1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hop.mem_nhds (by simp : σ1 < (((σ1 + 1 : ℝ) : ℂ)).re)] with s hs
    have hs' : σ1 < s.re := hs
    exact (hsumG s (by linarith)).unique (hagree s hs')
  have hEq : Set.EqOn G Φ V :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq ((hGd.mono hVhalf).analyticOnNhd hVo)
      ((hΦd.mono hVstrip).analyticOnNhd hVo) hVc hz0 hev
  -- the glued function
  set Ft : ℂ → ℂ := fun s => if σs < s.re then G s else Φ s with hFtdef
  have hball : ∀ w ∈ Metric.ball (σs : ℂ) η, σs - η < w.re ∧ |w.im| < η := by
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have h1' := Complex.abs_re_le_norm (w - σs)
    have h2' := Complex.abs_im_le_norm (w - σs)
    simp at h1' h2'
    exact ⟨by linarith [(abs_lt.1 (lt_of_le_of_lt h1' hw)).1], lt_of_le_of_lt h2' hw⟩
  have hFtball : ∀ w ∈ Metric.ball (σs : ℂ) η, Ft w = Φ w := by
    intro w hw
    simp only [hFtdef]
    split_ifs with h
    · obtain ⟨_, him⟩ := hball w hw
      exact hEq ⟨h, (abs_lt.1 him).2, (abs_lt.1 him).1⟩
    · rfl
  have hFthalf : ∀ w : ℂ, σs < w.re → Ft w = G w := fun w hw => by simp only [hFtdef]; rw [if_pos hw]
  have hFtd : DifferentiableOn ℂ Ft (Set.preimage Complex.re (Set.Ioi σs) ∪ Metric.ball (σs : ℂ) η) := by
    intro w hw
    rcases hw with hw | hw
    · have hw' : σs < w.re := hw
      have hop : IsOpen {s : ℂ | σs < s.re} := isOpen_lt continuous_const Complex.continuous_re
      have hGa : DifferentiableAt ℂ G w := (hGd w hw').differentiableAt (hop.mem_nhds hw')
      refine (hGa.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hop.mem_nhds hw'] with s hs
      exact hFthalf s hs
    · have hstrip_open : IsOpen {s : ℂ | σs - η < s.re ∧ |s.im| < η} :=
        (isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
      have hΦa : DifferentiableAt ℂ Φ w :=
        (hΦd w (hball w hw)).differentiableAt (hstrip_open.mem_nhds (hball w hw))
      refine (hΦa.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with s hs
      exact hFtball s hs
  have hser : ∀ s : ℂ, σs < s.re → HasSum (fun n : ℕ => (c n : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)) (Ft s) := by
    intro s hs
    rw [hFthalf s hs]
    exact hsumG s hs
  obtain ⟨δ, hδ, hsδ⟩ := RM06_landau_dirichlet c hc σs η hη Ft hFtd hser
  set x := max (σs - δ) ((θ + σs) / 2) with hxdef
  have hxS : x ∈ S := ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), mono (σs - δ) x (le_max_left _ _) hsδ⟩
  have hxlt : x < σs := max_lt (by linarith) (by linarith)
  have := csInf_le hSbdd hxS
  linarith



open Finset Filter Topology

/-- T's Abel identity in the limit, whole: if the boundary term w(N-1)·A(N) → 0 and the weight-difference series
Σ (w(i+1) - w(i)) A(i+1) converges, the partial sums of Σ w_i a_i converge to minus that series. -/
theorem RM08_T_abel_limit (a w : ℕ → ℂ)
    (hbd : Tendsto (fun N : ℕ => w (N - 1) * ∑ j ∈ range N, a j) atTop (𝓝 0))
    (hsum : Summable (fun i : ℕ => (w (i + 1) - w i) * ∑ j ∈ range (i + 1), a j)) :
    Tendsto (fun N : ℕ => ∑ i ∈ range N, w i * a i) atTop
      (𝓝 (-(∑' i : ℕ, (w (i + 1) - w i) * ∑ j ∈ range (i + 1), a j))) := by
  have hfin : ∀ N : ℕ, ∑ i ∈ range N, w i * a i
      = w (N - 1) * (∑ j ∈ range N, a j)
        - ∑ i ∈ range (N - 1), (w (i + 1) - w i) * ∑ j ∈ range (i + 1), a j := by
    intro N
    have h := Finset.sum_range_by_parts w a N
    simpa [smul_eq_mul] using h
  have hpart : Tendsto (fun N : ℕ => ∑ i ∈ range (N - 1), (w (i + 1) - w i) * ∑ j ∈ range (i + 1), a j)
      atTop (𝓝 (∑' i : ℕ, (w (i + 1) - w i) * ∑ j ∈ range (i + 1), a j)) :=
    hsum.hasSum.tendsto_sum_nat.comp (tendsto_sub_atTop_nat 1)
  have := hbd.sub hpart
  rw [zero_sub] at this
  refine this.congr (fun N => ?_)
  exact (hfin N).symm


open Finset Filter Topology

/-- T's Abel identity, whole: with c n = Σ_{j<n} α j and ‖c n‖ ≤ K(n+1), on Re s > 1,
Σ α n (n+1)^(-s) = s Σ c n (n+1)^(-(s+1)) + s Σ c n emD(n, s+1). -/
theorem RM10_T_abel_identity (α : ℕ → ℂ) (K : ℝ) (s : ℂ) (hs : 1 < s.re)
    (hK : ∀ n : ℕ, ‖∑ j ∈ range n, α j‖ ≤ K * ((n:ℝ) + 1))
    (hα : Summable (fun n : ℕ => α n * ((n + 1 : ℕ) : ℂ) ^ (-s))) :
    ∑' n : ℕ, α n * ((n + 1 : ℕ) : ℂ) ^ (-s)
      = s * ∑' n : ℕ, (∑ j ∈ range n, α j) * ((n + 1 : ℕ) : ℂ) ^ (-(s + 1))
        + s * ∑' n : ℕ, (∑ j ∈ range n, α j) * EM.emD (n:ℝ) (s + 1) := by
  set c : ℕ → ℂ := fun n => ∑ j ∈ range n, α j with hcdef
  have hc0 : c 0 = 0 := by simp [hcdef]
  have hs0 : s ≠ 0 := by intro e; rw [e] at hs; simp at hs; linarith
  have hK0 : 0 ≤ K := by have h := hK 0; simp at h; exact h
  have hterm : ∀ n : ℕ, 1 ≤ n → ((n:ℕ):ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)
      = s * (((n + 1 : ℕ) : ℂ) ^ (-(s + 1)) + EM.emD (n:ℝ) (s + 1)) := by
    intro n hn
    unfold EM.emD
    have h1 : (1:ℂ) - (s + 1) = -s := by ring
    have h2 : s + 1 - 1 = s := by ring
    rw [h1, h2]
    push_cast
    field_simp
    try ring
  have hD : Summable (fun n : ℕ => c n * ((n + 1 : ℕ) : ℂ) ^ (-(s + 1))) := by
    have hg : Summable (fun n : ℕ => K * (((n + 1 : ℕ) : ℝ) ^ (-s.re))) := by
      apply Summable.mul_left
      exact (summable_nat_add_iff 1).2 ((Real.summable_nat_rpow (p := -s.re)).2 (by linarith))
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hg)
    have hpos : (0:ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega : 0 < n + 1)]
    have hre : (-(s + 1)).re = -s.re - 1 := by simp; ring
    rw [hre]
    have hcn : ‖c n‖ ≤ K * ((n + 1 : ℕ) : ℝ) := by have := hK n; push_cast; exact this
    have hp : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by positivity
    have hadd := Real.rpow_add hpos 1 (-s.re - 1)
    rw [Real.rpow_one] at hadd
    calc ‖c n‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)
        ≤ (K * ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := mul_le_mul_of_nonneg_right hcn hp
      _ = K * (((n + 1 : ℕ) : ℝ) ^ ((1:ℝ) + (-s.re - 1))) := by rw [hadd]; ring
      _ = K * (((n + 1 : ℕ) : ℝ) ^ (-s.re)) := by congr 2; ring
  have hE : Summable (fun n : ℕ => c n * EM.emD (n:ℝ) (s + 1)) := by
    rw [← summable_nat_add_iff 1]
    have hg : Summable (fun n : ℕ => 2 * K * ‖s + 1‖ * (((n + 1 : ℕ) : ℝ) ^ (-(s.re + 1)))) := by
      apply Summable.mul_left
      exact (summable_nat_add_iff 1).2 ((Real.summable_nat_rpow (p := -(s.re + 1))).2 (by linarith))
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hg)
    set x : ℝ := ((n + 1 : ℕ) : ℝ) with hx
    have hx1 : (1:ℝ) ≤ x := by simp only [hx]; exact_mod_cast Nat.le_add_left 1 n
    have hxpos : 0 < x := by linarith
    have hre1 : (s + 1).re = s.re + 1 := by simp
    have hb := EM.emD_bound_pt x hxpos (s + 1) (by rw [hre1]; linarith)
      (by intro e; apply hs0; linear_combination e)
    rw [hre1] at hb
    have hcn : ‖c (n + 1)‖ ≤ K * (x + 1) := by have := hK (n + 1); simp only [hx]; push_cast at this ⊢; exact this
    have hcn2 : ‖c (n + 1)‖ ≤ 2 * K * x := by nlinarith
    have hp : 0 ≤ x ^ (-(s.re + 1 + 1)) := by positivity
    have hadd := Real.rpow_add hxpos 1 (-(s.re + 1 + 1))
    rw [Real.rpow_one] at hadd
    rw [norm_mul]
    calc ‖c (n + 1)‖ * ‖EM.emD x (s + 1)‖
        ≤ (2 * K * x) * (‖s + 1‖ * x ^ (-(s.re + 1 + 1))) :=
          mul_le_mul hcn2 hb (norm_nonneg _) (by positivity)
      _ = 2 * K * ‖s + 1‖ * (x * x ^ (-(s.re + 1 + 1))) := by ring
      _ = 2 * K * ‖s + 1‖ * x ^ (-(s.re + 1)) := by rw [← hadd]; congr 2; ring
  set wt : ℕ → ℂ := fun i => ((i + 1 : ℕ) : ℂ) ^ (-s) with hwt
  have hrw : ∀ i : ℕ, (wt (i + 1) - wt i) * ∑ j ∈ range (i + 1), α j
      = -(s * (c (i + 1) * ((i + 1 + 1 : ℕ) : ℂ) ^ (-(s + 1)) + c (i + 1) * EM.emD ((i + 1 : ℕ) : ℝ) (s + 1))) := by
    intro i
    have ht := hterm (i + 1) (by omega)
    simp only [hwt, hcdef]
    linear_combination (-(∑ j ∈ range (i + 1), α j)) * ht
  have hsum' : Summable (fun i : ℕ => (wt (i + 1) - wt i) * ∑ j ∈ range (i + 1), α j) :=
    ((((summable_nat_add_iff 1).2 hD).add ((summable_nat_add_iff 1).2 hE)).mul_left s).neg.congr
      (fun i => (hrw i).symm)
  have hbd : Tendsto (fun N : ℕ => wt (N - 1) * ∑ j ∈ range N, α j) atTop (𝓝 0) := by
    have hlim0 : Tendsto (fun N : ℕ => 2 * K * (N:ℝ) ^ (-(s.re - 1))) atTop (𝓝 0) := by
      have h := ((tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp
        tendsto_natCast_atTop_atTop).const_mul (2 * K)
      rw [mul_zero] at h
      exact h
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : N - 1 + 1 = N := Nat.sub_add_cancel hN
    have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
    simp only [hwt]
    rw [hN', norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
    have hre : (-s).re = -s.re := by simp
    rw [hre]
    have hc := hK N
    have hp : 0 ≤ (N:ℝ) ^ (-s.re) := by positivity
    have hadd := Real.rpow_add (by linarith : (0:ℝ) < N) 1 (-s.re)
    rw [Real.rpow_one] at hadd
    calc (N:ℝ) ^ (-s.re) * ‖∑ j ∈ range N, α j‖ ≤ (N:ℝ) ^ (-s.re) * (K * (2 * N)) :=
          mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left (by linarith) hK0)) hp
      _ = 2 * K * ((N:ℝ) * (N:ℝ) ^ (-s.re)) := by ring
      _ = 2 * K * (N:ℝ) ^ (-(s.re - 1)) := by rw [← hadd]; congr 2; ring
  have hlim := RM08_T_abel_limit α wt hbd hsum'
  have hlim2 : Tendsto (fun N : ℕ => ∑ i ∈ range N, wt i * α i) atTop
      (𝓝 (∑' n : ℕ, α n * ((n + 1 : ℕ) : ℂ) ^ (-s))) := by
    refine hα.hasSum.tendsto_sum_nat.congr (fun N => ?_)
    apply Finset.sum_congr rfl
    intro i _
    simp only [hwt]; ring
  rw [tendsto_nhds_unique hlim2 hlim, tsum_congr hrw, tsum_neg, neg_neg, tsum_mul_left,
    Summable.tsum_add ((summable_nat_add_iff 1).2 hD) ((summable_nat_add_iff 1).2 hE),
    hD.tsum_eq_zero_add, hE.tsum_eq_zero_add, hc0]
  simp only [zero_mul, zero_add]
  ring


/-- Landau's oscillation theorem T, core (0 ≤ θ < 1, C ≥ 0): a one-sided bound ψ(x) - x ≤ C x^θ forces
ζ to have no zeros with Re s > θ. -/
theorem RM10_T_core (θ C : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hC : 0 ≤ C)
    (hψ : ∀ x : ℝ, 2 ≤ x →
      (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - x ≤ C * x ^ θ) :
    ∀ ρ : ℂ, θ < ρ.re → riemannZeta ρ ≠ 0 := by
  have hθ' : θ - 1 ≤ 0 := by linarith
  -- coefficients
  obtain ⟨αr, hαr⟩ : ∃ αr : ℕ → ℝ, αr = fun n => C * ((n + 1 : ℕ) : ℝ) ^ (θ - 1) + 1
      - (ArithmeticFunction.vonMangoldt (n + 1) : ℝ) := ⟨_, rfl⟩
  obtain ⟨cr, hcrdef⟩ : ∃ cr : ℕ → ℝ, cr = fun n => ∑ j ∈ Finset.range n, αr j := ⟨_, rfl⟩
  obtain ⟨α, hαdef⟩ : ∃ α : ℕ → ℂ, α = fun n => ((αr n : ℝ) : ℂ) := ⟨_, rfl⟩
  have hcr0 : cr 0 = 0 := by simp [hcrdef]
  have hΛsum : ∀ n : ℕ, ∑ j ∈ Finset.range n, (ArithmeticFunction.vonMangoldt (j + 1) : ℝ)
      = ∑ m ∈ Finset.range (n + 1), (ArithmeticFunction.vonMangoldt m : ℝ) := by
    intro n; rw [Finset.sum_range_succ']; simp
  have hcr : ∀ n : ℕ, cr n = C * ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) ^ (θ - 1) + n
      - ∑ m ∈ Finset.range (n + 1), (ArithmeticFunction.vonMangoldt m : ℝ) := by
    intro n
    simp only [hcrdef, hαr]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hΛsum n]
    simp
  have hψnn : ∀ n : ℕ, 0 ≤ ∑ m ∈ Finset.range (n + 1), (ArithmeticFunction.vonMangoldt m : ℝ) :=
    fun n => Finset.sum_nonneg (fun m _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hpowle : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (θ - 1) ≤ 1 := fun j =>
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.le_add_left 1 j) hθ'
  have hsumlow : ∀ n : ℕ, 1 ≤ n → (n:ℝ) ^ θ ≤ ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) ^ (θ - 1) := by
    intro n hn
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn
    calc (n:ℝ) ^ θ = ∑ j ∈ Finset.range n, (n:ℝ) ^ (θ - 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.rpow_sub_one hnpos.ne']
          field_simp
      _ ≤ ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) ^ (θ - 1) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' : j + 1 ≤ n := Finset.mem_range.1 hj
          exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hj') hθ'
  have hcr_nn : ∀ n : ℕ, 0 ≤ cr n := by
    intro n
    rcases n with _ | _ | n
    · simp [hcr0]
    · rw [hcr]; simp [Finset.sum_range_succ]; positivity
    · have hn2 : (2:ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
      have h := hψ ((n + 2 : ℕ) : ℝ) hn2
      rw [Nat.floor_natCast] at h
      have hl := hsumlow (n + 2) (by omega)
      rw [hcr]
      have : C * ((n + 2 : ℕ) : ℝ) ^ θ ≤ C * ∑ j ∈ Finset.range (n + 2), ((j + 1 : ℕ) : ℝ) ^ (θ - 1) :=
        mul_le_mul_of_nonneg_left hl hC
      push_cast at h this ⊢
      linarith
  have hcr_le : ∀ n : ℕ, cr n ≤ (C + 1) * (n:ℝ) := by
    intro n
    rw [hcr]
    have hs : ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) ^ (θ - 1) ≤ n := by
      calc ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) ^ (θ - 1) ≤ ∑ j ∈ Finset.range n, (1:ℝ) :=
            Finset.sum_le_sum (fun j _ => hpowle j)
        _ = n := by simp
    have := mul_le_mul_of_nonneg_left hs hC
    have := hψnn n
    nlinarith
  have hc_cast : ∀ n : ℕ, ∑ j ∈ Finset.range n, α j = ((cr n : ℝ) : ℂ) := by
    intro n; simp [hαdef, hcrdef]
  have hK : ∀ n : ℕ, ‖∑ j ∈ Finset.range n, α j‖ ≤ (C + 1) * ((n:ℝ) + 1) := by
    intro n
    rw [hc_cast, Complex.norm_real, Real.norm_of_nonneg (hcr_nn n)]
    have := hcr_le n
    nlinarith
  have hαexp : ∀ n : ℕ, α n = (C:ℂ) * ((n + 1 : ℕ) : ℂ) ^ ((θ:ℂ) - 1) + 1
      - ((ArithmeticFunction.vonMangoldt (n + 1) : ℝ) : ℂ) := by
    intro n
    simp only [hαdef, hαr]
    rw [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_cpow (by positivity), Complex.ofReal_one]
    push_cast
    try ring
  -- Dirichlet series pieces on Re w > 1
  have hnorm1 : ∀ (n : ℕ) (w : ℂ), ‖((n + 1 : ℕ) : ℂ) ^ (-w)‖ = ((n + 1 : ℕ) : ℝ) ^ (-w.re) := by
    intro n w
    rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < n + 1)]
    simp
  have hP1 : ∀ w : ℂ, 1 < w.re → HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-w)) (riemannZeta w) := by
    intro w hw
    have hs : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-w)) := by
      refine Summable.of_norm ?_
      simp_rw [hnorm1]
      exact (summable_nat_add_iff 1).2 ((Real.summable_nat_rpow (p := -w.re)).2 (by linarith))
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hw]
    convert hs.hasSum using 1
    apply tsum_congr
    intro n
    simp [Complex.cpow_neg]
  have hP2 : ∀ w : ℂ, 1 < w.re → HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ ((θ:ℂ) - 1) * ((n + 1 : ℕ) : ℂ) ^ (-w))
      (riemannZeta (w + 1 - θ)) := by
    intro w hw
    have h := hP1 (w + 1 - θ) (by simp; linarith)
    convert h using 1
    funext n
    have hx : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [← Complex.cpow_add _ _ hx]
    congr 1
    ring
  have hP3 : ∀ w : ℂ, 1 < w.re → HasSum (fun n : ℕ => ((ArithmeticFunction.vonMangoldt (n + 1) : ℝ) : ℂ)
      * ((n + 1 : ℕ) : ℂ) ^ (-w)) (-deriv riemannZeta w / riemannZeta w) := by
    intro w hw
    have hL : HasSum (LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) w)
        (LSeries (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) w) :=
      (ArithmeticFunction.LSeriesSummable_vonMangoldt hw).hasSum
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hw] at hL
    have hL1 := (hasSum_nat_add_iff' 1).2 hL
    rw [Finset.sum_range_one, LSeries.term_zero, sub_zero] at hL1
    convert hL1 using 1
    funext n
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), Complex.cpow_neg, div_eq_mul_inv]
  have hS : ∀ w : ℂ, 1 < w.re → HasSum (fun n : ℕ => α n * ((n + 1 : ℕ) : ℂ) ^ (-w))
      ((C:ℂ) * riemannZeta (w + 1 - θ) + riemannZeta w - (-deriv riemannZeta w / riemannZeta w)) := by
    intro w hw
    have h := (((hP2 w hw).mul_left (C:ℂ)).add (hP1 w hw)).sub (hP3 w hw)
    convert h using 1
    funext n
    rw [hαexp n]
    ring
  -- zeta + zeta'/zeta through gz
  have zl : ∀ w : ℂ, w ≠ 1 → riemannZeta w ≠ 0 →
      riemannZeta w + deriv riemannZeta w / riemannZeta w = dslope gz 1 w + deriv gz w / gz w := by
    intro w hw hz
    have h := gz_logderiv hw hz
    have hg : deriv gz w / gz w = deriv riemannZeta w / riemannZeta w + 1 / (w - 1) := by
      linear_combination (-1:ℂ) * h
    have h1 : w - 1 ≠ 0 := sub_ne_zero.2 hw
    rw [hg, dslope_of_ne _ hw, slope_def_field, gz_one, gz_of_ne hw]
    field_simp
    ring
  -- the remainder function
  obtain ⟨ER, hERdef⟩ : ∃ ER : ℂ → ℂ,
      ER = fun w => ∑' k : ℕ, ((cr (k + 1) : ℝ) : ℂ) * EM.emD ((k:ℝ) + 1) (w + 1) := ⟨_, rfl⟩
  have hER : DifferentiableOn ℂ ER {w : ℂ | 0 < w.re} := by
    rw [hERdef]
    refine EM.RM10_T_remainder (fun k => cr (k + 1)) (2 * (C + 1)) (fun k => hcr_nn (k + 1)) (fun k => ?_)
    have := hcr_le (k + 1)
    push_cast at this
    nlinarith
  have shift : ∀ f : ℕ → ℂ, f 0 = 0 → ∑' n, f n = ∑' n, f (n + 1) := by
    intro f hf0
    by_cases h : Summable (fun n => f (n + 1))
    · rw [tsum_eq_zero_add' h, hf0, zero_add]
    · rw [tsum_eq_zero_of_not_summable h,
        tsum_eq_zero_of_not_summable (fun h' => h ((summable_nat_add_iff 1).2 h'))]
  -- Φ
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℂ → ℂ, Φ = fun s => ((C:ℂ) * riemannZeta (s - θ) + dslope gz 1 (s - 1)
      + deriv gz (s - 1) / gz (s - 1)) / (s - 1) - ER (s - 1) := ⟨_, rfl⟩
  have hDsum : ∀ s : ℂ, 2 < s.re → Summable (fun n : ℕ => ((cr n : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
    intro s hs
    have hg : Summable (fun n : ℕ => (C + 1) * ((n + 1 : ℕ) : ℝ) ^ (-(s.re - 1))) :=
      ((summable_nat_add_iff 1).2 ((Real.summable_nat_rpow (p := -(s.re - 1))).2 (by linarith))).mul_left _
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hg)
    have hpos : (0:ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcr_nn n), hnorm1]
    have hc := hcr_le n
    have hc' : cr n ≤ (C + 1) * ((n + 1 : ℕ) : ℝ) := by push_cast; nlinarith
    have hp : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ (-s.re) := by positivity
    have hadd := Real.rpow_add hpos 1 (-s.re)
    rw [Real.rpow_one] at hadd
    calc cr n * ((n + 1 : ℕ) : ℝ) ^ (-s.re) ≤ (C + 1) * ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right hc' hp
      _ = (C + 1) * ((n + 1 : ℕ) : ℝ) ^ ((1:ℝ) + -s.re) := by rw [hadd]; ring
      _ = (C + 1) * ((n + 1 : ℕ) : ℝ) ^ (-(s.re - 1)) := by congr 2; ring
  -- the identity on Re s > 3
  have hagree : ∀ s : ℂ, 3 < s.re →
      HasSum (fun n : ℕ => ((cr n : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)) (Φ s) := by
    intro s hs
    have hw : 1 < (s - 1).re := by simp; linarith
    have hs1 : s - 1 ≠ 0 := by intro e; rw [e] at hw; norm_num at hw
    have hne1 : s - 1 ≠ 1 := by intro e; rw [e] at hw; norm_num at hw
    have hz : riemannZeta (s - 1) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hw
    have hab := RM10_T_abel_identity α (C + 1) (s - 1) hw hK (hS (s - 1) hw).summable
    rw [(hS (s - 1) hw).tsum_eq] at hab
    simp only [hc_cast, sub_add_cancel] at hab
    have hEeq : ∑' n : ℕ, ((cr n : ℝ) : ℂ) * EM.emD (n:ℝ) s = ER (s - 1) := by
      rw [hERdef]
      simp only [sub_add_cancel]
      rw [shift _ (by simp [hcr0])]
      apply tsum_congr
      intro k
      push_cast
      rfl
    rw [hEeq] at hab
    have hV : (C:ℂ) * riemannZeta (s - θ) + riemannZeta (s - 1)
        - (-deriv riemannZeta (s - 1) / riemannZeta (s - 1))
        = (C:ℂ) * riemannZeta (s - θ) + dslope gz 1 (s - 1) + deriv gz (s - 1) / gz (s - 1) := by
      have := zl (s - 1) hne1 hz
      linear_combination this
    have hsum := (hDsum s (by linarith)).hasSum
    convert hsum using 1
    rw [hΦdef]
    show _ = _
    rw [eq_comm, eq_sub_iff_add_eq, eq_div_iff hs1]
    linear_combination (-1:ℂ) * hab + hV
  -- Φ on thin strips
  have hgzd : ∀ z, DifferentiableAt ℂ gz z := fun z => gz_differentiable z
  have hdsl : ∀ z, DifferentiableAt ℂ (dslope gz 1) z := fun z =>
    (((differentiableOn_dslope Filter.univ_mem).2 gz_differentiable.differentiableOn) z
      (Set.mem_univ z)).differentiableAt Filter.univ_mem
  have hdgz : ∀ z, DifferentiableAt ℂ (deriv gz) z := fun z =>
    (gz_differentiable.analyticAt z).deriv.differentiableAt
  have hreop : ∀ a : ℝ, IsOpen {w : ℂ | a < w.re} := fun a => isOpen_lt continuous_const Complex.continuous_re
  have hΦat : ∀ s : ℂ, 0 < (s - 1).re → gz (s - 1) ≠ 0 → s - (θ:ℂ) ≠ 1 → s - 1 ≠ 0 →
      DifferentiableAt ℂ Φ s := by
    intro s hre hg0 hzt hs1
    have h1 : DifferentiableAt ℂ (fun s : ℂ => s - 1) s := differentiableAt_id.sub_const 1
    have hz : DifferentiableAt ℂ (fun s : ℂ => riemannZeta (s - θ)) s :=
      (differentiableAt_riemannZeta hzt).comp s (differentiableAt_id.sub_const (θ:ℂ))
    have hq : DifferentiableAt ℂ (fun s : ℂ => dslope gz 1 (s - 1)) s := (hdsl (s - 1)).comp s h1
    have hd : DifferentiableAt ℂ (deriv gz ∘ fun s : ℂ => s - 1) s := (hdgz (s - 1)).comp s h1
    have hg : DifferentiableAt ℂ (fun s : ℂ => gz (s - 1)) s := (hgzd (s - 1)).comp s h1
    have hE : DifferentiableAt ℂ (fun s : ℂ => ER (s - 1)) s :=
      ((hER (s - 1) hre).differentiableAt ((hreop 0).mem_nhds hre)).comp s h1
    rw [hΦdef]
    exact ((((hz.const_mul (C:ℂ)).add hq).add (hd.div hg hg0)).div h1 hs1).sub hE
  have hgz_ne : ∀ w : ℂ, (w ≠ 1 → riemannZeta w ≠ 0) → gz w ≠ 0 := by
    intro w hw
    by_cases h1 : w = 1
    · rw [h1, gz_one]; exact one_ne_zero
    · rw [gz_of_ne h1]; exact mul_ne_zero (sub_ne_zero.2 h1) (hw h1)
  have hΦ : ∀ a : ℝ, θ + 1 < a → ∃ η > 0, DifferentiableOn ℂ Φ {s : ℂ | a - η < s.re ∧ |s.im| < η} := by
    intro a ha
    obtain ⟨η0, hη0, hstrip⟩ := RM10_zeta_strip (a - 1) (by linarith)
    refine ⟨min η0 ((a - 1 - θ) / 2), lt_min hη0 (by linarith), ?_⟩
    intro s hs
    obtain ⟨hsre, hsim⟩ := hs
    have hm1 := min_le_left η0 ((a - 1 - θ) / 2)
    have hm2 := min_le_right η0 ((a - 1 - θ) / 2)
    have hre1 : (s - 1).re = s.re - 1 := by simp
    have him1 : (s - 1).im = s.im := by simp
    have hwre : θ < (s - 1).re := by rw [hre1]; linarith
    refine (hΦat s (by linarith) (hgz_ne (s - 1) (fun h => hstrip (s - 1) (by rw [hre1]; linarith)
      (by rw [him1]; linarith) h)) ?_ ?_).differentiableWithinAt
    · intro e
      have : (s - (θ:ℂ)).re = 1 := by rw [e]; simp
      simp at this; linarith
    · intro e
      rw [e] at hwre; simp at hwre; linarith
  -- Landau's abscissa theorem
  have h3 : Summable (fun n : ℕ => cr n * ((n + 1 : ℕ) : ℝ) ^ (-(3:ℝ))) := by
    have h := (hDsum (3:ℂ) (by norm_num)).norm
    refine h.congr (fun n => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcr_nn n), hnorm1]
    simp
  have hconv := RM10_landau_abscissa cr hcr_nn (θ + 1) 3 (by linarith) h3 Φ hΦ hagree
  -- the Dirichlet series is analytic on Re s > θ + 1
  have hnormD : ∀ (n : ℕ) (s : ℂ), ‖((cr n : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)‖
      = cr n * ((n + 1 : ℕ) : ℝ) ^ (-s.re) := by
    intro n s
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcr_nn n), hnorm1]
  obtain ⟨Dz, hDzdef⟩ : ∃ Dz : ℂ → ℂ,
      Dz = fun s => ∑' n : ℕ, ((cr n : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s) := ⟨_, rfl⟩
  have hDd : DifferentiableOn ℂ Dz {s : ℂ | θ + 1 < s.re} := by
    intro z hz
    have hz' : θ + 1 < z.re := hz
    have hU : IsOpen {s : ℂ | (θ + 1 + z.re) / 2 < s.re} := hreop _
    have hzU : z ∈ {s : ℂ | (θ + 1 + z.re) / 2 < s.re} := by show (θ + 1 + z.re) / 2 < z.re; linarith
    have hone : ∀ n : ℕ, (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := fun n => by exact_mod_cast Nat.le_add_left 1 n
    have hd : DifferentiableOn ℂ Dz {s : ℂ | (θ + 1 + z.re) / 2 < s.re} := by
      rw [hDzdef]
      apply Complex.differentiableOn_tsum_of_summable_norm (hconv ((θ + 1 + z.re) / 2) (by linarith))
      · intro n s _
        apply DifferentiableAt.differentiableWithinAt
        apply DifferentiableAt.const_mul
        exact (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast (Nat.succ_pos n).ne'))
      · exact hU
      · intro n s hs
        have hs' : (θ + 1 + z.re) / 2 < s.re := hs
        rw [hnormD]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hone n) (by linarith)) (hcr_nn n)
    exact ((hd z hzU).differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt
  -- K and the ODE gz' = K gz on Re w > θ
  obtain ⟨Kf, hKdef⟩ : ∃ Kf : ℂ → ℂ, Kf = fun w => w * Dz (w + 1) + w * ER w
      - (C:ℂ) * riemannZeta (w + 1 - θ) - dslope gz 1 w := ⟨_, rfl⟩
  have hKd : ∀ w : ℂ, θ < w.re → DifferentiableAt ℂ Kf w := by
    intro w hw
    have hw1 : θ + 1 < (w + 1).re := by simp; linarith
    have hDa : DifferentiableAt ℂ (fun w : ℂ => Dz (w + 1)) w :=
      ((hDd (w + 1) hw1).differentiableAt ((hreop _).mem_nhds hw1)).comp w (differentiableAt_id.add_const 1)
    have hw0 : 0 < w.re := by linarith
    have hEa : DifferentiableAt ℂ ER w := (hER w hw0).differentiableAt ((hreop 0).mem_nhds hw0)
    have hzt : w + 1 - (θ:ℂ) ≠ 1 := by
      intro e
      have : (w + 1 - (θ:ℂ)).re = 1 := by rw [e]; simp
      simp at this; linarith
    have hza : DifferentiableAt ℂ (fun w : ℂ => riemannZeta (w + 1 - θ)) w :=
      (differentiableAt_riemannZeta hzt).comp w ((differentiableAt_id.add_const 1).sub_const (θ:ℂ))
    rw [hKdef]
    exact (((differentiableAt_id.mul hDa).add (differentiableAt_id.mul hEa)).sub
      (hza.const_mul (C:ℂ))).sub (hdsl w)
  have hUo : IsOpen {w : ℂ | θ < w.re} := hreop θ
  have hUc : IsPreconnected {w : ℂ | θ < w.re} := (convex_halfSpace_re_gt θ).isPreconnected
  have hA1 : AnalyticOnNhd ℂ (deriv gz) {w : ℂ | θ < w.re} := fun z _ =>
    (gz_differentiable.analyticAt z).deriv
  have hA2 : AnalyticOnNhd ℂ (fun w => Kf w * gz w) {w : ℂ | θ < w.re} := by
    apply DifferentiableOn.analyticOnNhd _ hUo
    intro w hw
    exact ((hKd w hw).mul (hgzd w)).differentiableWithinAt
  have h3U : ((3:ℝ) : ℂ) ∈ {w : ℂ | θ < w.re} := by show θ < ((3:ℝ):ℂ).re; simp; linarith
  have hev : deriv gz =ᶠ[𝓝 ((3:ℝ) : ℂ)] fun w => Kf w * gz w := by
    filter_upwards [(hreop 2).mem_nhds (by norm_num : (2:ℝ) < ((3:ℝ):ℂ).re)] with w hw
    have hw' : 2 < w.re := hw
    have hw1 : w ≠ 1 := by intro e; rw [e] at hw'; norm_num at hw'
    have hw0 : w ≠ 0 := by intro e; rw [e] at hw'; norm_num at hw'
    have hzw : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by linarith)
    have hg0 : gz w ≠ 0 := hgz_ne w (fun _ => hzw)
    have hD : Dz (w + 1) = Φ (w + 1) := by
      rw [hDzdef]
      exact (hagree (w + 1) (by simp; linarith)).tsum_eq
    rw [hKdef]
    show deriv gz w = (w * Dz (w + 1) + w * ER w - (C:ℂ) * riemannZeta (w + 1 - θ) - dslope gz 1 w) * gz w
    rw [hD, hΦdef]
    simp only [add_sub_cancel_right]
    field_simp
    ring
  have hode := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hA1 hA2 hUc h3U hev
  -- the end: no zero right of θ
  intro ρ hρ hzero
  by_cases hρ1 : 1 ≤ ρ.re
  · exact riemannZeta_ne_zero_of_one_le_re hρ1 hzero
  push_neg at hρ1
  have hρne : ρ ≠ 1 := by intro e; rw [e] at hρ1; simp at hρ1
  have hgρ : gz ρ = 0 := by rw [gz_of_ne hρne, hzero, mul_zero]
  have hnz : ¬ ∀ᶠ z in 𝓝 ρ, gz z = 0 := by
    intro h
    have hall := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun z _ => gz_differentiable.analyticAt z) isPreconnected_univ (Set.mem_univ ρ) h
    have h2 := hall (Set.mem_univ (2:ℂ))
    simp only [Pi.zero_apply] at h2
    rw [gz_of_ne (by norm_num)] at h2
    have hz2 : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
    exact mul_ne_zero (by norm_num) hz2 h2
  have hodeρ : ∀ᶠ z in 𝓝 ρ, deriv gz z = Kf z * gz z := by
    filter_upwards [hUo.mem_nhds hρ] with z hz
    exact hode hz
  exact RM10b_no_zero_of_ode gz Kf ρ (gz_differentiable.analyticAt ρ)
    (hKd ρ hρ).continuousAt hnz hodeρ hgρ



set_option maxHeartbeats 400000

/-- T's reduction, whole: the one-sided psi bound at (θ, C) implies it at (max θ 0, max C 0). With Hardy's theorem
this removes every θ < 1/2 case, so the core of Landau's oscillation theorem only ever sees θ ≥ 0. -/
theorem RM07_T_reduction (θ C : ℝ)
    (hψ : ∀ x : ℝ, 2 ≤ x →
      (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - x ≤ C * x ^ θ) :
    ∀ x : ℝ, 2 ≤ x →
      (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - x
        ≤ max C 0 * x ^ (max θ 0) := by
  intro x hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hpos : (0 : ℝ) < x := by linarith
  have h1 : C * x ^ θ ≤ max C 0 * x ^ θ :=
    mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hpos.le θ)
  have h2 : max C 0 * x ^ θ ≤ max C 0 * x ^ (max θ 0) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left θ 0)) (le_max_right C 0)
  linarith [hψ x hx]


/-- LANDAU'S OSCILLATION THEOREM T, whole: for any θ < 1, a one-sided bound ψ(x) - x ≤ C x^θ (x ≥ 2) forces
ζ to have no zeros with Re s > θ. (θ < 1/2 is vacuous: Hardy's zeros on the critical line contradict the bound.) -/
theorem RM10j_landau_T (θ C : ℝ) (hθ1 : θ < 1)
    (hψ : ∀ x : ℝ, 2 ≤ x →
      (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - x ≤ C * x ^ θ) :
    ∀ ρ : ℂ, θ < ρ.re → riemannZeta ρ ≠ 0 := by
  have hred := RM07_T_reduction θ C hψ
  have hcore := RM10_T_core (max θ 0) (max C 0) (le_max_right _ _) (max_lt hθ1 one_pos) (le_max_right _ _) hred
  by_cases hθh : 1 / 2 ≤ θ
  · have hm : max θ 0 = θ := max_eq_left (by linarith)
    rw [hm] at hcore
    exact hcore
  · push_neg at hθh
    exfalso
    obtain ⟨t, ht⟩ := hy_full_shot_5.nonempty
    have hre : (1 / 2 + (t:ℂ) * Complex.I).re = 1 / 2 := by simp
    exact hcore (1 / 2 + (t:ℂ) * Complex.I) (by rw [hre]; exact max_lt hθh (by norm_num)) ht

set_option maxHeartbeats 4000000

/-- Landau's oscillation theorem T, core (0 ≤ θ < 1, C ≥ 0): a one-sided bound ψ(x) - x ≤ C x^θ forces
ζ to have no zeros with Re s > θ. -/
theorem RM11_T_core_minus (θ C : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hC1 : 1 ≤ C)
    (hψ : ∀ x : ℝ, 2 ≤ x →
      x - (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) ≤ C * x ^ θ) :
    ∀ ρ : ℂ, θ < ρ.re → riemannZeta ρ ≠ 0 := by
  have hθ' : θ - 1 ≤ 0 := by linarith
  have hC : 0 ≤ C := by linarith
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = C + Real.log 4 + 4 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hKdef]; linarith
  have hψup : ∀ n : ℕ, ∑ m ∈ Finset.range (n + 1), (ArithmeticFunction.vonMangoldt m : ℝ) ≤ (Real.log 4 + 4) * n := by
    intro n
    have h := Chebyshev.psi_le_const_mul_self (x := (n:ℝ)) (by positivity)
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast] at h
    have hI : Finset.Icc 0 n = Finset.range (n + 1) := by ext m; simp [Nat.lt_succ_iff]
    rw [hI] at h
    exact h
  -- coefficients
  obtain ⟨αr, hαr⟩ : ∃ αr : ℕ → ℝ, αr = fun n => C * ((n + 1 : ℕ) : ℝ) ^ (θ - 1) - 1
      + (ArithmeticFunction.vonMangoldt (n + 1) : ℝ) := ⟨_, rfl⟩
  obtain ⟨cr, hcrdef⟩ : ∃ cr : ℕ → ℝ, cr = fun n => ∑ j ∈ Finset.range n, αr j := ⟨_, rfl⟩
  obtain ⟨α, hαdef⟩ : ∃ α : ℕ → ℂ, α = fun n => ((αr n : ℝ) : ℂ) := ⟨_, rfl⟩
  have hcr0 : cr 0 = 0 := by simp [hcrdef]
  have hΛsum : ∀ n : ℕ, ∑ j ∈ Finset.range n, (ArithmeticFunction.vonMangoldt (j + 1) : ℝ)
      = ∑ m ∈ Finset.range (n + 1), (ArithmeticFunction.vonMangoldt m : ℝ) := by
    intro n; rw [Finset.sum_range_succ']; simp
  have hcr : ∀ n : ℕ, cr n = C * ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) ^ (θ - 1) - n
      + ∑ m ∈ Finset.range (n + 1), (ArithmeticFunction.vonMangoldt m : ℝ) := by
    intro n
    simp only [hcrdef, hαr]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hΛsum n]
    simp
  have hψnn : ∀ n : ℕ, 0 ≤ ∑ m ∈ Finset.range (n + 1), (ArithmeticFunction.vonMangoldt m : ℝ) :=
    fun n => Finset.sum_nonneg (fun m _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hpowle : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (θ - 1) ≤ 1 := fun j =>
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.le_add_left 1 j) hθ'
  have hsumlow : ∀ n : ℕ, 1 ≤ n → (n:ℝ) ^ θ ≤ ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) ^ (θ - 1) := by
    intro n hn
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn
    calc (n:ℝ) ^ θ = ∑ j ∈ Finset.range n, (n:ℝ) ^ (θ - 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.rpow_sub_one hnpos.ne']
          field_simp
      _ ≤ ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) ^ (θ - 1) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' : j + 1 ≤ n := Finset.mem_range.1 hj
          exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hj') hθ'
  have hcr_nn : ∀ n : ℕ, 0 ≤ cr n := by
    intro n
    rcases n with _ | _ | n
    · simp [hcr0]
    · rw [hcr]; norm_num [Finset.sum_range_succ, ArithmeticFunction.vonMangoldt_apply_one]; linarith
    · have hn2 : (2:ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
      have h := hψ ((n + 2 : ℕ) : ℝ) hn2
      rw [Nat.floor_natCast] at h
      have hl := hsumlow (n + 2) (by omega)
      rw [hcr]
      have : C * ((n + 2 : ℕ) : ℝ) ^ θ ≤ C * ∑ j ∈ Finset.range (n + 2), ((j + 1 : ℕ) : ℝ) ^ (θ - 1) :=
        mul_le_mul_of_nonneg_left hl hC
      push_cast at h this ⊢
      linarith
  have hcr_le : ∀ n : ℕ, cr n ≤ K * (n:ℝ) := by
    intro n
    rw [hcr]
    have hs : ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) ^ (θ - 1) ≤ n := by
      calc ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) ^ (θ - 1) ≤ ∑ j ∈ Finset.range n, (1:ℝ) :=
            Finset.sum_le_sum (fun j _ => hpowle j)
        _ = n := by simp
    have := mul_le_mul_of_nonneg_left hs hC
    have := hψup n
    rw [hKdef]
    nlinarith
  have hc_cast : ∀ n : ℕ, ∑ j ∈ Finset.range n, α j = ((cr n : ℝ) : ℂ) := by
    intro n; simp [hαdef, hcrdef]
  have hK : ∀ n : ℕ, ‖∑ j ∈ Finset.range n, α j‖ ≤ K * ((n:ℝ) + 1) := by
    intro n
    rw [hc_cast, Complex.norm_real, Real.norm_of_nonneg (hcr_nn n)]
    have := hcr_le n
    nlinarith
  have hαexp : ∀ n : ℕ, α n = (C:ℂ) * ((n + 1 : ℕ) : ℂ) ^ ((θ:ℂ) - 1) - 1
      + ((ArithmeticFunction.vonMangoldt (n + 1) : ℝ) : ℂ) := by
    intro n
    simp only [hαdef, hαr]
    rw [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_cpow (by positivity), Complex.ofReal_one]
    push_cast
    try ring
  -- Dirichlet series pieces on Re w > 1
  have hnorm1 : ∀ (n : ℕ) (w : ℂ), ‖((n + 1 : ℕ) : ℂ) ^ (-w)‖ = ((n + 1 : ℕ) : ℝ) ^ (-w.re) := by
    intro n w
    rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < n + 1)]
    simp
  have hP1 : ∀ w : ℂ, 1 < w.re → HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-w)) (riemannZeta w) := by
    intro w hw
    have hs : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-w)) := by
      refine Summable.of_norm ?_
      simp_rw [hnorm1]
      exact (summable_nat_add_iff 1).2 ((Real.summable_nat_rpow (p := -w.re)).2 (by linarith))
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hw]
    convert hs.hasSum using 1
    apply tsum_congr
    intro n
    simp [Complex.cpow_neg]
  have hP2 : ∀ w : ℂ, 1 < w.re → HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ ((θ:ℂ) - 1) * ((n + 1 : ℕ) : ℂ) ^ (-w))
      (riemannZeta (w + 1 - θ)) := by
    intro w hw
    have h := hP1 (w + 1 - θ) (by simp; linarith)
    convert h using 1
    funext n
    have hx : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [← Complex.cpow_add _ _ hx]
    congr 1
    ring
  have hP3 : ∀ w : ℂ, 1 < w.re → HasSum (fun n : ℕ => ((ArithmeticFunction.vonMangoldt (n + 1) : ℝ) : ℂ)
      * ((n + 1 : ℕ) : ℂ) ^ (-w)) (-deriv riemannZeta w / riemannZeta w) := by
    intro w hw
    have hL : HasSum (LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) w)
        (LSeries (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) w) :=
      (ArithmeticFunction.LSeriesSummable_vonMangoldt hw).hasSum
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hw] at hL
    have hL1 := (hasSum_nat_add_iff' 1).2 hL
    rw [Finset.sum_range_one, LSeries.term_zero, sub_zero] at hL1
    convert hL1 using 1
    funext n
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), Complex.cpow_neg, div_eq_mul_inv]
  have hS : ∀ w : ℂ, 1 < w.re → HasSum (fun n : ℕ => α n * ((n + 1 : ℕ) : ℂ) ^ (-w))
      ((C:ℂ) * riemannZeta (w + 1 - θ) - riemannZeta w + (-deriv riemannZeta w / riemannZeta w)) := by
    intro w hw
    have h := (((hP2 w hw).mul_left (C:ℂ)).sub (hP1 w hw)).add (hP3 w hw)
    convert h using 1
    funext n
    rw [hαexp n]
    ring
  -- zeta + zeta'/zeta through gz
  have zl : ∀ w : ℂ, w ≠ 1 → riemannZeta w ≠ 0 →
      riemannZeta w + deriv riemannZeta w / riemannZeta w = dslope gz 1 w + deriv gz w / gz w := by
    intro w hw hz
    have h := gz_logderiv hw hz
    have hg : deriv gz w / gz w = deriv riemannZeta w / riemannZeta w + 1 / (w - 1) := by
      linear_combination (-1:ℂ) * h
    have h1 : w - 1 ≠ 0 := sub_ne_zero.2 hw
    rw [hg, dslope_of_ne _ hw, slope_def_field, gz_one, gz_of_ne hw]
    field_simp
    ring
  -- the remainder function
  obtain ⟨ER, hERdef⟩ : ∃ ER : ℂ → ℂ,
      ER = fun w => ∑' k : ℕ, ((cr (k + 1) : ℝ) : ℂ) * EM.emD ((k:ℝ) + 1) (w + 1) := ⟨_, rfl⟩
  have hER : DifferentiableOn ℂ ER {w : ℂ | 0 < w.re} := by
    rw [hERdef]
    refine EM.RM10_T_remainder (fun k => cr (k + 1)) (2 * K) (fun k => hcr_nn (k + 1)) (fun k => ?_)
    have := hcr_le (k + 1)
    push_cast at this
    nlinarith
  have shift : ∀ f : ℕ → ℂ, f 0 = 0 → ∑' n, f n = ∑' n, f (n + 1) := by
    intro f hf0
    by_cases h : Summable (fun n => f (n + 1))
    · rw [tsum_eq_zero_add' h, hf0, zero_add]
    · rw [tsum_eq_zero_of_not_summable h,
        tsum_eq_zero_of_not_summable (fun h' => h ((summable_nat_add_iff 1).2 h'))]
  -- Φ
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℂ → ℂ, Φ = fun s => ((C:ℂ) * riemannZeta (s - θ) - dslope gz 1 (s - 1)
      - deriv gz (s - 1) / gz (s - 1)) / (s - 1) - ER (s - 1) := ⟨_, rfl⟩
  have hDsum : ∀ s : ℂ, 2 < s.re → Summable (fun n : ℕ => ((cr n : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
    intro s hs
    have hg : Summable (fun n : ℕ => K * ((n + 1 : ℕ) : ℝ) ^ (-(s.re - 1))) :=
      ((summable_nat_add_iff 1).2 ((Real.summable_nat_rpow (p := -(s.re - 1))).2 (by linarith))).mul_left _
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hg)
    have hpos : (0:ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcr_nn n), hnorm1]
    have hc := hcr_le n
    have hc' : cr n ≤ K * ((n + 1 : ℕ) : ℝ) := by push_cast; nlinarith
    have hp : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ (-s.re) := by positivity
    have hadd := Real.rpow_add hpos 1 (-s.re)
    rw [Real.rpow_one] at hadd
    calc cr n * ((n + 1 : ℕ) : ℝ) ^ (-s.re) ≤ K * ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right hc' hp
      _ = K * ((n + 1 : ℕ) : ℝ) ^ ((1:ℝ) + -s.re) := by rw [hadd]; ring
      _ = K * ((n + 1 : ℕ) : ℝ) ^ (-(s.re - 1)) := by congr 2; ring
  -- the identity on Re s > 3
  have hagree : ∀ s : ℂ, 3 < s.re →
      HasSum (fun n : ℕ => ((cr n : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)) (Φ s) := by
    intro s hs
    have hw : 1 < (s - 1).re := by simp; linarith
    have hs1 : s - 1 ≠ 0 := by intro e; rw [e] at hw; norm_num at hw
    have hne1 : s - 1 ≠ 1 := by intro e; rw [e] at hw; norm_num at hw
    have hz : riemannZeta (s - 1) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hw
    have hab := RM10_T_abel_identity α K (s - 1) hw hK (hS (s - 1) hw).summable
    rw [(hS (s - 1) hw).tsum_eq] at hab
    simp only [hc_cast, sub_add_cancel] at hab
    have hEeq : ∑' n : ℕ, ((cr n : ℝ) : ℂ) * EM.emD (n:ℝ) s = ER (s - 1) := by
      rw [hERdef]
      simp only [sub_add_cancel]
      rw [shift _ (by simp [hcr0])]
      apply tsum_congr
      intro k
      push_cast
      rfl
    rw [hEeq] at hab
    have hV : (C:ℂ) * riemannZeta (s - θ) - riemannZeta (s - 1)
        + (-deriv riemannZeta (s - 1) / riemannZeta (s - 1))
        = (C:ℂ) * riemannZeta (s - θ) - dslope gz 1 (s - 1) - deriv gz (s - 1) / gz (s - 1) := by
      have := zl (s - 1) hne1 hz
      linear_combination (-1:ℂ) * this
    have hsum := (hDsum s (by linarith)).hasSum
    convert hsum using 1
    rw [hΦdef]
    show _ = _
    rw [eq_comm, eq_sub_iff_add_eq, eq_div_iff hs1]
    linear_combination (-1:ℂ) * hab + hV
  -- Φ on thin strips
  have hgzd : ∀ z, DifferentiableAt ℂ gz z := fun z => gz_differentiable z
  have hdsl : ∀ z, DifferentiableAt ℂ (dslope gz 1) z := fun z =>
    (((differentiableOn_dslope Filter.univ_mem).2 gz_differentiable.differentiableOn) z
      (Set.mem_univ z)).differentiableAt Filter.univ_mem
  have hdgz : ∀ z, DifferentiableAt ℂ (deriv gz) z := fun z =>
    (gz_differentiable.analyticAt z).deriv.differentiableAt
  have hreop : ∀ a : ℝ, IsOpen {w : ℂ | a < w.re} := fun a => isOpen_lt continuous_const Complex.continuous_re
  have hΦat : ∀ s : ℂ, 0 < (s - 1).re → gz (s - 1) ≠ 0 → s - (θ:ℂ) ≠ 1 → s - 1 ≠ 0 →
      DifferentiableAt ℂ Φ s := by
    intro s hre hg0 hzt hs1
    have h1 : DifferentiableAt ℂ (fun s : ℂ => s - 1) s := differentiableAt_id.sub_const 1
    have hz : DifferentiableAt ℂ (fun s : ℂ => riemannZeta (s - θ)) s :=
      (differentiableAt_riemannZeta hzt).comp s (differentiableAt_id.sub_const (θ:ℂ))
    have hq : DifferentiableAt ℂ (fun s : ℂ => dslope gz 1 (s - 1)) s := (hdsl (s - 1)).comp s h1
    have hd : DifferentiableAt ℂ (deriv gz ∘ fun s : ℂ => s - 1) s := (hdgz (s - 1)).comp s h1
    have hg : DifferentiableAt ℂ (fun s : ℂ => gz (s - 1)) s := (hgzd (s - 1)).comp s h1
    have hE : DifferentiableAt ℂ (fun s : ℂ => ER (s - 1)) s :=
      ((hER (s - 1) hre).differentiableAt ((hreop 0).mem_nhds hre)).comp s h1
    rw [hΦdef]
    exact ((((hz.const_mul (C:ℂ)).sub hq).sub (hd.div hg hg0)).div h1 hs1).sub hE
  have hgz_ne : ∀ w : ℂ, (w ≠ 1 → riemannZeta w ≠ 0) → gz w ≠ 0 := by
    intro w hw
    by_cases h1 : w = 1
    · rw [h1, gz_one]; exact one_ne_zero
    · rw [gz_of_ne h1]; exact mul_ne_zero (sub_ne_zero.2 h1) (hw h1)
  have hΦ : ∀ a : ℝ, θ + 1 < a → ∃ η > 0, DifferentiableOn ℂ Φ {s : ℂ | a - η < s.re ∧ |s.im| < η} := by
    intro a ha
    obtain ⟨η0, hη0, hstrip⟩ := RM10_zeta_strip (a - 1) (by linarith)
    refine ⟨min η0 ((a - 1 - θ) / 2), lt_min hη0 (by linarith), ?_⟩
    intro s hs
    obtain ⟨hsre, hsim⟩ := hs
    have hm1 := min_le_left η0 ((a - 1 - θ) / 2)
    have hm2 := min_le_right η0 ((a - 1 - θ) / 2)
    have hre1 : (s - 1).re = s.re - 1 := by simp
    have him1 : (s - 1).im = s.im := by simp
    have hwre : θ < (s - 1).re := by rw [hre1]; linarith
    refine (hΦat s (by linarith) (hgz_ne (s - 1) (fun h => hstrip (s - 1) (by rw [hre1]; linarith)
      (by rw [him1]; linarith) h)) ?_ ?_).differentiableWithinAt
    · intro e
      have : (s - (θ:ℂ)).re = 1 := by rw [e]; simp
      simp at this; linarith
    · intro e
      rw [e] at hwre; simp at hwre; linarith
  -- Landau's abscissa theorem
  have h3 : Summable (fun n : ℕ => cr n * ((n + 1 : ℕ) : ℝ) ^ (-(3:ℝ))) := by
    have h := (hDsum (3:ℂ) (by norm_num)).norm
    refine h.congr (fun n => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcr_nn n), hnorm1]
    simp
  have hconv := RM10_landau_abscissa cr hcr_nn (θ + 1) 3 (by linarith) h3 Φ hΦ hagree
  -- the Dirichlet series is analytic on Re s > θ + 1
  have hnormD : ∀ (n : ℕ) (s : ℂ), ‖((cr n : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)‖
      = cr n * ((n + 1 : ℕ) : ℝ) ^ (-s.re) := by
    intro n s
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcr_nn n), hnorm1]
  obtain ⟨Dz, hDzdef⟩ : ∃ Dz : ℂ → ℂ,
      Dz = fun s => ∑' n : ℕ, ((cr n : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s) := ⟨_, rfl⟩
  have hDd : DifferentiableOn ℂ Dz {s : ℂ | θ + 1 < s.re} := by
    intro z hz
    have hz' : θ + 1 < z.re := hz
    have hU : IsOpen {s : ℂ | (θ + 1 + z.re) / 2 < s.re} := hreop _
    have hzU : z ∈ {s : ℂ | (θ + 1 + z.re) / 2 < s.re} := by show (θ + 1 + z.re) / 2 < z.re; linarith
    have hone : ∀ n : ℕ, (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := fun n => by exact_mod_cast Nat.le_add_left 1 n
    have hd : DifferentiableOn ℂ Dz {s : ℂ | (θ + 1 + z.re) / 2 < s.re} := by
      rw [hDzdef]
      apply Complex.differentiableOn_tsum_of_summable_norm (hconv ((θ + 1 + z.re) / 2) (by linarith))
      · intro n s _
        apply DifferentiableAt.differentiableWithinAt
        apply DifferentiableAt.const_mul
        exact (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast (Nat.succ_pos n).ne'))
      · exact hU
      · intro n s hs
        have hs' : (θ + 1 + z.re) / 2 < s.re := hs
        rw [hnormD]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hone n) (by linarith)) (hcr_nn n)
    exact ((hd z hzU).differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt
  -- K and the ODE gz' = K gz on Re w > θ
  obtain ⟨Kf, hKfdef⟩ : ∃ Kf : ℂ → ℂ, Kf = fun w => (C:ℂ) * riemannZeta (w + 1 - θ) - dslope gz 1 w
      - (w * Dz (w + 1) + w * ER w) := ⟨_, rfl⟩
  have hKd : ∀ w : ℂ, θ < w.re → DifferentiableAt ℂ Kf w := by
    intro w hw
    have hw1 : θ + 1 < (w + 1).re := by simp; linarith
    have hDa : DifferentiableAt ℂ (fun w : ℂ => Dz (w + 1)) w :=
      ((hDd (w + 1) hw1).differentiableAt ((hreop _).mem_nhds hw1)).comp w (differentiableAt_id.add_const 1)
    have hw0 : 0 < w.re := by linarith
    have hEa : DifferentiableAt ℂ ER w := (hER w hw0).differentiableAt ((hreop 0).mem_nhds hw0)
    have hzt : w + 1 - (θ:ℂ) ≠ 1 := by
      intro e
      have : (w + 1 - (θ:ℂ)).re = 1 := by rw [e]; simp
      simp at this; linarith
    have hza : DifferentiableAt ℂ (fun w : ℂ => riemannZeta (w + 1 - θ)) w :=
      (differentiableAt_riemannZeta hzt).comp w ((differentiableAt_id.add_const 1).sub_const (θ:ℂ))
    rw [hKfdef]
    exact ((hza.const_mul (C:ℂ)).sub (hdsl w)).sub
      ((differentiableAt_id.mul hDa).add (differentiableAt_id.mul hEa))
  have hUo : IsOpen {w : ℂ | θ < w.re} := hreop θ
  have hUc : IsPreconnected {w : ℂ | θ < w.re} := (convex_halfSpace_re_gt θ).isPreconnected
  have hA1 : AnalyticOnNhd ℂ (deriv gz) {w : ℂ | θ < w.re} := fun z _ =>
    (gz_differentiable.analyticAt z).deriv
  have hA2 : AnalyticOnNhd ℂ (fun w => Kf w * gz w) {w : ℂ | θ < w.re} := by
    apply DifferentiableOn.analyticOnNhd _ hUo
    intro w hw
    exact ((hKd w hw).mul (hgzd w)).differentiableWithinAt
  have h3U : ((3:ℝ) : ℂ) ∈ {w : ℂ | θ < w.re} := by show θ < ((3:ℝ):ℂ).re; simp; linarith
  have hev : deriv gz =ᶠ[𝓝 ((3:ℝ) : ℂ)] fun w => Kf w * gz w := by
    filter_upwards [(hreop 2).mem_nhds (by norm_num : (2:ℝ) < ((3:ℝ):ℂ).re)] with w hw
    have hw' : 2 < w.re := hw
    have hw1 : w ≠ 1 := by intro e; rw [e] at hw'; norm_num at hw'
    have hw0 : w ≠ 0 := by intro e; rw [e] at hw'; norm_num at hw'
    have hzw : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by linarith)
    have hg0 : gz w ≠ 0 := hgz_ne w (fun _ => hzw)
    have hD : Dz (w + 1) = Φ (w + 1) := by
      rw [hDzdef]
      exact (hagree (w + 1) (by simp; linarith)).tsum_eq
    rw [hKfdef]
    show deriv gz w = ((C:ℂ) * riemannZeta (w + 1 - θ) - dslope gz 1 w - (w * Dz (w + 1) + w * ER w)) * gz w
    rw [hD, hΦdef]
    simp only [add_sub_cancel_right]
    field_simp
    ring
  have hode := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hA1 hA2 hUc h3U hev
  -- the end: no zero right of θ
  intro ρ hρ hzero
  by_cases hρ1 : 1 ≤ ρ.re
  · exact riemannZeta_ne_zero_of_one_le_re hρ1 hzero
  push_neg at hρ1
  have hρne : ρ ≠ 1 := by intro e; rw [e] at hρ1; simp at hρ1
  have hgρ : gz ρ = 0 := by rw [gz_of_ne hρne, hzero, mul_zero]
  have hnz : ¬ ∀ᶠ z in 𝓝 ρ, gz z = 0 := by
    intro h
    have hall := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun z _ => gz_differentiable.analyticAt z) isPreconnected_univ (Set.mem_univ ρ) h
    have h2 := hall (Set.mem_univ (2:ℂ))
    simp only [Pi.zero_apply] at h2
    rw [gz_of_ne (by norm_num)] at h2
    have hz2 : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
    exact mul_ne_zero (by norm_num) hz2 h2
  have hodeρ : ∀ᶠ z in 𝓝 ρ, deriv gz z = Kf z * gz z := by
    filter_upwards [hUo.mem_nhds hρ] with z hz
    exact hode hz
  exact RM10b_no_zero_of_ode gz Kf ρ (gz_differentiable.analyticAt ρ)
    (hKd ρ hρ).continuousAt hnz hodeρ hgρ



/-- Ω₋ half of Ingham, whole: for every θ < 1/2 and every C, some x ≥ 2 has x - ψ(x) > C x^θ. -/
theorem RM11_psi_omega_minus (θ : ℝ) (hθ : θ < 1 / 2) (C : ℝ) :
    ∃ x : ℝ, 2 ≤ x ∧
      C * x ^ θ < x - (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) := by
  by_contra hcon
  push_neg at hcon
  have hred : ∀ x : ℝ, 2 ≤ x →
      x - (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) ≤ max C 1 * x ^ (max θ 0) := by
    intro x hx
    have h1 := hcon x hx
    have hx1 : (1:ℝ) ≤ x := by linarith
    have hp : x ^ θ ≤ x ^ (max θ 0) := Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left _ _)
    have hp0 : 0 ≤ x ^ θ := Real.rpow_nonneg (by linarith) _
    have hc1 : C * x ^ θ ≤ max C 1 * x ^ θ := mul_le_mul_of_nonneg_right (le_max_left _ _) hp0
    have hc2 : max C 1 * x ^ θ ≤ max C 1 * x ^ (max θ 0) :=
      mul_le_mul_of_nonneg_left hp (le_trans zero_le_one (le_max_right _ _))
    linarith
  have hT := RM11_T_core_minus (max θ 0) (max C 1) (le_max_right _ _) (max_lt (by linarith) one_pos)
    (le_max_right _ _) hred
  obtain ⟨t, ht⟩ := hy_full_shot_5.nonempty
  have hre : (1 / 2 + (t:ℂ) * Complex.I).re = 1 / 2 := by simp
  exact hT (1 / 2 + (t:ℂ) * Complex.I) (by rw [hre]; exact max_lt hθ (by norm_num)) ht

/-- INGHAM'S OMEGA THEOREM (Landau form), both signs, whole: for every θ < 1/2 and C, ψ(x) - x exceeds C x^θ
somewhere and falls below -C x^θ somewhere. -/
theorem RM11_ingham_omega_pm (θ : ℝ) (hθ : θ < 1 / 2) (C : ℝ) :
    (∃ x : ℝ, 2 ≤ x ∧
      C * x ^ θ < (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - x) ∧
    (∃ x : ℝ, 2 ≤ x ∧
      C * x ^ θ < x - (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ))) := by
  refine ⟨?_, RM11_psi_omega_minus θ hθ C⟩
  by_contra hcon
  push_neg at hcon
  have hT := RM10j_landau_T θ C (by linarith) hcon
  obtain ⟨t, ht⟩ := hy_full_shot_5.nonempty
  have hre : (1 / 2 + (t:ℂ) * Complex.I).re = 1 / 2 := by simp
  exact hT (1 / 2 + (t:ℂ) * Complex.I) (by rw [hre]; exact hθ) ht


/-- ψ written as the Chebyshev ψ, bounded by Chebyshev's (log 4 + 4) x. -/
theorem RM12_psi_le (x : ℝ) (hx : 0 ≤ x) :
    (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) ≤ (Real.log 4 + 4) * x := by
  have h := Chebyshev.psi_le_const_mul_self hx
  rw [Chebyshev.psi_eq_sum_Icc] at h
  have hI : Finset.Icc 0 ⌊x⌋₊ = Finset.range (⌊x⌋₊ + 1) := by ext m; simp [Nat.lt_succ_iff]
  rw [hI] at h
  exact h

theorem RM12_psi_nonneg (x : ℝ) :
    0 ≤ (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) :=
  Finset.sum_nonneg (fun m _ => ArithmeticFunction.vonMangoldt_nonneg)

/-- INGHAM'S OMEGA THEOREM, limsup form, both signs: for every θ < 1/2, every C and every threshold X,
ψ(x) - x exceeds C x^θ at some x ≥ X, and x - ψ(x) exceeds C x^θ at some x ≥ X. -/
theorem RM12_ingham_omega_pm_unbounded (θ : ℝ) (hθ : θ < 1 / 2) (C X : ℝ) :
    (∃ x : ℝ, X ≤ x ∧ 2 ≤ x ∧
      C * x ^ θ < (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - x) ∧
    (∃ x : ℝ, X ≤ x ∧ 2 ≤ x ∧
      C * x ^ θ < x - (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ))) := by
  set θ' := max θ 0 with hθ'
  have hθ'lt : θ' < 1 / 2 := max_lt hθ (by norm_num)
  set Y := max X 2 with hY
  have hY2 : (2:ℝ) ≤ Y := le_max_right _ _
  have hpow1 : ∀ x : ℝ, 1 ≤ x → 1 ≤ x ^ θ' := fun x hx => Real.one_le_rpow hx (le_max_right _ _)
  have hCle : ∀ x : ℝ, 1 ≤ x → C * x ^ θ ≤ max C 0 * x ^ θ' := by
    intro x hx
    have hp : x ^ θ ≤ x ^ θ' := Real.rpow_le_rpow_of_exponent_le hx (le_max_left _ _)
    have hp0 : 0 ≤ x ^ θ := Real.rpow_nonneg (by linarith) _
    calc C * x ^ θ ≤ max C 0 * x ^ θ := mul_le_mul_of_nonneg_right (le_max_left _ _) hp0
      _ ≤ max C 0 * x ^ θ' := mul_le_mul_of_nonneg_left hp (le_max_right _ _)
  have hcrit : ∀ C' : ℝ, θ' < 1 / 2 → (∀ ρ : ℂ, θ' < ρ.re → riemannZeta ρ ≠ 0) → False := by
    intro C' h hz
    obtain ⟨t, ht⟩ := hy_full_shot_5.nonempty
    have hre : (1 / 2 + (t:ℂ) * Complex.I).re = 1 / 2 := by simp
    exact hz (1 / 2 + (t:ℂ) * Complex.I) (by rw [hre]; exact h) ht
  constructor
  · by_contra hcon
    push_neg at hcon
    set B := max (max C 0) ((Real.log 4 + 4) * Y) with hB
    have hall : ∀ x : ℝ, 2 ≤ x →
        (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - x ≤ B * x ^ θ' := by
      intro x hx
      have hx1 : (1:ℝ) ≤ x := by linarith
      have hp := hpow1 x hx1
      by_cases hxY : Y ≤ x
      · have h1 := hcon x (le_trans (le_max_left _ _) hxY) hx
        have h2 := hCle x hx1
        have h3 : max C 0 * x ^ θ' ≤ B * x ^ θ' :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
        linarith
      · push_neg at hxY
        have hps := RM12_psi_le x (by linarith)
        have hB0 : (Real.log 4 + 4) * Y ≤ B := le_max_right _ _
        have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        have h1 : (Real.log 4 + 4) * x ≤ (Real.log 4 + 4) * Y :=
          mul_le_mul_of_nonneg_left hxY.le (by linarith)
        have hB1 : 0 ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
        have h2 : B ≤ B * x ^ θ' := by nlinarith
        linarith
    have hT := RM10j_landau_T θ' B (by linarith) hall
    exact hcrit B hθ'lt hT
  · by_contra hcon
    push_neg at hcon
    set B := max (max C 1) Y with hB
    have hall : ∀ x : ℝ, 2 ≤ x →
        x - (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) ≤ B * x ^ θ' := by
      intro x hx
      have hx1 : (1:ℝ) ≤ x := by linarith
      have hp := hpow1 x hx1
      have hψ0 := RM12_psi_nonneg x
      have hB1 : 1 ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
      by_cases hxY : Y ≤ x
      · have h1 := hcon x (le_trans (le_max_left _ _) hxY) hx
        have h2 := hCle x hx1
        have h3 : max C 0 * x ^ θ' ≤ B * x ^ θ' := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact le_trans (max_le_max (le_refl C) zero_le_one) (le_max_left _ _)
        linarith
      · push_neg at hxY
        have hYB : Y ≤ B := le_max_right _ _
        have h2 : B ≤ B * x ^ θ' := by nlinarith
        linarith
    have hT := RM11_T_core_minus θ' B (le_max_right _ _) (by linarith)
      (le_trans (le_max_right _ _) (le_max_left _ _)) hall
    exact hcrit B hθ'lt hT


/-- ψ(x) - x CHANGES SIGN INFINITELY OFTEN: beyond every X it is positive somewhere and negative somewhere. -/
theorem RM12_psi_sign_changes (X : ℝ) :
    (∃ x : ℝ, X ≤ x ∧ 0 < (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - x) ∧
    (∃ x : ℝ, X ≤ x ∧ (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - x < 0) := by
  obtain ⟨⟨x1, hx1, -, h1⟩, ⟨x2, hx2, -, h2⟩⟩ := RM12_ingham_omega_pm_unbounded 0 (by norm_num) 0 X
  simp only [zero_mul] at h1 h2
  exact ⟨⟨x1, hx1, h1⟩, ⟨x2, hx2, by linarith⟩⟩


-- RH (Mathlib RiemannHypothesis) from a one-sided prime bound psi(x) - x <= C x^(1/2+eps), every eps > 0.
theorem RM14b_RH_of_psi_bound
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - x ≤ C * x ^ (1 / 2 + ε)) :
    RiemannHypothesis := by
  have hright : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
    intro s hs
    by_cases h1 : 1 ≤ s.re
    · exact riemannZeta_ne_zero_of_one_le_re h1
    push_neg at h1
    obtain ⟨C, hC⟩ := h ((s.re - 1 / 2) / 2) (by linarith)
    exact RM10j_landau_T (1 / 2 + (s.re - 1 / 2) / 2) C (by linarith) hC s (by linarith)
  intro s hs htriv hs1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs0 : s ≠ 0 := by intro e; rw [e, riemannZeta_zero] at hs; norm_num at hs
    have hre1 : 1 / 2 < (1 - s).re := by simp; linarith
    have hnn : ∀ n : ℕ, (1 - s) ≠ -(n:ℂ) := by
      intro n e
      have h' := congrArg Complex.re e
      simp at h'
      linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have h1s : (1 - s) ≠ 1 := by intro e; apply hs0; linear_combination -e
    have hfe := riemannZeta_one_sub hnn h1s
    rw [sub_sub_cancel, hs] at hfe
    have hz : riemannZeta (1 - s) ≠ 0 := hright _ hre1
    have hG : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero hnn
    have h2pi : (2:ℂ) * (π:ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
    have hp : (2 * (π:ℂ)) ^ (-(1 - s)) ≠ 0 := by
      intro h0
      rw [Complex.cpow_eq_zero_iff] at h0
      exact h2pi h0.1
    have hcos : Complex.cos ((π:ℂ) * (1 - s) / 2) = 0 := by
      have hm := hfe.symm
      simp only [mul_eq_zero] at hm
      rcases hm with (((h2 | hp') | hG') | hc) | hz'
      · norm_num at h2
      · exact absurd hp' hp
      · exact absurd hG' hG
      · exact hc
      · exact absurd hz' hz
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 hcos
    have hpi : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hsk : s = -2 * (k:ℂ) := by
      have hm : (π:ℂ) * (1 - s) = (π:ℂ) * (2 * k + 1) := by linear_combination 2 * hk
      have h2 := mul_left_cancel₀ hpi hm
      linear_combination -h2
    have hre : s.re = -2 * (k:ℝ) := by rw [hsk]; simp
    rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
    · have hk1 : k ≤ -1 := by omega
      have hk1' : (k:ℝ) ≤ -1 := by exact_mod_cast hk1
      linarith
    · apply hs0; rw [hsk, hk0]; simp
    · apply htriv
      refine ⟨(k - 1).toNat, ?_⟩
      have hkn : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
      have hc : (((k - 1).toNat : ℕ) : ℂ) = (k:ℂ) - 1 := by
        have h3 := congrArg (fun z : ℤ => (z : ℂ)) hkn
        push_cast at h3
        exact h3
      rw [hsk, hc]
      ring
  · exact hright s hgt hs


-- THE KNIFE EDGE at 1/2: below 1/2 the one-sided prime bound provably FAILS (Ingham); above 1/2 it IMPLIES RH.
theorem RM14c_rh_knife_edge :
    (∀ θ : ℝ, θ < 1 / 2 → ∀ C : ℝ, ∃ x : ℝ, 2 ≤ x ∧
      C * x ^ θ < (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - x) ∧
    ((∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - x ≤ C * x ^ (1 / 2 + ε)) →
      RiemannHypothesis) :=
  ⟨fun θ hθ C => (RM11_ingham_omega_pm θ hθ C).1, RM14b_RH_of_psi_bound⟩


theorem RM14d_RH_of_psi_lower_bound
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      x - (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) ≤ C * x ^ (1 / 2 + ε)) :
    RiemannHypothesis := by
  have hright : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
    intro s hs
    by_cases h1 : 1 ≤ s.re
    · exact riemannZeta_ne_zero_of_one_le_re h1
    push_neg at h1
    obtain ⟨C, hC⟩ := h ((s.re - 1 / 2) / 2) (by linarith)
    have hC' : ∀ x : ℝ, 2 ≤ x →
        x - (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ))
          ≤ max C 1 * x ^ (1 / 2 + (s.re - 1 / 2) / 2) := by
      intro x hx
      have h1 := hC x hx
      have hp : 0 ≤ x ^ (1 / 2 + (s.re - 1 / 2) / 2) := Real.rpow_nonneg (by linarith) _
      have h2 : C * x ^ (1 / 2 + (s.re - 1 / 2) / 2) ≤ max C 1 * x ^ (1 / 2 + (s.re - 1 / 2) / 2) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hp
      linarith
    exact RM11_T_core_minus (1 / 2 + (s.re - 1 / 2) / 2) (max C 1) (by linarith) (by linarith)
      (le_max_right _ _) hC' s (by linarith)
  intro s hs htriv hs1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs0 : s ≠ 0 := by intro e; rw [e, riemannZeta_zero] at hs; norm_num at hs
    have hre1 : 1 / 2 < (1 - s).re := by simp; linarith
    have hnn : ∀ n : ℕ, (1 - s) ≠ -(n:ℂ) := by
      intro n e
      have h' := congrArg Complex.re e
      simp at h'
      linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have h1s : (1 - s) ≠ 1 := by intro e; apply hs0; linear_combination -e
    have hfe := riemannZeta_one_sub hnn h1s
    rw [sub_sub_cancel, hs] at hfe
    have hz : riemannZeta (1 - s) ≠ 0 := hright _ hre1
    have hG : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero hnn
    have h2pi : (2:ℂ) * (π:ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
    have hp : (2 * (π:ℂ)) ^ (-(1 - s)) ≠ 0 := by
      intro h0
      rw [Complex.cpow_eq_zero_iff] at h0
      exact h2pi h0.1
    have hcos : Complex.cos ((π:ℂ) * (1 - s) / 2) = 0 := by
      have hm := hfe.symm
      simp only [mul_eq_zero] at hm
      rcases hm with (((h2 | hp') | hG') | hc) | hz'
      · norm_num at h2
      · exact absurd hp' hp
      · exact absurd hG' hG
      · exact hc
      · exact absurd hz' hz
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 hcos
    have hpi : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hsk : s = -2 * (k:ℂ) := by
      have hm : (π:ℂ) * (1 - s) = (π:ℂ) * (2 * k + 1) := by linear_combination 2 * hk
      have h2 := mul_left_cancel₀ hpi hm
      linear_combination -h2
    have hre : s.re = -2 * (k:ℝ) := by rw [hsk]; simp
    rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
    · have hk1 : k ≤ -1 := by omega
      have hk1' : (k:ℝ) ≤ -1 := by exact_mod_cast hk1
      linarith
    · apply hs0; rw [hsk, hk0]; simp
    · apply htriv
      refine ⟨(k - 1).toNat, ?_⟩
      have hkn : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
      have hc : (((k - 1).toNat : ℕ) : ℂ) = (k:ℂ) - 1 := by
        have h3 := congrArg (fun z : ℤ => (z : ℂ)) hkn
        push_cast at h3
        exact h3
      rw [hsk, hc]
      ring
  · exact hright s hgt hs


-- If RH FAILS, the prime error term oscillates past x^(1/2+eps) on BOTH sides, for one eps > 0, against every C.
theorem RM15_notRH_oscillation (hRH : ¬ RiemannHypothesis) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ C : ℝ, ∃ x : ℝ, 2 ≤ x ∧
        C * x ^ (1 / 2 + ε) < (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - x) ∧
      (∀ C : ℝ, ∃ x : ℝ, 2 ≤ x ∧
        C * x ^ (1 / 2 + ε) < x - (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ))) := by
  have h1 : ¬ (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - x ≤ C * x ^ (1 / 2 + ε)) :=
    fun h => hRH (RM14b_RH_of_psi_bound h)
  have h2 : ¬ (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      x - (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) ≤ C * x ^ (1 / 2 + ε)) :=
    fun h => hRH (RM14d_RH_of_psi_lower_bound h)
  push_neg at h1 h2
  obtain ⟨e1, he1, H1⟩ := h1
  obtain ⟨e2, he2, H2⟩ := h2
  refine ⟨min e1 e2, lt_min he1 he2, ?_, ?_⟩
  · intro C
    obtain ⟨x, hx, hb⟩ := H1 (max C 0)
    refine ⟨x, hx, ?_⟩
    have hx1 : (1:ℝ) ≤ x := by linarith
    have hp : x ^ (1 / 2 + min e1 e2) ≤ x ^ (1 / 2 + e1) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [min_le_left e1 e2])
    have hp0 : 0 ≤ x ^ (1 / 2 + min e1 e2) := Real.rpow_nonneg (by linarith) _
    have hc1 : C * x ^ (1 / 2 + min e1 e2) ≤ max C 0 * x ^ (1 / 2 + min e1 e2) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hp0
    have hc2 : max C 0 * x ^ (1 / 2 + min e1 e2) ≤ max C 0 * x ^ (1 / 2 + e1) :=
      mul_le_mul_of_nonneg_left hp (le_max_right _ _)
    linarith
  · intro C
    obtain ⟨x, hx, hb⟩ := H2 (max C 0)
    refine ⟨x, hx, ?_⟩
    have hx1 : (1:ℝ) ≤ x := by linarith
    have hp : x ^ (1 / 2 + min e1 e2) ≤ x ^ (1 / 2 + e2) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [min_le_right e1 e2])
    have hp0 : 0 ≤ x ^ (1 / 2 + min e1 e2) := Real.rpow_nonneg (by linarith) _
    have hc1 : C * x ^ (1 / 2 + min e1 e2) ≤ max C 0 * x ^ (1 / 2 + min e1 e2) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hp0
    have hc2 : max C 0 * x ^ (1 / 2 + min e1 e2) ≤ max C 0 * x ^ (1 / 2 + e2) :=
      mul_le_mul_of_nonneg_left hp (le_max_right _ _)
    linarith


theorem RM15b_psi_sum_eq (x : ℝ) :
    Chebyshev.psi x = ∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) := by
  rw [Chebyshev.psi_eq_sum_Icc]
  have hI : Finset.Icc 0 ⌊x⌋₊ = Finset.range (⌊x⌋₊ + 1) := by ext m; simp [Nat.lt_succ_iff]
  rw [hI]

-- RH from the one-sided bound on Chebyshev's theta (sum of log p over primes): x - theta(x) <= C x^(1/2+eps).
theorem RM15b_RH_of_theta_bound
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → x - Chebyshev.theta x ≤ C * x ^ (1 / 2 + ε)) :
    RiemannHypothesis := by
  apply RM14d_RH_of_psi_lower_bound
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  refine ⟨C, fun x hx => ?_⟩
  have h1 := hC x hx
  have h2 := Chebyshev.theta_le_psi x
  rw [RM15b_psi_sum_eq] at h2
  linarith

-- If RH fails, theta(x) falls below x by more than C x^(1/2+eps), for one eps > 0 and every C.
theorem RM15b_notRH_theta_dips (hRH : ¬ RiemannHypothesis) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C : ℝ, ∃ x : ℝ, 2 ≤ x ∧ C * x ^ (1 / 2 + ε) < x - Chebyshev.theta x := by
  by_contra hcon
  push_neg at hcon
  exact hRH (RM15b_RH_of_theta_bound hcon)



/-! r28 WHOLE-RH SHOT: RiemannHypothesis from Robin's bound, with the converse split into its two campaign halves as
named hypotheses (part 2 = converse-part2-oscillation target, part 3 = converse-part3-evaluation target), by contradiction.
Statements copied verbatim from the two campaigns' T nodes. -/


theorem rh_from_robin_split
    (hRobin : RobinBound)
    (part2 : ¬ RiemannHypothesis → ∃ c : ℝ, 0 < c ∧ Osc c)
    (part3 : ∀ c : ℝ, 0 < c → Osc c → ∃ n : ℕ, 5041 ≤ n ∧
      Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) ≤ ((∑ d ∈ n.divisors, d : ℕ) : ℝ)) :
    RiemannHypothesis := by
  by_contra hnot
  obtain ⟨c, hc, hosc⟩ := part2 hnot
  obtain ⟨n, hn, hle⟩ := part3 c hc hosc
  exact absurd (hRobin n hn) (not_lt.mpr hle)


-- THE RH CRITERIA WEB: every kernel-checked route to Mathlib's RiemannHypothesis held tonight, in one theorem.
theorem RM16_rh_criteria_web :
    ((∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
        (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - x ≤ C * x ^ (1 / 2 + ε)) →
      RiemannHypothesis) ∧
    ((∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
        x - (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) ≤ C * x ^ (1 / 2 + ε)) →
      RiemannHypothesis) ∧
    ((∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → x - Chebyshev.theta x ≤ C * x ^ (1 / 2 + ε)) →
      RiemannHypothesis) ∧
    (RobinBound → (¬ RiemannHypothesis → ∃ c : ℝ, 0 < c ∧ Osc c) →
      (∀ c : ℝ, 0 < c → Osc c → ∃ n : ℕ, 5041 ≤ n ∧
        Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) ≤ ((∑ d ∈ n.divisors, d : ℕ) : ℝ)) →
      RiemannHypothesis) :=
  ⟨RM14b_RH_of_psi_bound, RM14d_RH_of_psi_lower_bound, RM15b_RH_of_theta_bound,
    fun hR h2 h3 => rh_from_robin_split hR h2 h3⟩


-- RM54a MASTER REDUCTION: any ONE of five kernel-checked routes yields Mathlib's RiemannHypothesis,
-- and if RH fails both one-sided psi errors and the theta deficit exceed C x^(1/2+eps) for one eps > 0, every C.
theorem RMA_rh_master :
    (((∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
        (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - x ≤ C * x ^ (1 / 2 + ε)) ∨
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
        x - (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) ≤ C * x ^ (1 / 2 + ε)) ∨
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → x - Chebyshev.theta x ≤ C * x ^ (1 / 2 + ε)) ∨
      ((∀ x : ℝ, 3 ≤ x → NicolasHolds x) ∧ (¬ RiemannHypothesis → ∃ x : ℝ, 3 ≤ x ∧ ¬ NicolasHolds x)) ∨
      (RobinBound ∧ (¬ RiemannHypothesis → ∃ c : ℝ, 20 ≤ c ∧ Osc c))) → RiemannHypothesis) ∧
    (¬ RiemannHypothesis → ∃ ε : ℝ, 0 < ε ∧
      (∀ C : ℝ, ∃ x : ℝ, 2 ≤ x ∧
        C * x ^ (1 / 2 + ε) < (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - x) ∧
      (∀ C : ℝ, ∃ x : ℝ, 2 ≤ x ∧
        C * x ^ (1 / 2 + ε) < x - (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)))) ∧
    (∀ θ : ℝ, θ < 1 / 2 → ∀ C : ℝ, ∃ x : ℝ, 2 ≤ x ∧
      C * x ^ θ < (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - x) := by
  refine ⟨?_, RM15_notRH_oscillation, RM14c_rh_knife_edge.1⟩
  rintro (h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact RM14b_RH_of_psi_bound h
  · exact RM14d_RH_of_psi_lower_bound h
  · exact RM15b_RH_of_theta_bound h
  · exact RM43_rh_from_nicolas_split h1 h2
  · exact RM41_rh_from_robin_no_part3 h1 h2


/-! RM55c: transfer reduced to the CORRECT-sign link (theta EXCESS forces Nicolas failure). -/

def ExcessLink : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ x : ℝ, 3 ≤ x →
    K * x ^ (1 / 2 + ε) < c * (Chebyshev.theta x - x) → ¬ NicolasHolds x

/-- ¬RH gives theta EXCESS beyond every C x^(1/2+ε). -/
theorem RM55c_notRH_theta_excess (hRH : ¬ RiemannHypothesis) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C : ℝ, ∃ x : ℝ, 2 ≤ x ∧ C * x ^ (1 / 2 + ε) < Chebyshev.theta x - x := by
  obtain ⟨ε, hε, hup, -⟩ := RM15_notRH_oscillation hRH
  refine ⟨ε, hε, fun C => ?_⟩
  obtain ⟨x, hx2, hx⟩ := hup (C + 4 / ε)
  refine ⟨x, hx2, ?_⟩
  rw [← RM15b_psi_sum_eq] at hx
  have hx1 : (1:ℝ) ≤ x := by linarith
  have hx0 : (0:ℝ) ≤ x := by linarith
  have hd := Chebyshev.psi_sub_theta_le hx1
  have hlog : Real.log x ≤ x ^ (ε / 2) / (ε / 2) := Real.log_le_rpow_div hx0 (by linarith)
  have hsq : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
  have hsq0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hmul : Real.sqrt x * x ^ (ε / 2) = x ^ (1 / 2 + ε / 2) := by
    rw [hsq, ← Real.rpow_add (by linarith)]
  have hmono : x ^ (1 / 2 + ε / 2) ≤ x ^ (1 / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h2 : 2 * Real.sqrt x * Real.log x ≤ 4 / ε * x ^ (1 / 2 + ε) := by
    have : 2 * Real.sqrt x * Real.log x ≤ 2 * Real.sqrt x * (x ^ (ε / 2) / (ε / 2)) :=
      mul_le_mul_of_nonneg_left hlog (by linarith)
    have he : 2 * Real.sqrt x * (x ^ (ε / 2) / (ε / 2)) = 4 / ε * (Real.sqrt x * x ^ (ε / 2)) := by
      field_simp; ring
    rw [he, hmul] at this
    have h4 : 0 ≤ 4 / ε := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hmono h4]
  nlinarith

theorem RM55c_transfer_of_excessLink (hL : ExcessLink) :
    ¬ RiemannHypothesis → ∃ x : ℝ, 3 ≤ x ∧ ¬ NicolasHolds x := by
  intro hRH
  obtain ⟨c, hc, hcK⟩ := hL
  obtain ⟨ε, hε, hex⟩ := RM55c_notRH_theta_excess hRH
  obtain ⟨K, hK⟩ := hcK ε hε
  obtain ⟨x, hx2, hx⟩ := hex (max (K / c) 0 + 6)
  have hx1 : (1:ℝ) ≤ x := by linarith
  have hpow1 : (1:ℝ) ≤ x ^ (1 / 2 + ε) := Real.one_le_rpow hx1 (by linarith)
  have hm := le_max_right (K / c) 0
  have hC : (6:ℝ) ≤ (max (K / c) 0 + 6) * x ^ (1 / 2 + ε) := by nlinarith
  have hth := Chebyshev.theta_le_log4_mul_x (by linarith : (0:ℝ) ≤ x)
  have hl4 : Real.log 4 ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have hx3 : 3 ≤ x := by nlinarith
  refine ⟨x, hx3, hK x hx3 ?_⟩
  have hKc : K ≤ c * (max (K / c) 0 + 6) := by
    have : K = c * (K / c) := by field_simp
    nlinarith [le_max_left (K / c) 0]
  have hp0 : 0 ≤ x ^ (1 / 2 + ε) := by linarith
  calc K * x ^ (1 / 2 + ε) ≤ c * (max (K / c) 0 + 6) * x ^ (1 / 2 + ε) :=
        mul_le_mul_of_nonneg_right hKc hp0
    _ = c * ((max (K / c) 0 + 6) * x ^ (1 / 2 + ε)) := by ring
    _ < c * (Chebyshev.theta x - x) := mul_lt_mul_of_pos_left hx hc


theorem RM53c_prod_pos' (x : ℝ) :
    0 < ∏ p ∈ Finset.filter Nat.Prime (Finset.range (⌊x⌋₊ + 1)), ((p:ℝ) / ((p:ℝ) - 1)) := by
  apply Finset.prod_pos
  intro p hp
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
  apply div_pos <;> linarith

/-! RM55c round 2: ExcessLink from a Mertens-3-only sign condition at theta-excess points. -/

/-- At points of large theta excess, the Mertens-3 error A(x) = log P(x) - γ - log log x is ≤ 0. -/
def MertensExcessSign : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ x : ℝ, 3 ≤ x →
    K * x ^ (1 / 2 + ε) < c * (Chebyshev.theta x - x) →
      Real.log (∏ p ∈ Finset.filter Nat.Prime (Finset.range (⌊x⌋₊ + 1)), ((p:ℝ) / ((p:ℝ) - 1)))
        ≤ Real.eulerMascheroniConstant + Real.log (Real.log x)

theorem RM55c_excessLink_of_mertensSign (hM : MertensExcessSign) : ExcessLink := by
  obtain ⟨c, hc, hcK⟩ := hM
  refine ⟨c, hc, fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := hcK ε hε
  refine ⟨max K 0, fun x hx3 hex => ?_⟩
  have hx1 : (1:ℝ) ≤ x := by linarith
  have hp0 : 0 ≤ x ^ (1 / 2 + ε) := Real.rpow_nonneg (by linarith) _
  have hK' : K * x ^ (1 / 2 + ε) < c * (Chebyshev.theta x - x) := by
    nlinarith [mul_le_mul_of_nonneg_right (le_max_left K 0) hp0]
  have hA := hK x hx3 hK'
  have hexc : 0 < Chebyshev.theta x - x := by
    have : 0 ≤ max K 0 * x ^ (1 / 2 + ε) := mul_nonneg (le_max_right K 0) hp0
    by_contra h; push_neg at h; nlinarith
  rw [Chebyshev.theta_eq_sum_Icc] at hexc
  have hI : Finset.filter Nat.Prime (Finset.Icc 0 ⌊x⌋₊) =
      Finset.filter Nat.Prime (Finset.range (⌊x⌋₊ + 1)) := by
    ext m; simp [Nat.lt_succ_iff]
  set S := ∑ p ∈ Finset.filter Nat.Prime (Finset.range (⌊x⌋₊ + 1)), Real.log p
  have hS : x < S := by
    have : Chebyshev.theta x = S := by rw [Chebyshev.theta_eq_sum_Icc, hI]
    rw [← Chebyshev.theta_eq_sum_Icc, this] at hexc; linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlS : Real.log x < Real.log S := Real.log_lt_log (by linarith) hS
  have hll : Real.log (Real.log x) < Real.log (Real.log S) := Real.log_lt_log hlx hlS
  have hP := RM53c_prod_pos' x
  intro hN
  unfold NicolasHolds at hN
  set P := ∏ p ∈ Finset.filter Nat.Prime (Finset.range (⌊x⌋₊ + 1)), ((p:ℝ) / ((p:ℝ) - 1))
  have h1 : Real.log P < Real.eulerMascheroniConstant + Real.log (Real.log S) := by linarith
  have h2 : P < Real.exp Real.eulerMascheroniConstant * Real.log S := by
    have := Real.exp_lt_exp.2 h1
    rwa [Real.exp_log hP, Real.exp_add, Real.exp_log (by linarith)] at this
  linarith


-- RM57a NEW MASTER: RH from Nicolas' inequality at every x >= 3 plus the Mertens-3 sign at theta-excess points.
theorem RMA_rh_of_nicolas_and_mertens_sign
    (hall : ∀ x : ℝ, 3 ≤ x → NicolasHolds x) (hM : MertensExcessSign) :
    RiemannHypothesis :=
  RM43_rh_from_nicolas_split hall (RM55c_transfer_of_excessLink (RM55c_excessLink_of_mertensSign hM))

#print axioms RMA_rh_of_nicolas_and_mertens_sign
