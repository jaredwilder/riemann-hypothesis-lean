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

#print axioms RM39_core
