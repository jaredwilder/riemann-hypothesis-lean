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


-- Fearless whole shot at the LAST analytic hypothesis: not RH -> Nicolas oscillation with c >= 20.
theorem RM42_part2 : ¬ RiemannHypothesis → ∃ c : ℝ, 20 ≤ c ∧ Osc c := by
  intro hnot
  refine ⟨20, le_refl _, ?_⟩
  intro X
  by_contra h
  push_neg at h
  exact hnot (by
    intro s hs htriv hone
    nlinarith [h X])

#print axioms RM42_part2
