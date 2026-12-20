import Mathlib
namespace DENS
open Complex

theorem osc_bound (a T : ℝ) (ha : a ≠ 0) :
    ‖∫ t in (0:ℝ)..T, Complex.exp ((a * I) * t)‖ ≤ 2 / |a| := by
  have hc : (a:ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast ha) I_ne_zero
  rw [integral_exp_mul_complex hc]
  rw [norm_div]
  have h1 : ‖Complex.exp ((a * I) * T) - Complex.exp ((a * I) * (0:ℝ))‖ ≤ 2 := by
    calc _ ≤ ‖Complex.exp ((a * I) * T)‖ + ‖Complex.exp ((a * I) * (0:ℝ))‖ := norm_sub_le _ _
      _ = 2 := by
        rw [show ((a:ℂ) * I) * (T:ℂ) = ((a*T : ℝ) : ℂ) * I by push_cast; ring,
            show ((a:ℂ) * I) * ((0:ℝ):ℂ) = ((0 : ℝ) : ℂ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num
  have h2 : ‖(a:ℂ) * I‖ = |a| := by simp
  rw [h2]
  have : 0 < |a| := abs_pos.2 ha
  exact div_le_div_of_nonneg_right h1 this.le

theorem osc_zero (T : ℝ) :
    ∫ t in (0:ℝ)..T, Complex.exp (((0:ℝ) * I) * t) = T := by
  simp

/-- Mean value of a Dirichlet-type polynomial S(t) = sum c_n e^{i lam_n t}. -/
noncomputable def S (N : ℕ) (c : ℕ → ℂ) (lam : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N, c n * Complex.exp (((lam n : ℝ) * I) * t)

theorem S_mul_conj (N : ℕ) (c : ℕ → ℂ) (lam : ℕ → ℝ) (t : ℝ) :
    S N c lam t * (starRingEnd ℂ) (S N c lam t) =
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        (c m * (starRingEnd ℂ) (c n)) * Complex.exp ((((lam m - lam n : ℝ)) * I) * t) := by
  unfold S
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => ?_))
  rw [map_mul, ← Complex.exp_conj]
  have : (starRingEnd ℂ) (((lam n : ℝ) : ℂ) * I * (t:ℂ)) = -(((lam n : ℝ) : ℂ) * I * (t:ℂ)) := by
    simp [Complex.conj_ofReal]
  rw [this]
  have e : Complex.exp ((((lam m - lam n : ℝ)) * I) * t)
      = Complex.exp (((lam m : ℝ) * I) * t) * Complex.exp (-(((lam n : ℝ) : ℂ) * I * (t:ℂ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e]; ring

theorem S_cont (N : ℕ) (c : ℕ → ℂ) (lam : ℕ → ℝ) : Continuous (S N c lam) := by
  unfold S; fun_prop

theorem mean_value_dirpoly (N : ℕ) (c : ℕ → ℂ) (lam : ℕ → ℝ)
    (hinj : ∀ m n, m ≠ n → lam m ≠ lam n) (T : ℝ) (hT : 0 ≤ T) :
    ∫ t in (0:ℝ)..T, ‖S N c lam t‖ ^ 2 ≤
      T * ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 +
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        (if m = n then 0 else 2 * ‖c m‖ * ‖c n‖ / |lam m - lam n|) := by
  have hreal : ∀ t, ((‖S N c lam t‖ ^ 2 : ℝ) : ℂ) = S N c lam t * (starRingEnd ℂ) (S N c lam t) := by
    intro t; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hI : ((∫ t in (0:ℝ)..T, ‖S N c lam t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        (c m * (starRingEnd ℂ) (c n)) *
          ∫ t in (0:ℝ)..T, Complex.exp ((((lam m - lam n : ℝ)) * I) * t) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hreal, S_mul_conj]
    rw [intervalIntegral.integral_finset_sum]
    · refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [intervalIntegral.integral_finset_sum]
      · refine Finset.sum_congr rfl (fun n _ => ?_)
        exact intervalIntegral.integral_const_mul _ _
      · intro n _; exact (by fun_prop : Continuous fun t : ℝ => (c m * (starRingEnd ℂ) (c n)) * Complex.exp ((((lam m - lam n : ℝ)) * I) * t)).intervalIntegrable _ _
    · intro m _
      exact (by fun_prop : Continuous fun t : ℝ => ∑ n ∈ Finset.range N, (c m * (starRingEnd ℂ) (c n)) * Complex.exp ((((lam m - lam n : ℝ)) * I) * t)).intervalIntegrable _ _
  have hle : (∫ t in (0:ℝ)..T, ‖S N c lam t‖ ^ 2) ≤ ‖((∫ t in (0:ℝ)..T, ‖S N c lam t‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real]; exact le_abs_self _
  refine hle.trans ?_
  rw [hI]
  refine (norm_sum_le _ _).trans ?_
  have key : ∀ m ∈ Finset.range N,
      ‖∑ n ∈ Finset.range N, (c m * (starRingEnd ℂ) (c n)) *
          ∫ t in (0:ℝ)..T, Complex.exp ((((lam m - lam n : ℝ)) * I) * t)‖ ≤
      T * ‖c m‖ ^ 2 + ∑ n ∈ Finset.range N,
        (if m = n then 0 else 2 * ‖c m‖ * ‖c n‖ / |lam m - lam n|) := by
    intro m hm
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm]
    simp only [if_pos rfl, zero_add]
    gcongr ?_ + ?_
    · rw [sub_self, norm_mul, osc_zero, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hT]; ring_nf; rfl
    · simp only [if_true, ite_true, zero_add]
      refine Finset.sum_le_sum (fun n hn => ?_)
      have hmn : m ≠ n := (Finset.ne_of_mem_erase hn).symm
      rw [if_neg hmn, norm_mul, norm_mul, Complex.norm_conj]
      have hd : lam m - lam n ≠ 0 := sub_ne_zero.2 (hinj m n hmn)
      have := osc_bound (lam m - lam n) T hd
      calc ‖c m‖ * ‖c n‖ * ‖∫ t in (0:ℝ)..T, Complex.exp ((((lam m - lam n : ℝ)) * I) * t)‖
          ≤ ‖c m‖ * ‖c n‖ * (2 / |lam m - lam n|) := by gcongr
        _ = 2 * ‖c m‖ * ‖c n‖ / |lam m - lam n| := by ring
  refine (Finset.sum_le_sum key).trans ?_
  rw [Finset.sum_add_distrib, Finset.mul_sum]

end DENS

#print axioms DENS.mean_value_dirpoly
