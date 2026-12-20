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

namespace DENS2
open Finset

theorem pt (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (a b N : ℝ) (ha : 1 ≤ a) (hab : a < b) (hbN : b ≤ N) :
    2 * a ^ (-σ) * b ^ (-σ) / |Real.log a - Real.log b| ≤ 2 * N ^ (1 - σ) * a ^ (-σ) / (b - a) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hba : 0 < b - a := by linarith
  have hlog : (b - a) / b ≤ Real.log b - Real.log a := by
    rw [← Real.log_div hb0.ne' ha0.ne']
    have := Real.one_sub_inv_le_log_of_pos (x := b / a) (by positivity)
    calc (b - a) / b = 1 - (b / a)⁻¹ := by field_simp
      _ ≤ _ := this
  have hpos : 0 < (b - a) / b := by positivity
  have hlp : 0 < Real.log b - Real.log a := lt_of_lt_of_le hpos hlog
  have habs : |Real.log a - Real.log b| = Real.log b - Real.log a := by
    rw [abs_sub_comm]; exact abs_of_pos hlp
  rw [habs, div_le_div_iff₀ hlp hba]
  have hb1 : b ^ (-σ) * b = b ^ (1 - σ) := by
    rw [Real.rpow_sub hb0, Real.rpow_one, Real.rpow_neg hb0.le]; field_simp
  have hbN' : b ^ (1 - σ) ≤ N ^ (1 - σ) := Real.rpow_le_rpow hb0.le hbN (by linarith)
  have e : b ^ (-σ) * (b - a) = b ^ (1 - σ) * ((b - a) / b) := by
    rw [← hb1]; field_simp
  have hA : 0 ≤ a ^ (-σ) := by positivity
  have hN0 : 0 ≤ N ^ (1 - σ) := Real.rpow_nonneg (by linarith) _
  calc 2 * a ^ (-σ) * b ^ (-σ) * (b - a) = 2 * a ^ (-σ) * (b ^ (1 - σ) * ((b - a) / b)) := by
        rw [← e]; ring
    _ ≤ 2 * a ^ (-σ) * (N ^ (1 - σ) * (Real.log b - Real.log a)) := by
        gcongr
    _ = _ := by ring

noncomputable def h (k : ℕ) : ℝ := if k = 0 then 0 else 1 / (k : ℝ)

lemma h_nonneg (k : ℕ) : 0 ≤ h k := by unfold h; split_ifs <;> positivity

noncomputable def od (σ : ℝ) (m n : ℕ) : ℝ :=
  if m = n then 0 else
    2 * ((m : ℝ) + 1) ^ (-σ) * ((n : ℝ) + 1) ^ (-σ) / |Real.log ((m : ℝ) + 1) - Real.log ((n : ℝ) + 1)|

lemma od_le (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (N m n : ℕ) (hm : m < N) (hn : n < N) :
    od σ m n ≤ 2 * (N : ℝ) ^ (1 - σ) * (((m : ℝ) + 1) ^ (-σ) + ((n : ℝ) + 1) ^ (-σ)) *
      (h (n - m) + h (m - n)) := by
  have hA : 0 ≤ ((m : ℝ) + 1) ^ (-σ) := by positivity
  have hB : 0 ≤ ((n : ℝ) + 1) ^ (-σ) := by positivity
  have hK : 0 ≤ (N : ℝ) ^ (1 - σ) := by positivity
  have h1 := h_nonneg (n - m)
  have h2 := h_nonneg (m - n)
  unfold od
  split_ifs with hmn
  · positivity
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have p := pt σ hσ0 hσ1 ((m:ℝ)+1) ((n:ℝ)+1) N (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
      (by exact_mod_cast Nat.add_lt_add_right hlt 1) (by exact_mod_cast hn)
    have hh : h (n - m) = 1 / (((n:ℝ)+1) - ((m:ℝ)+1)) := by
      unfold h; rw [if_neg (by omega), Nat.cast_sub hlt.le]; ring_nf
    have hz : h (m - n) = 0 := by unfold h; rw [if_pos (by omega)]
    rw [hz, add_zero]
    calc _ ≤ 2 * (N:ℝ) ^ (1 - σ) * ((m:ℝ)+1) ^ (-σ) / (((n:ℝ)+1) - ((m:ℝ)+1)) := p
      _ = 2 * (N:ℝ) ^ (1 - σ) * ((m:ℝ)+1) ^ (-σ) * h (n - m) := by rw [hh]; ring
      _ ≤ _ := by gcongr; linarith
  · have p := pt σ hσ0 hσ1 ((n:ℝ)+1) ((m:ℝ)+1) N (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
      (by exact_mod_cast Nat.add_lt_add_right hgt 1) (by exact_mod_cast hm)
    have hh : h (m - n) = 1 / (((m:ℝ)+1) - ((n:ℝ)+1)) := by
      unfold h; rw [if_neg (by omega), Nat.cast_sub hgt.le]; ring_nf
    have hz : h (n - m) = 0 := by unfold h; rw [if_pos (by omega)]
    rw [hz, zero_add, abs_sub_comm, mul_right_comm 2 (((m:ℝ)+1) ^ (-σ))]
    calc _ ≤ 2 * (N:ℝ) ^ (1 - σ) * ((n:ℝ)+1) ^ (-σ) / (((m:ℝ)+1) - ((n:ℝ)+1)) := p
      _ = 2 * (N:ℝ) ^ (1 - σ) * ((n:ℝ)+1) ^ (-σ) * h (m - n) := by rw [hh]; ring
      _ ≤ _ := by gcongr; linarith

lemma hsum1 (m N : ℕ) : ∑ n ∈ range N, h (n - m) ≤ ∑ k ∈ range N, h k := by
  have e := Finset.sum_filter_of_ne (s := range N) (f := fun n => h (n - m)) (p := fun n => m < n)
    (by intro n _ hne; by_contra hc; apply hne; simp [h, show n - m = 0 by omega])
  rw [← e, ← Finset.sum_image (g := fun n => n - m) (f := h)
    (by intro x hx y hy hxy; simp at hx hy hxy; omega)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk; simp at hk ⊢; omega
  · intro k _ _; exact h_nonneg k

lemma hsum2 (m N : ℕ) (hm : m < N) : ∑ n ∈ range N, h (m - n) ≤ ∑ k ∈ range N, h k := by
  have e := Finset.sum_filter_of_ne (s := range N) (f := fun n => h (m - n)) (p := fun n => n < m)
    (by intro n _ hne; by_contra hc; apply hne; simp [h, show m - n = 0 by omega])
  rw [← e, ← Finset.sum_image (g := fun n => m - n) (f := h)
    (by intro x hx y hy hxy; simp at hx hy hxy; omega)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk; simp at hk ⊢; omega
  · intro k _ _; exact h_nonneg k

/-- Off-diagonal bound for c_n = (n+1)^(-σ), lam_n = -log(n+1), 0 ≤ σ ≤ 1. -/
theorem offdiag_bound (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (N : ℕ) :
    ∑ m ∈ range N, ∑ n ∈ range N, od σ m n ≤
      8 * (N : ℝ) ^ (1 - σ) * (∑ m ∈ range N, ((m : ℝ) + 1) ^ (-σ)) * (∑ k ∈ range N, h k) := by
  set A : ℕ → ℝ := fun m => ((m : ℝ) + 1) ^ (-σ) with hAdef
  set g : ℕ → ℕ → ℝ := fun m n => h (n - m) + h (m - n) with hg
  set K : ℝ := 2 * (N : ℝ) ^ (1 - σ) with hK
  set H : ℝ := ∑ k ∈ range N, h k with hH
  have step1 : ∑ m ∈ range N, ∑ n ∈ range N, od σ m n ≤
      ∑ m ∈ range N, ∑ n ∈ range N, K * (A m + A n) * g m n := by
    apply Finset.sum_le_sum; intro m hm; apply Finset.sum_le_sum; intro n hn
    simp only [Finset.mem_range] at hm hn
    exact od_le σ hσ0 hσ1 N m n hm hn
  have split : ∑ m ∈ range N, ∑ n ∈ range N, K * (A m + A n) * g m n =
      ∑ m ∈ range N, ∑ n ∈ range N, K * A m * g m n +
      ∑ m ∈ range N, ∑ n ∈ range N, K * A n * g m n := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro m _
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro n _; ring
  have sym : ∑ m ∈ range N, ∑ n ∈ range N, K * A n * g m n =
      ∑ m ∈ range N, ∑ n ∈ range N, K * A m * g m n := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro m _
    apply Finset.sum_congr rfl; intro n _; simp only [hg]; ring
  have hK0 : 0 ≤ K := by positivity
  have inner : ∀ m ∈ range N, ∑ n ∈ range N, K * A m * g m n ≤ K * A m * (2 * H) := by
    intro m hm
    rw [← Finset.mul_sum]
    have hA0 : 0 ≤ A m := by positivity
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [hg, Finset.sum_add_distrib]
    have := hsum1 m N
    have := hsum2 m N (Finset.mem_range.1 hm)
    linarith
  calc _ ≤ _ := step1
    _ = _ := split
    _ = 2 * ∑ m ∈ range N, ∑ n ∈ range N, K * A m * g m n := by rw [sym]; ring
    _ ≤ 2 * ∑ m ∈ range N, K * A m * (2 * H) := by gcongr with m hm; exact inner m hm
    _ = 8 * (N : ℝ) ^ (1 - σ) * (∑ m ∈ range N, A m) * H := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hK]; ring

end DENS2

-- @@PRELUDE_END
namespace DENS3
open Finset

theorem sum_rpow_le (σ : ℝ) (h0 : 0 ≤ σ) (h1 : σ < 1) (N : ℕ) :
    ∑ m ∈ range N, ((m : ℝ) + 1) ^ (-σ) ≤ ((N : ℝ) + 1) ^ (1 - σ) / (1 - σ) + 1 := by
  set f : ℝ → ℝ := fun x => (x + 1) ^ (-σ) with hf
  have hnn : ∀ m : ℕ, 0 ≤ ((m : ℝ) + 1) ^ (-σ) := fun m => by positivity
  have s1 : ∑ m ∈ range N, ((m : ℝ) + 1) ^ (-σ) ≤ ∑ m ∈ range (N + 1), ((m : ℝ) + 1) ^ (-σ) := by
    rw [Finset.sum_range_succ]; linarith [hnn N]
  have s2 : ∑ m ∈ range (N + 1), ((m : ℝ) + 1) ^ (-σ) =
      ∑ i ∈ range N, f (0 + ((i + 1 : ℕ) : ℝ)) + 1 := by
    rw [Finset.sum_range_succ']; simp [hf]
  have anti : AntitoneOn f (Set.Icc 0 (0 + (N : ℝ))) := by
    intro x hx y hy hxy
    simp only [Set.mem_Icc] at hx hy
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have s3 := anti.sum_le_integral
  have hint : ∫ x in (0:ℝ)..(0 + (N:ℝ)), f x = (((N:ℝ) + 1) ^ (1 - σ) - 1) / (1 - σ) := by
    simp only [hf, zero_add]
    rw [intervalIntegral.integral_comp_add_right (fun x : ℝ => x ^ (-σ)) (1:ℝ), zero_add,
      integral_rpow (Or.inl (by linarith))]
    rw [show -σ + 1 = 1 - σ by ring, Real.one_rpow]
  rw [hint] at s3
  have : (((N:ℝ) + 1) ^ (1 - σ) - 1) / (1 - σ) ≤ ((N:ℝ) + 1) ^ (1 - σ) / (1 - σ) := by
    apply div_le_div_of_nonneg_right _ (by linarith); linarith
  linarith

theorem hsum_le_log (N : ℕ) : ∑ k ∈ range N, DENS2.h k ≤ 1 + Real.log N := by
  have s1 : ∑ k ∈ range N, DENS2.h k ≤ ∑ k ∈ range (N + 1), DENS2.h k := by
    rw [Finset.sum_range_succ]; linarith [DENS2.h_nonneg N]
  have s2 : ∑ k ∈ range (N + 1), DENS2.h k = ((harmonic N : ℚ) : ℝ) := by
    rw [Finset.sum_range_succ', harmonic]
    simp [DENS2.h]
  have s3 := harmonic_le_one_add_log N
  linarith

/-- The Dirichlet polynomial sum_{n<N} (n+1)^(-σ-it): explicit mean-value bound, 0 ≤ σ < 1. -/
theorem mean_value_zeta_poly (σ : ℝ) (h0 : 0 ≤ σ) (h1 : σ < 1) (N : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    ∫ t in (0:ℝ)..T,
        ‖DENS.S N (fun n => ((((n:ℝ) + 1) ^ (-σ) : ℝ) : ℂ)) (fun n => -Real.log ((n:ℝ) + 1)) t‖ ^ 2 ≤
      T * ∑ n ∈ range N, (((n:ℝ) + 1) ^ (-σ)) ^ 2 +
      8 * (N:ℝ) ^ (1 - σ) * (((N : ℝ) + 1) ^ (1 - σ) / (1 - σ) + 1) * (1 + Real.log N) := by
  have hinj : ∀ m n : ℕ, m ≠ n → -Real.log ((m:ℝ) + 1) ≠ -Real.log ((n:ℝ) + 1) := by
    intro m n hmn heq
    apply hmn
    have := Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity : (0:ℝ) < (m:ℝ)+1))
      (Set.mem_Ioi.2 (by positivity : (0:ℝ) < (n:ℝ)+1)) (neg_inj.1 heq)
    exact_mod_cast (add_right_cancel this)
  have mv := DENS.mean_value_dirpoly N (fun n => ((((n:ℝ) + 1) ^ (-σ) : ℝ) : ℂ))
    (fun n => -Real.log ((n:ℝ) + 1)) hinj T hT
  have hn : ∀ n : ℕ, ‖((((n:ℝ) + 1) ^ (-σ) : ℝ) : ℂ)‖ = ((n:ℝ) + 1) ^ (-σ) := by
    intro n; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp only [hn] at mv
  have hod : ∀ m n : ℕ, (if m = n then (0:ℝ) else 2 * ((m:ℝ) + 1) ^ (-σ) * ((n:ℝ) + 1) ^ (-σ) /
      |-Real.log ((m:ℝ) + 1) - -Real.log ((n:ℝ) + 1)|) = DENS2.od σ m n := by
    intro m n; unfold DENS2.od
    rw [show -Real.log ((m:ℝ) + 1) - -Real.log ((n:ℝ) + 1) =
      -(Real.log ((m:ℝ) + 1) - Real.log ((n:ℝ) + 1)) by ring, abs_neg]
  simp only [hod] at mv
  have ob := DENS2.offdiag_bound σ h0 h1.le N
  have sr := sum_rpow_le σ h0 h1 N
  have hl := hsum_le_log N
  have hK : 0 ≤ (N:ℝ) ^ (1 - σ) := by positivity
  have hS0 : 0 ≤ ∑ m ∈ range N, ((m : ℝ) + 1) ^ (-σ) := Finset.sum_nonneg (fun m _ => by positivity)
  have hH0 : 0 ≤ ∑ k ∈ range N, DENS2.h k := Finset.sum_nonneg (fun k _ => DENS2.h_nonneg k)
  have : 8 * (N:ℝ) ^ (1 - σ) * (∑ m ∈ range N, ((m : ℝ) + 1) ^ (-σ)) * (∑ k ∈ range N, DENS2.h k) ≤
      8 * (N:ℝ) ^ (1 - σ) * (((N : ℝ) + 1) ^ (1 - σ) / (1 - σ) + 1) * (1 + Real.log N) := by
    gcongr
  linarith

end DENS3

#print axioms DENS3.mean_value_zeta_poly
