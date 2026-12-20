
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
