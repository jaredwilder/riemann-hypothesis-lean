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

#print axioms RM49_dirichlet_eq_log_euler
