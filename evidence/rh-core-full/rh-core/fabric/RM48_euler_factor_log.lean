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

#print axioms RM48_euler_factor_log
