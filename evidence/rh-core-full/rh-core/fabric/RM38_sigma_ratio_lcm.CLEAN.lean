import Mathlib

open Finset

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

#print axioms RM38_sigma_ratio_lcm
