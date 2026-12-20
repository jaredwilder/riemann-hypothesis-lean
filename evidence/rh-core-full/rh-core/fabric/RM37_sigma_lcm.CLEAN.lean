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

#print axioms RM37_ratio
