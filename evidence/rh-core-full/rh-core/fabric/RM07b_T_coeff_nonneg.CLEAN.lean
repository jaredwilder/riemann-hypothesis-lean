import Mathlib

set_option maxHeartbeats 400000

/-- T's nonnegative coefficients, whole: under the one-sided psi bound, A(n) := C n^θ + n - ψ(n) is nonnegative for
every n ≥ 2. These are the coefficients of the Dirichlet series Σ A(n) n^(-(s+1)) that Landau's theorem (CLEAN)
is applied to. -/
theorem RM07_T_coeff_nonneg (θ C : ℝ)
    (hψ : ∀ x : ℝ, 2 ≤ x →
      (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - x ≤ C * x ^ θ) :
    ∀ n : ℕ, 2 ≤ n →
      0 ≤ C * (n : ℝ) ^ θ + (n : ℝ) - ∑ m ∈ Finset.range (n + 1), (ArithmeticFunction.vonMangoldt m : ℝ) := by
  intro n hn
  have hx : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h := hψ (n : ℝ) hx
  rw [Nat.floor_natCast] at h
  linarith

#print axioms RM07_T_coeff_nonneg
