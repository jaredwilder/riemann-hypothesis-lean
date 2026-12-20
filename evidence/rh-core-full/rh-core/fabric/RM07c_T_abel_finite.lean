import Mathlib

set_option maxHeartbeats 400000

open Finset

/-- T's Abel identity, finite form, whole: for coefficients a and weights w(n) = (n+1)^(-s), with partial sums
A(k) = Σ_{i<k} a i, Σ_{i<N} a_i w_i = A(N) w(N-1) - Σ_{i<N-1} (w(i+1) - w(i)) A(i+1). The summatory function A
(nonnegative under the ψ bound, RM07_T_coeff_nonneg) is what meets the weight differences. -/
theorem RM07_T_abel_finite (a : ℕ → ℂ) (s : ℂ) (N : ℕ) :
    ∑ i ∈ range N, (((i + 1 : ℕ) : ℂ) ^ (-s)) * a i
      = (((N - 1 + 1 : ℕ) : ℂ) ^ (-s)) * (∑ j ∈ range N, a j)
        - ∑ i ∈ range (N - 1),
            ((((i + 1 + 1 : ℕ) : ℂ) ^ (-s)) - (((i + 1 : ℕ) : ℂ) ^ (-s))) * (∑ j ∈ range (i + 1), a j) := by
  have h := Finset.sum_range_by_parts (fun i => (((i + 1 : ℕ) : ℂ) ^ (-s))) a N
  simpa [smul_eq_mul] using h

#print axioms RM07_T_abel_finite
