import Mathlib

theorem mg_moon_mertens_slice_a230e49989  : ∀ n ∈ Finset.range 100, ((∑ k ∈ Finset.range (n + 1), (ArithmeticFunction.moebius k : ℤ)) ^ 2 ≤ (n : ℤ)) := by
  
