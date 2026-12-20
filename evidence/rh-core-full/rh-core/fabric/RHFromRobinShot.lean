/-! r23 whole-RH composite: RH from Robin's bound + Lagarias's converse, through the CLEAN chain
lagarias_all_from_robin_only (LagariasUpTo5040 + HarmonicLower + RobinToLagarias). Concludes RiemannHypothesis. -/

theorem rh_from_robin
    (hRobin : ∀ n : ℕ, 5041 ≤ n → ((∑ d ∈ n.divisors, d : ℕ) : ℝ) <
      Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n))
    (hconv : (∀ n : ℕ, 1 ≤ n → Lag n) → RiemannHypothesis) :
    RiemannHypothesis :=
  hconv (lagarias_all_from_robin_only hRobin)

#print axioms rh_from_robin
