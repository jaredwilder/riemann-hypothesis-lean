import Mathlib
set_option maxRecDepth 100000 in
theorem r3_sigma5040 : ∑ d ∈ Nat.divisors 5040, d = 19344 := by decide
#print axioms r3_sigma5040
