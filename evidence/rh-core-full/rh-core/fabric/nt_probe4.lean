import Mathlib
open HurwitzZeta
#check @hasSum_hurwitzZeta_of_one_lt_re
#check @hasSum_nat_hurwitzZeta
#check @hurwitzZeta_eq_tsum
#check @hasSum_nat_hurwitzZeta_of_mem_Icc
#check @hasSum_hurwitzZeta
#check @hurwitzZeta_of_one_lt_re
#check @hasSum_int_hurwitzZetaEven
#check @hasSum_nat_hurwitzZetaEven
#check @hasSum_nat_hurwitzZetaOdd
#check @hurwitzZeta
example (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun n : ℕ => 1 / ((n:ℂ) + a) ^ s) (hurwitzZeta a s) := by
  exact?
