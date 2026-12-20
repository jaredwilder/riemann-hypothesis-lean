import Mathlib
open Filter Topology
example (f : ℕ → ℂ) (l : ℂ) (h : Tendsto f atTop (𝓝 l)) (hs : Summable (fun n => f n - f (n+1))) :
    ∑' n, (f n - f (n+1)) = f 0 - l := by exact?
#check @intervalIntegral.norm_integral_le_of_norm_le
#check @intervalIntegral.norm_integral_le_of_norm_le_const
#check @integral_rpow
#check @intervalIntegral.integral_eq_sub_of_hasDerivAt
#check @Complex.zeta_eq_tsum_one_div_nat_add_one_cpow
#check @sum_add_tsum_nat_add
