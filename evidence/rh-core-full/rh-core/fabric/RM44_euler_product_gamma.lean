import Mathlib

open Filter Topology

-- The Mertens-constant input on the analytic side: the Euler product exp(sum_p -log(1 - p^-s)) minus the pole
-- 1/(s-1) tends to Euler's gamma as s -> 1 from Re s > 1. (Joins Mathlib's Euler product and ZetaAsymp.)
theorem RM44_euler_product_minus_pole_tendsto_gamma :
    Tendsto (fun s : ℂ => Complex.exp (∑' p : Nat.Primes, -Complex.log (1 - (p:ℂ) ^ (-s))) - 1 / (s - 1))
      (𝓝[{s : ℂ | 1 < s.re}] 1) (𝓝 (Real.eulerMascheroniConstant : ℂ)) := by
  have hsub : {s : ℂ | 1 < s.re} ⊆ ({1}ᶜ : Set ℂ) := by
    intro s hs hmem
    rw [Set.mem_singleton_iff] at hmem
    rw [Set.mem_setOf_eq, hmem] at hs
    norm_num at hs
  have h := tendsto_riemannZeta_sub_one_div.mono_left (nhdsWithin_mono _ hsub)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [riemannZeta_eulerProduct_exp_log hs]

#print axioms RM44_euler_product_minus_pole_tendsto_gamma
