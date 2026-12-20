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


-- Residue form: (s-1) * exp(sum_p -log(1 - p^-s)) -> 1 as s -> 1 from Re s > 1.
theorem RM45_euler_product_residue :
    Tendsto (fun s : ℂ => (s - 1) * Complex.exp (∑' p : Nat.Primes, -Complex.log (1 - (p:ℂ) ^ (-s))))
      (𝓝[{s : ℂ | 1 < s.re}] 1) (𝓝 1) := by
  have h := RM44_euler_product_minus_pole_tendsto_gamma
  have h2 : Tendsto (fun s : ℂ => s - 1) (𝓝[{s : ℂ | 1 < s.re}] 1) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have := (tendsto_id (x := 𝓝 (1:ℂ))).sub (tendsto_const_nhds (x := (1:ℂ)))
    simpa using this
  have h3 := (h2.mul h).add_const 1
  rw [zero_mul, zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hne : s - 1 ≠ 0 := by
    intro h0
    have : s = 1 := by linear_combination h0
    rw [this] at hs
    norm_num at hs
  field_simp
  ring

#print axioms RM45_euler_product_residue
