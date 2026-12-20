import Mathlib

set_option maxHeartbeats 800000

open Finset Filter Topology

/-- T's Abel identity in the limit, whole: if the boundary term w(N-1)·A(N) → 0 and the weight-difference series
Σ (w(i+1) - w(i)) A(i+1) converges, the partial sums of Σ w_i a_i converge to minus that series. -/
theorem RM08_T_abel_limit (a w : ℕ → ℂ)
    (hbd : Tendsto (fun N : ℕ => w (N - 1) * ∑ j ∈ range N, a j) atTop (𝓝 0))
    (hsum : Summable (fun i : ℕ => (w (i + 1) - w i) * ∑ j ∈ range (i + 1), a j)) :
    Tendsto (fun N : ℕ => ∑ i ∈ range N, w i * a i) atTop
      (𝓝 (-(∑' i : ℕ, (w (i + 1) - w i) * ∑ j ∈ range (i + 1), a j))) := by
  have hfin : ∀ N : ℕ, ∑ i ∈ range N, w i * a i
      = w (N - 1) * (∑ j ∈ range N, a j)
        - ∑ i ∈ range (N - 1), (w (i + 1) - w i) * ∑ j ∈ range (i + 1), a j := by
    intro N
    have h := Finset.sum_range_by_parts w a N
    simpa [smul_eq_mul] using h
  have hpart : Tendsto (fun N : ℕ => ∑ i ∈ range (N - 1), (w (i + 1) - w i) * ∑ j ∈ range (i + 1), a j)
      atTop (𝓝 (∑' i : ℕ, (w (i + 1) - w i) * ∑ j ∈ range (i + 1), a j)) :=
    hsum.hasSum.tendsto_sum_nat.comp (tendsto_sub_atTop_nat 1)
  have := hbd.sub hpart
  rw [zero_sub] at this
  refine this.congr (fun N => ?_)
  exact (hfin N).symm
namespace EM
open Complex

noncomputable def emD (a : ℝ) (s : ℂ) : ℂ :=
  (((a:ℝ):ℂ) ^ (1 - s) - (((a + 1 : ℝ)) : ℂ) ^ (1 - s)) / (s - 1) - (((a + 1 : ℝ)) : ℂ) ^ (-s)

theorem emD_integral (a : ℝ) (ha : 0 < a) (s : ℂ) (hs : s ≠ 1) :
    emD a s = s * ∫ u in a..(a+1), (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1) := by
  have h1s : (1 - s) ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  set F : ℝ → ℂ := fun u => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s) - (u : ℂ) ^ (1 - s) / (1 - s)
  have hF : ∀ x ∈ Set.uIcc a (a+1), HasDerivAt F (-s * ((((x - a : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1))) x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    have hsl := Complex.ofReal_mem_slitPlane.2 hxp
    have d1 := (Complex.hasStrictDerivAt_cpow_const (c := -s) hsl).hasDerivAt.comp_ofReal
    have d2 := (Complex.hasStrictDerivAt_cpow_const (c := 1 - s) hsl).hasDerivAt.comp_ofReal
    have d0 : HasDerivAt (fun u : ℝ => (((u - a : ℝ)) : ℂ)) 1 x := by
      have := ((hasDerivAt_id x).sub_const a).ofReal_comp
      simpa using this
    have := (d0.mul d1).sub (d2.div_const (1 - s))
    convert this using 1
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hxp.ne'
    have e1 : (1 - s - 1) = -s := by ring
    have e2 : (x : ℂ) ^ (-s) = (x : ℂ) ^ (-s - 1) * x := by
      rw [show -s = (-s - 1) + 1 by ring, Complex.cpow_add _ _ hx0, Complex.cpow_one]; ring_nf
    rw [e1, e2]
    field_simp
    push_cast
    ring
  have hcont : ContinuousOn (fun x : ℝ => -s * ((((x - a : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1))) (Set.uIcc a (a+1)) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.mul (by fun_prop)
    exact (Complex.hasStrictDerivAt_cpow_const (c := -s - 1) (Complex.ofReal_mem_slitPlane.2 hxp)).hasDerivAt.continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable)
  rw [intervalIntegral.integral_const_mul] at hI
  have key : s * ∫ u in a..(a+1), (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1) = F a - F (a+1) := by
    linear_combination (-1 : ℂ) * hI
  rw [key]
  simp only [F, emD]
  have : (s - 1) = -(1 - s) := by ring
  rw [this]
  field_simp
  push_cast
  ring_nf

theorem emI_pt (a : ℝ) (ha : 0 < a) (s : ℂ) (u : ℝ) (hu : u ∈ Set.Icc a (a+1)) :
    ‖(((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤ u ^ (-(s.re + 1)) := by
  have hup : 0 < u := lt_of_lt_of_le ha hu.1
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [hu.1])]
  have : (-s - 1).re = -(s.re + 1) := by simp; ring
  rw [this]
  have hp : 0 ≤ u ^ (-(s.re + 1)) := by positivity
  nlinarith [hu.2]

theorem emD_bound_tele (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ ≤ ‖s‖ * ((a ^ (-s.re) - (a + 1) ^ (-s.re)) / s.re) := by
  rw [emD_integral a ha s hs, norm_mul]
  gcongr
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1))
    (g := fun u : ℝ => u ^ (-(s.re + 1))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => emI_pt a ha s u ⟨hu.1.le, hu.2⟩)) ?_
  · refine hle.trans (le_of_eq ?_)
    rw [integral_rpow (Or.inr ⟨by linarith, by
      rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)]
    have : -(s.re + 1) + 1 = -s.re := by ring
    rw [this]
    field_simp
    ring
  · apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne')).continuousWithinAt

theorem emD_bound_pt (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ ≤ ‖s‖ * a ^ (-(s.re + 1)) := by
  rw [emD_integral a ha s hs, norm_mul]
  gcongr
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + 1)
    (C := a ^ (-(s.re + 1)))
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1)) (by
      intro u hu
      rw [Set.uIoc_of_le (by linarith)] at hu
      refine (emI_pt a ha s u ⟨hu.1.le, hu.2⟩).trans ?_
      exact Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith))
  refine this.trans (le_of_eq ?_)
  rw [show a + 1 - a = 1 by ring]; simp

open Filter Topology


end EM

open Finset Filter Topology

/-- T's Abel identity, whole: with c n = Σ_{j<n} α j and ‖c n‖ ≤ K(n+1), on Re s > 1,
Σ α n (n+1)^(-s) = s Σ c n (n+1)^(-(s+1)) + s Σ c n emD(n, s+1). -/
theorem RM10_T_abel_identity (α : ℕ → ℂ) (K : ℝ) (s : ℂ) (hs : 1 < s.re)
    (hK : ∀ n : ℕ, ‖∑ j ∈ range n, α j‖ ≤ K * ((n:ℝ) + 1))
    (hα : Summable (fun n : ℕ => α n * ((n + 1 : ℕ) : ℂ) ^ (-s))) :
    ∑' n : ℕ, α n * ((n + 1 : ℕ) : ℂ) ^ (-s)
      = s * ∑' n : ℕ, (∑ j ∈ range n, α j) * ((n + 1 : ℕ) : ℂ) ^ (-(s + 1))
        + s * ∑' n : ℕ, (∑ j ∈ range n, α j) * EM.emD (n:ℝ) (s + 1) := by
  set c : ℕ → ℂ := fun n => ∑ j ∈ range n, α j with hcdef
  have hc0 : c 0 = 0 := by simp [hcdef]
  have hs0 : s ≠ 0 := by intro e; rw [e] at hs; simp at hs; linarith
  have hK0 : 0 ≤ K := by have h := hK 0; simp at h; exact h
  have hterm : ∀ n : ℕ, 1 ≤ n → ((n:ℕ):ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)
      = s * (((n + 1 : ℕ) : ℂ) ^ (-(s + 1)) + EM.emD (n:ℝ) (s + 1)) := by
    intro n hn
    unfold EM.emD
    have h1 : (1:ℂ) - (s + 1) = -s := by ring
    have h2 : s + 1 - 1 = s := by ring
    rw [h1, h2]
    push_cast
    field_simp
    try ring
  have hD : Summable (fun n : ℕ => c n * ((n + 1 : ℕ) : ℂ) ^ (-(s + 1))) := by
    have hg : Summable (fun n : ℕ => K * (((n + 1 : ℕ) : ℝ) ^ (-s.re))) := by
      apply Summable.mul_left
      exact (summable_nat_add_iff 1).2 ((Real.summable_nat_rpow (p := -s.re)).2 (by linarith))
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hg)
    have hpos : (0:ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega : 0 < n + 1)]
    have hre : (-(s + 1)).re = -s.re - 1 := by simp; ring
    rw [hre]
    have hcn : ‖c n‖ ≤ K * ((n + 1 : ℕ) : ℝ) := by have := hK n; push_cast; exact this
    have hp : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by positivity
    have hadd := Real.rpow_add hpos 1 (-s.re - 1)
    rw [Real.rpow_one] at hadd
    calc ‖c n‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)
        ≤ (K * ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := mul_le_mul_of_nonneg_right hcn hp
      _ = K * (((n + 1 : ℕ) : ℝ) ^ ((1:ℝ) + (-s.re - 1))) := by rw [hadd]; ring
      _ = K * (((n + 1 : ℕ) : ℝ) ^ (-s.re)) := by congr 2; ring
  have hE : Summable (fun n : ℕ => c n * EM.emD (n:ℝ) (s + 1)) := by
    rw [← summable_nat_add_iff 1]
    have hg : Summable (fun n : ℕ => 2 * K * ‖s + 1‖ * (((n + 1 : ℕ) : ℝ) ^ (-(s.re + 1)))) := by
      apply Summable.mul_left
      exact (summable_nat_add_iff 1).2 ((Real.summable_nat_rpow (p := -(s.re + 1))).2 (by linarith))
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hg)
    set x : ℝ := ((n + 1 : ℕ) : ℝ) with hx
    have hx1 : (1:ℝ) ≤ x := by simp only [hx]; exact_mod_cast Nat.le_add_left 1 n
    have hxpos : 0 < x := by linarith
    have hre1 : (s + 1).re = s.re + 1 := by simp
    have hb := EM.emD_bound_pt x hxpos (s + 1) (by rw [hre1]; linarith)
      (by intro e; apply hs0; linear_combination e)
    rw [hre1] at hb
    have hcn : ‖c (n + 1)‖ ≤ K * (x + 1) := by have := hK (n + 1); simp only [hx]; push_cast at this ⊢; exact this
    have hcn2 : ‖c (n + 1)‖ ≤ 2 * K * x := by nlinarith
    have hp : 0 ≤ x ^ (-(s.re + 1 + 1)) := by positivity
    have hadd := Real.rpow_add hxpos 1 (-(s.re + 1 + 1))
    rw [Real.rpow_one] at hadd
    rw [norm_mul]
    calc ‖c (n + 1)‖ * ‖EM.emD x (s + 1)‖
        ≤ (2 * K * x) * (‖s + 1‖ * x ^ (-(s.re + 1 + 1))) :=
          mul_le_mul hcn2 hb (norm_nonneg _) (by positivity)
      _ = 2 * K * ‖s + 1‖ * (x * x ^ (-(s.re + 1 + 1))) := by ring
      _ = 2 * K * ‖s + 1‖ * x ^ (-(s.re + 1)) := by rw [← hadd]; congr 2; ring
  set wt : ℕ → ℂ := fun i => ((i + 1 : ℕ) : ℂ) ^ (-s) with hwt
  have hrw : ∀ i : ℕ, (wt (i + 1) - wt i) * ∑ j ∈ range (i + 1), α j
      = -(s * (c (i + 1) * ((i + 1 + 1 : ℕ) : ℂ) ^ (-(s + 1)) + c (i + 1) * EM.emD ((i + 1 : ℕ) : ℝ) (s + 1))) := by
    intro i
    have ht := hterm (i + 1) (by omega)
    simp only [hwt, hcdef]
    linear_combination (-(∑ j ∈ range (i + 1), α j)) * ht
  have hsum' : Summable (fun i : ℕ => (wt (i + 1) - wt i) * ∑ j ∈ range (i + 1), α j) :=
    ((((summable_nat_add_iff 1).2 hD).add ((summable_nat_add_iff 1).2 hE)).mul_left s).neg.congr
      (fun i => (hrw i).symm)
  have hbd : Tendsto (fun N : ℕ => wt (N - 1) * ∑ j ∈ range N, α j) atTop (𝓝 0) := by
    have hlim0 : Tendsto (fun N : ℕ => 2 * K * (N:ℝ) ^ (-(s.re - 1))) atTop (𝓝 0) := by
      have h := ((tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp
        tendsto_natCast_atTop_atTop).const_mul (2 * K)
      rw [mul_zero] at h
      exact h
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : N - 1 + 1 = N := Nat.sub_add_cancel hN
    have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
    simp only [hwt]
    rw [hN', norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
    have hre : (-s).re = -s.re := by simp
    rw [hre]
    have hc := hK N
    have hp : 0 ≤ (N:ℝ) ^ (-s.re) := by positivity
    have hadd := Real.rpow_add (by linarith : (0:ℝ) < N) 1 (-s.re)
    rw [Real.rpow_one] at hadd
    calc (N:ℝ) ^ (-s.re) * ‖∑ j ∈ range N, α j‖ ≤ (N:ℝ) ^ (-s.re) * (K * (2 * N)) :=
          mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left (by linarith) hK0)) hp
      _ = 2 * K * ((N:ℝ) * (N:ℝ) ^ (-s.re)) := by ring
      _ = 2 * K * (N:ℝ) ^ (-(s.re - 1)) := by rw [← hadd]; congr 2; ring
  have hlim := RM08_T_abel_limit α wt hbd hsum'
  have hlim2 : Tendsto (fun N : ℕ => ∑ i ∈ range N, wt i * α i) atTop
      (𝓝 (∑' n : ℕ, α n * ((n + 1 : ℕ) : ℂ) ^ (-s))) := by
    refine hα.hasSum.tendsto_sum_nat.congr (fun N => ?_)
    apply Finset.sum_congr rfl
    intro i _
    simp only [hwt]; ring
  rw [tendsto_nhds_unique hlim2 hlim, tsum_congr hrw, tsum_neg, neg_neg, tsum_mul_left,
    Summable.tsum_add ((summable_nat_add_iff 1).2 hD) ((summable_nat_add_iff 1).2 hE),
    hD.tsum_eq_zero_add, hE.tsum_eq_zero_add, hc0]
  simp only [zero_mul, zero_add]
  ring

#print axioms RM10_T_abel_identity
