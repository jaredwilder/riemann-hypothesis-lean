import Mathlib

set_option maxHeartbeats 4000000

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

theorem tele_tsum {E : Type*} [NormedAddCommGroup E] (f : ℕ → E) (l : E)
    (hs : Summable (fun n => f n - f (n+1))) (h : Tendsto f atTop (𝓝 l)) :
    ∑' n, (f n - f (n+1)) = f 0 - l := by
  have h1 := hs.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n => ∑ i ∈ Finset.range n, (f i - f (i+1))) atTop (𝓝 (f 0 - l)) := by
    simp_rw [Finset.sum_range_sub']; exact tendsto_const_nhds.sub h
  exact tendsto_nhds_unique h1 h2

theorem rpow_tend_zero (N : ℕ) (hN : 1 ≤ N) (σ : ℝ) (hσ : 0 < σ) :
    Tendsto (fun k : ℕ => ((N:ℝ) + k) ^ (-σ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => ((N:ℝ) + k)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_neg_atTop hσ).comp h1

theorem tele_real (N : ℕ) (hN : 1 ≤ N) (σ : ℝ) (hσ : 0 < σ) :
    Summable (fun k : ℕ => ((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ)) ∧
    ∑' k : ℕ, (((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ)) = (N:ℝ) ^ (-σ) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hnn : ∀ k : ℕ, 0 ≤ ((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ) := by
    intro k
    have : ((N:ℝ) + (k+1:ℕ)) ^ (-σ) ≤ ((N:ℝ) + k) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
    linarith
  have hsum : Summable (fun k : ℕ => ((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ)) := by
    apply summable_of_sum_range_le hnn (c := (N:ℝ) ^ (-σ))
    intro n
    have := Finset.sum_range_sub' (fun k : ℕ => ((N:ℝ) + k) ^ (-σ)) n
    rw [this]
    simp only [Nat.cast_zero, add_zero, sub_le_self_iff]
    positivity
  refine ⟨hsum, ?_⟩
  have := tele_tsum (fun k : ℕ => ((N:ℝ) + k) ^ (-σ)) 0 hsum (rpow_tend_zero N hN σ hσ)
  simpa using this

noncomputable def emTail (N : ℕ) (s : ℂ) : ℂ := ∑' k : ℕ, emD ((N:ℝ) + k) s

theorem emD_shift_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) (k : ℕ) :
    ‖emD ((N:ℝ) + k) s‖ ≤ ‖s‖ / s.re * (((N:ℝ) + k) ^ (-s.re) - ((N:ℝ) + (k+1:ℕ)) ^ (-s.re)) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h := emD_bound_tele ((N:ℝ) + k) (by positivity) s hs0 hs
  refine h.trans (le_of_eq ?_)
  push_cast
  rw [show (N:ℝ) + (k + 1) = (N:ℝ) + k + 1 by ring]
  field_simp

theorem emTail_summable (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    Summable (fun k : ℕ => emD ((N:ℝ) + k) s) :=
  Summable.of_norm_bounded ((tele_real N hN s.re hs0).1.mul_left (‖s‖ / s.re))
    (emD_shift_bound N hN s hs0 hs)

/-- R2: the tail bound. -/
theorem emTail_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail N s‖ ≤ ‖s‖ * (N:ℝ) ^ (-s.re) / s.re := by
  have ht := tele_real N hN s.re hs0
  unfold emTail
  refine (norm_tsum_le_tsum_norm (emTail_summable N hN s hs0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum (emD_shift_bound N hN s hs0 hs) (emTail_summable N hN s hs0 hs).norm
    (ht.1.mul_left _)).trans (le_of_eq ?_)
  rw [tsum_mul_left, ht.2]; ring

noncomputable def emMain (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1) - emTail N s

theorem em_of_one_lt (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs : 1 < s.re) :
    riemannZeta s = emMain N s := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  set f : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) ^ s with hf
  have hfs : Summable f := by
    have := (Complex.summable_one_div_nat_cpow.2 hs)
    exact (summable_nat_add_iff 1).2 this |>.congr (fun n => by simp [hf])
  have hz : riemannZeta s = ∑' n, f n := zeta_eq_tsum_one_div_nat_add_one_cpow hs
  have hsplit := hfs.sum_add_tsum_nat_add N
  set B : ℕ → ℂ := fun k => ((((N:ℝ) + k + 1 : ℝ)) : ℂ) ^ (-s) with hB
  have hBf : ∀ k : ℕ, B k = f (k + N) := by
    intro k
    simp only [hB, hf]
    rw [Complex.cpow_neg]; push_cast; rw [one_div]; ring_nf
  have hBs : Summable B := ((summable_nat_add_iff N).2 hfs).congr (fun k => (hBf k).symm)
  set g : ℕ → ℂ := fun k => ((((N:ℝ) + k : ℝ)) : ℂ) ^ (1 - s) / (s - 1) with hg
  have hD : ∀ k : ℕ, emD ((N:ℝ) + k) s = (g k - g (k+1)) - B k := by
    intro k
    simp only [emD, hg, hB]
    push_cast
    rw [sub_div]; ring_nf
  have hDs := emTail_summable N hN s hs0 hs1
  have hAs : Summable (fun k => g k - g (k+1)) :=
    (hDs.add hBs).congr (fun k => by rw [hD k]; ring)
  have hgt : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have e : ∀ k : ℕ, ‖g k‖ = ((N:ℝ) + k) ^ (-(s.re - 1)) / ‖s - 1‖ := by
      intro k
      simp only [hg]
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      congr 2; simp
    simp_rw [e]
    have := (rpow_tend_zero N hN (s.re - 1) (by linarith)).div_const ‖s - 1‖
    simpa using this
  have hA := tele_tsum g 0 hAs hgt
  have hT : emTail N s = (∑' k, (g k - g (k+1))) - ∑' k, B k := by
    unfold emTail
    rw [← hAs.tsum_sub hBs]
    exact tsum_congr hD
  have hBsum : ∑' k, B k = ∑' k, f (k + N) := tsum_congr hBf
  unfold emMain
  rw [hT, hA, hBsum, hz]
  simp only [hg, sub_zero]
  push_cast
  simp only [add_zero]
  linear_combination (-1 : ℂ) * hsplit
theorem halfplane_ne_one_preconnected : IsPreconnected ({s : ℂ | 0 < s.re} \ {1}) := by
  have hA : IsPreconnected {z : ℂ | 0 < z.re ∧ 0 < z.im} :=
    (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected)
  have hB : IsPreconnected {z : ℂ | 0 < z.re ∧ z.im < 0} :=
    (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected)
  have hC : IsPreconnected {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected)
  have hD : IsPreconnected {z : ℂ | 1 < z.re} := (convex_halfSpace_re_gt 1).isPreconnected
  have hCA := hC.union (1/2 + Complex.I) (by norm_num) (by norm_num) hA
  have hCAB := hCA.union (1/2 - Complex.I) (Or.inl (by norm_num)) (by norm_num) hB
  have hall := hCAB.union (2 + Complex.I) (by simp only [Set.mem_union, Set.mem_setOf_eq]; norm_num) (by norm_num) hD
  convert hall using 1
  ext z
  simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff, Set.mem_union]
  constructor
  · rintro ⟨h0, h1⟩
    rcases lt_trichotomy z.re 1 with h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨h0, h⟩))
    · rcases lt_trichotomy z.im 0 with i | i | i
      · exact Or.inl (Or.inr ⟨h0, i⟩)
      · exact absurd (Complex.ext (by simpa using h) (by simpa using i)) h1
      · exact Or.inl (Or.inl (Or.inr ⟨h0, i⟩))
    · exact Or.inr h
  · rintro (((⟨h0, h⟩ | ⟨h0, h⟩) | ⟨h0, h⟩) | h)
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨by linarith, fun e => by rw [e] at h; simp at h⟩

theorem emTail_diff (N : ℕ) (hN : 1 ≤ N) : DifferentiableOn ℂ (emTail N) ({s : ℂ | 0 < s.re} \ {1}) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  intro z hz
  have hz0 : 0 < z.re := hz.1
  have hz1 : z ≠ 1 := hz.2
  set δ := z.re / 2
  set R := ‖z‖ + 1
  set U : Set ℂ := {s | δ < s.re ∧ ‖s‖ < R} \ {1}
  have hU : IsOpen U := ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)).sdiff isClosed_singleton
  have hzU : z ∈ U := ⟨⟨by simp only [δ]; linarith, by simp only [R]; linarith⟩, hz1⟩
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hsum : Summable (fun k : ℕ => R * ((k : ℝ) + 1) ^ (-(δ + 1))) := by
    apply Summable.mul_left
    have h := (Real.summable_nat_rpow (p := -(δ + 1))).2 (by linarith)
    have := (summable_nat_add_iff 1).2 h
    simpa using this
  have hd : DifferentiableOn ℂ (emTail N) U := by
    apply differentiableOn_tsum_of_summable_norm hsum
    · intro k s hs
      have hs1 : s ≠ 1 := hs.2
      have hpos : (0:ℝ) < (N:ℝ) + k := by positivity
      have hpos1 : (0:ℝ) < (N:ℝ) + k + 1 := by positivity
      unfold emD
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.sub
      · refine DifferentiableAt.div ?_ (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.2 hs1)
        · apply DifferentiableAt.sub
          · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow
              (Or.inl (by exact_mod_cast hpos.ne'))
          · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow
              (Or.inl (by exact_mod_cast hpos1.ne'))
      · exact (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast hpos1.ne'))
    · exact hU
    · intro k s hs
      have hsre : δ < s.re := hs.1.1
      have hR : ‖s‖ < R := hs.1.2
      have hpos : (0:ℝ) < (N:ℝ) + k := by positivity
      refine (emD_bound_pt ((N:ℝ) + k) hpos s (by linarith) hs.2).trans ?_
      have e1 : ((N:ℝ) + k) ^ (-(s.re + 1)) ≤ ((N:ℝ) + k) ^ (-(δ + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) (by linarith)
      have e2 : ((N:ℝ) + k) ^ (-(δ + 1)) ≤ ((k:ℝ) + 1) ^ (-(δ + 1)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have hp : 0 ≤ ((N:ℝ) + k) ^ (-(s.re + 1)) := by positivity
      calc ‖s‖ * ((N:ℝ) + k) ^ (-(s.re + 1)) ≤ R * ((N:ℝ) + k) ^ (-(s.re + 1)) := by gcongr
        _ ≤ R * ((k:ℝ) + 1) ^ (-(δ + 1)) := by
          have : 0 ≤ R := le_trans (norm_nonneg _) hR.le
          gcongr; exact e1.trans e2
  exact ((hd z hzU).differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

/-- R1: first-order Euler–Maclaurin on Re s > 0, s ≠ 1. -/
theorem zeta_euler_maclaurin (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)
      - ∑' k : ℕ, emD ((N:ℝ) + k) s := by
  have hU : IsOpen ({s : ℂ | 0 < s.re} \ {1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hg : AnalyticOnNhd ℂ (emMain N) ({s : ℂ | 0 < s.re} \ {1}) := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    have hz1 : z ≠ 1 := hz.2
    have hN0 : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have dS : DifferentiableAt ℂ (fun s : ℂ => ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s) z := by
      apply DifferentiableAt.fun_sum
      intro n _
      apply DifferentiableAt.div (differentiableAt_const _)
      · exact differentiableAt_id.const_cpow (Or.inl (by
          have : (0:ℝ) < (n:ℝ) + 1 := by positivity
          exact_mod_cast this.ne'))
      · intro h
        rw [Complex.cpow_eq_zero_iff] at h
        have hn : ((n:ℂ) + 1) ≠ 0 := by
          have : (0:ℝ) < (n:ℝ) + 1 := by positivity
          exact_mod_cast this.ne'
        exact hn h.1
    have dP : DifferentiableAt ℂ (fun s : ℂ => (N : ℂ) ^ (1 - s) / (s - 1)) z :=
      (((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl hN0)).div
        (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.2 hz1)
    have dT : DifferentiableAt ℂ (emTail N) z :=
      (emTail_diff N hN z hz).differentiableAt (hU.mem_nhds hz)
    exact ((dS.add dP).sub dT).differentiableWithinAt
  have hf : AnalyticOnNhd ℂ riemannZeta ({s : ℂ | 0 < s.re} \ {1}) := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    exact (differentiableAt_riemannZeta hz.2).differentiableWithinAt
  have hev : Filter.EventuallyEq (nhds (2:ℂ)) riemannZeta (emMain N) := by
    have : ∀ᶠ z in nhds (2 : ℂ), 1 < z.re :=
      (Complex.continuous_re.tendsto (2 : ℂ)).eventually
        (lt_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))
    filter_upwards [this] with z hz
    exact em_of_one_lt N hN z hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg halfplane_ne_one_preconnected
    (show (2:ℂ) ∈ ({s : ℂ | 0 < s.re} \ {1}) from ⟨by simp, by norm_num⟩) hev ⟨h0, h1⟩

/-- R4: the certified-check criterion. -/
theorem zeta_ne_zero_of_main_gt (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s‖ * (N:ℝ) ^ (-s.re) / s.re <
      ‖∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)‖) :
    riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin N hN s h0 h1
  rw [hz] at e
  have hb := emTail_bound N hN s h0 h1
  have : ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1) = emTail N s := by
    unfold emTail; linear_combination -e
  rw [this] at h
  linarith

theorem emD_bound_strict (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ < ‖s‖ * ((a ^ (-s.re) - (a + 1) ^ (-s.re)) / s.re) := by
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at hs0)
  rw [emD_integral a ha s hs, norm_mul]
  apply mul_lt_mul_of_pos_left _ hsn
  have hc1 : ContinuousOn (fun u : ℝ => (u - a) * u ^ (-(s.re + 1))) (Set.Icc a (a+1)) := by
    intro u hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact ((continuousAt_id.sub continuousAt_const).mul
      (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne'))).continuousWithinAt
  have hc2 : ContinuousOn (fun u : ℝ => u ^ (-(s.re + 1))) (Set.Icc a (a+1)) := by
    intro u hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne')).continuousWithinAt
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1))
    (g := fun u : ℝ => (u - a) * u ^ (-(s.re + 1))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hu.1])]
      have : (-s - 1).re = -(s.re + 1) := by simp; ring
      rw [this]))
    (hc1.intervalIntegrable_of_Icc (by linarith))
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (show a < a + 1 by linarith) hc1 hc2
    (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      have hp : 0 ≤ u ^ (-(s.re + 1)) := by positivity
      nlinarith [hu.2])
    ⟨a, ⟨le_rfl, by linarith⟩, by simp; positivity⟩
  refine lt_of_le_of_lt hle (lt_of_lt_of_le hlt (le_of_eq ?_))
  rw [integral_rpow (Or.inr ⟨by linarith, by
    rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)]
  have : -(s.re + 1) + 1 = -s.re := by ring
  rw [this]
  field_simp
  ring

theorem emTail_bound_strict (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail N s‖ < ‖s‖ * (N:ℝ) ^ (-s.re) / s.re := by
  have ht := tele_real N hN s.re hs0
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  unfold emTail
  refine lt_of_le_of_lt (norm_tsum_le_tsum_norm (emTail_summable N hN s hs0 hs).norm) ?_
  have h0 : ‖emD ((N:ℝ) + (0:ℕ)) s‖ <
      ‖s‖ / s.re * (((N:ℝ) + (0:ℕ)) ^ (-s.re) - ((N:ℝ) + (0+1:ℕ)) ^ (-s.re)) := by
    have := emD_bound_strict ((N:ℝ) + (0:ℕ)) (by simp; linarith) s hs0 hs
    refine this.trans_le (le_of_eq ?_)
    push_cast; ring_nf
  refine lt_of_lt_of_le (Summable.tsum_lt_tsum (i := 0) (emD_shift_bound N hN s hs0 hs) h0
    (emTail_summable N hN s hs0 hs).norm (ht.1.mul_left _)) (le_of_eq ?_)
  rw [tsum_mul_left, ht.2]; ring

/-- R3 (general form): ζ(s) ≠ 0 when 0 < Re s, s ≠ 1 and ‖s - 1‖ ≤ Re s. -/
theorem zeta_ne_zero_of_norm_sub_one_le (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s - 1‖ ≤ s.re) : riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin 1 le_rfl s h0 h1
  rw [hz] at e
  have hb := emTail_bound_strict 1 le_rfl s h0 h1
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hT : emTail 1 s = s / (s - 1) := by
    unfold emTail
    simp only [Nat.cast_one] at e ⊢
    simp at e
    have eT : ∑' (k : ℕ), emD (1 + (k:ℝ)) s = 1 + (s - 1)⁻¹ := by linear_combination e
    rw [eT, eq_div_iff hs1]
    field_simp
    ring
  rw [hT, norm_div] at hb
  simp at hb
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.2 hs1
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at h0)
  rw [div_lt_div_iff₀ hn1 h0] at hb
  nlinarith

/-- R3 (THE CARVE): a parabola-shaped zero-free region inside Q. -/
theorem zeta_ne_zero_parabola (s : ℂ) (h1 : 1 / 2 < s.re) (h2 : s.re < 1)
    (h3 : s.im ^ 2 ≤ 2 * s.re - 1) : riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_norm_sub_one_le s (by linarith) hs1
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hn := norm_nonneg (s - 1)
  nlinarith

end EM

open Complex

theorem zeta_growth_raw (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 1 + 1 / ‖s - 1‖ + ‖s‖ / s.re := by
  have h := EM.zeta_euler_maclaurin 1 le_rfl s h0 h1
  have ht := EM.emTail_bound 1 le_rfl s h0 h1
  have he : EM.emTail 1 s = ∑' k : ℕ, EM.emD (((1:ℕ):ℝ) + k) s := rfl
  rw [h, ← he]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_one, Nat.cast_zero, zero_add,
    one_cpow, div_one] at ht ⊢
  simp only [Real.one_rpow, mul_one] at ht
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  calc ‖1 + 1 / (s - 1) - EM.emTail 1 s‖ ≤ ‖(1:ℂ)‖ + ‖1 / (s - 1)‖ + ‖EM.emTail 1 s‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ 1 + 1 / ‖s - 1‖ + ‖s‖ / s.re := by
        rw [norm_one, norm_div, norm_one]; linarith

theorem zeta_two_line_lower (γ : ℝ) :
    2 - Real.pi ^ 2 / 6 ≤ ‖riemannZeta (2 + (γ:ℂ) * I)‖ := by
  set s : ℂ := 2 + (γ:ℂ) * I with hsdef
  have hre : s.re = 2 := by simp [hsdef]
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow (s := s) (by rw [hre]; norm_num)
  have hnorm : ∀ n : ℕ, ‖1 / ((n:ℂ) + 1 + 1) ^ s‖ = 1 / ((n:ℝ) + 2) ^ (2:ℝ) := by
    intro n
    have : ((n:ℂ) + 1 + 1) = (((n:ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hre]
  have hS : HasSum (fun n : ℕ => 1 / ((n:ℝ) + 2) ^ (2:ℝ)) (Real.pi ^ 2 / 6 - 1) := by
    have h2 := hasSum_zeta_two
    rw [← hasSum_nat_add_iff' 2] at h2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one] at h2
    norm_num at h2
    convert h2 using 1
    funext n; rw [Real.rpow_two, one_div]
  have hsum : Summable (fun n : ℕ => 1 / ((n:ℂ) + 1 + 1) ^ s) := by
    refine Summable.of_norm ?_
    simp_rw [hnorm]; exact hS.summable
  have hsplit := hsum.tsum_eq_zero_add
  have hsum0 : Summable (fun n : ℕ => 1 / ((n:ℂ) + 1) ^ s) := by
    exact (summable_nat_add_iff 1).mp (by simpa using hsum)
  rw [hz, hsum0.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, one_cpow, div_one, Nat.cast_add, Nat.cast_one]
  have hb : ‖∑' n : ℕ, 1 / ((n:ℂ) + 1 + 1) ^ s‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    refine (norm_tsum_le_tsum_norm (by simp_rw [hnorm]; exact hS.summable)).trans (le_of_eq ?_)
    simp_rw [hnorm]; exact hS.tsum_eq
  have := norm_sub_norm_le (1:ℂ) (-(∑' n : ℕ, 1 / ((n:ℂ) + 1 + 1) ^ s))
  rw [norm_one, norm_neg, sub_neg_eq_add] at this
  linarith

noncomputable def gz : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1

lemma gz_of_ne {z : ℂ} (h : z ≠ 1) : gz z = (z - 1) * riemannZeta z := by
  simp [gz, Function.update_of_ne h]

lemma gz_one : gz 1 = 1 := by simp [gz]

lemma gz_eventually {z : ℂ} (h : z ≠ 1) :
    gz =ᶠ[nhds z] (fun s => (s - 1) * riemannZeta s) := by
  filter_upwards [isOpen_compl_singleton.mem_nhds h] with w hw
  exact gz_of_ne hw

lemma gz_diffAt_ne {z : ℂ} (h : z ≠ 1) : DifferentiableAt ℂ gz z := by
  refine ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta h)).congr_of_eventuallyEq
    (gz_eventually h)

lemma gz_differentiable : Differentiable ℂ gz := by
  intro z
  by_cases h : z = 1
  · subst h
    have hc : ContinuousAt gz 1 := by
      unfold gz
      rw [continuousAt_update_same]
      exact riemannZeta_residue_one
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hc).differentiableAt
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact gz_diffAt_ne hw
  · exact gz_diffAt_ne h

lemma gz_logderiv {z : ℂ} (h : z ≠ 1) (hz : riemannZeta z ≠ 0) :
    -deriv gz z / gz z = -deriv riemannZeta z / riemannZeta z - 1 / (z - 1) := by
  rw [(gz_eventually h).deriv_eq, gz_of_ne h]
  have hd : deriv (fun s => (s - 1) * riemannZeta s) z = riemannZeta z + (z - 1) * deriv riemannZeta z := by
    have h0 : HasDerivAt (fun s : ℂ => s - 1) 1 z := (hasDerivAt_id z).sub_const 1
    have := h0.mul (differentiableAt_riemannZeta h).hasDerivAt
    have h2 : HasDerivAt (fun s => (s - 1) * riemannZeta s)
        (1 * riemannZeta z + (z - 1) * deriv riemannZeta z) z := this
    rw [h2.deriv]; ring
  rw [hd]
  have h1 : z - 1 ≠ 0 := sub_ne_zero.mpr h
  field_simp
  ring

lemma gz_zero {w : ℂ} (h : gz w = 0) : w ≠ 1 ∧ riemannZeta w = 0 := by
  have hw : w ≠ 1 := by rintro rfl; simp [gz_one] at h
  refine ⟨hw, ?_⟩
  rw [gz_of_ne hw] at h
  rcases mul_eq_zero.mp h with h' | h'
  · exact absurd (sub_eq_zero.mp h') hw
  · exact h'

/-- Landau / Borel–Carathéodory local zero-sum lemma (Titchmarsh §3.9 Lemma α, general radii),
  stated for an arbitrary analytic function on a closed disk; no zeta in it. Keeps the
  (nonnegative) zero terms: either all dropped, or one kept. -/
def LandauLemma : Prop :=
  ∀ r1 r2 R : ℝ, 0 < r1 → r1 < r2 → r2 < R → ∃ K : ℝ, ∀ (f : ℂ → ℂ) (s0 : ℂ) (M : ℝ),
    AnalyticOnNhd ℂ f (Metric.closedBall s0 R) → f s0 ≠ 0 →
    (∀ w ∈ Metric.closedBall s0 R, ‖f w‖ ≤ Real.exp M * ‖f s0‖) →
    ∀ z : ℂ, ‖z - s0‖ ≤ r1 → (∀ w ∈ Metric.closedBall s0 r2, f w = 0 → w.re < z.re) →
      (-deriv f z / f z).re ≤ K * (M + 1) ∧
      ∀ ρ ∈ Metric.closedBall s0 r2, f ρ = 0 →
        (-deriv f z / f z).re ≤ K * (M + 1) - (1 / (z - ρ)).re

lemma gz_disk_bound (γ : ℝ) (hγ : 2 ≤ |γ|) :
    ∀ w ∈ Metric.closedBall ((2:ℂ) + (γ:ℂ) * I) (9/5),
      ‖gz w‖ ≤ Real.exp (Real.log (250 * |γ|)) * ‖gz ((2:ℂ) + (γ:ℂ) * I)‖ := by
  intro w hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  set s0 : ℂ := (2:ℂ) + (γ:ℂ) * I with hs0
  have hγ0 : 0 < |γ| := by linarith
  rw [Real.exp_log (by positivity)]
  have hre := Complex.abs_re_le_norm (w - s0)
  have him := Complex.abs_im_le_norm (w - s0)
  have hre' : (w - s0).re = w.re - 2 := by simp [hs0]
  have him' : (w - s0).im = w.im - γ := by simp [hs0]
  rw [hre'] at hre; rw [him'] at him
  have hwre1 : 1/5 ≤ w.re := by have := (abs_le.mp (hre.trans hw)).1; linarith
  have hwim : 1/5 ≤ |w.im| := by
    have h1 : |γ| ≤ |w.im| + |w.im - γ| := by
      have := abs_sub_abs_le_abs_sub γ w.im
      rw [abs_sub_comm γ w.im] at this; linarith
    linarith
  have hw1 : w ≠ 1 := by
    intro h; rw [h] at hwim; simp at hwim; linarith
  have hnw : ‖w‖ ≤ |γ| + 4 := by
    have h1 : ‖w‖ ≤ ‖s0‖ + ‖w - s0‖ := by
      have := norm_add_le s0 (w - s0); simpa using this
    have h2 : ‖s0‖ ≤ 2 + |γ| := by
      rw [hs0]; refine (norm_add_le _ _).trans ?_
      simp
    linarith
  have hwm1 : 1/5 ≤ ‖w - 1‖ := by
    have := Complex.abs_im_le_norm (w - 1); simp at this; linarith
  have hwm1' : ‖w - 1‖ ≤ |γ| + 5 := by
    have := norm_sub_le w 1; rw [norm_one] at this; linarith
  have hz := zeta_growth_raw w (by linarith) hw1
  have hz2 : ‖riemannZeta w‖ ≤ 5 * |γ| + 26 := by
    have a : 1 / ‖w - 1‖ ≤ 5 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have b : ‖w‖ / w.re ≤ 5 * (|γ| + 4) := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ ‖w‖ := norm_nonneg _
      nlinarith
    linarith
  have hg : ‖gz w‖ ≤ (|γ| + 5) * (5 * |γ| + 26) := by
    rw [gz_of_ne hw1, norm_mul]
    exact mul_le_mul hwm1' hz2 (norm_nonneg _) (by linarith)
  have hs01 : s0 ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp [hs0] at this; rw [this] at hγ; simp at hγ; linarith
  have hlow := zeta_two_line_lower γ
  have hpi := Real.pi_lt_d2
  have hc : (0.346:ℝ) ≤ 2 - Real.pi ^ 2 / 6 := by nlinarith [Real.pi_pos]
  have hn1 : |γ| ≤ ‖s0 - 1‖ := by
    have := Complex.abs_im_le_norm (s0 - 1); simpa [hs0] using this
  have hgs0 : |γ| * 0.346 ≤ ‖gz s0‖ := by
    rw [gz_of_ne hs01, norm_mul]
    exact mul_le_mul hn1 (hc.trans hlow) (by norm_num) (norm_nonneg _)
  calc ‖gz w‖ ≤ (|γ| + 5) * (5 * |γ| + 26) := hg
    _ ≤ 250 * |γ| * (|γ| * 0.346) := by nlinarith
    _ ≤ 250 * |γ| * ‖gz s0‖ := by gcongr

noncomputable def zH (s : ℂ) : ℂ :=
  ((s - 1) * (completedRiemannZeta₀ s - 1 / s) + 1) / Complex.Gammaℝ s

lemma gammaR_diffAt {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Complex.Gammaℝ s := by
  have h1 : DifferentiableAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) s :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (s / 2)) s := by
    refine DifferentiableAt.comp (g := Complex.Gamma) (f := fun s : ℂ => s / 2) s ?_ (by fun_prop)
    refine Complex.differentiableAt_Gamma _ (fun m hm => ?_)
    have := congrArg Complex.re hm
    simp at this
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have e : Complex.Gammaℝ = fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) :=
    funext Complex.Gammaℝ_def
  rw [e]; exact h1.mul h2

lemma zH_diffOn : DifferentiableOn ℂ zH {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs'
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold zH
  refine DifferentiableAt.div ?_ (gammaR_diffAt hs') (Complex.Gammaℝ_ne_zero_of_re_pos hs')
  have := differentiable_completedZeta₀ s
  fun_prop (disch := exact hs0)

lemma zeta_eq_zH {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) : riemannZeta s = zH s / (s - 1) := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hg := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hs1' : 1 - s ≠ 0 := by intro h; apply hs1; linear_combination -h
  rw [riemannZeta_def_of_ne_zero hs0, completedRiemannZeta_eq, zH]
  field_simp
  ring

lemma zH_one : zH 1 = 1 := by simp [zH, Complex.Gammaℝ_one]

lemma zH_ne_zero_real {σ : ℝ} (h1 : 1 ≤ σ) : zH (σ:ℂ) ≠ 0 := by
  rcases h1.eq_or_lt with h | h
  · subst h; simp [zH_one]
  · intro hz
    have hre : 0 < ((σ:ℂ)).re := by simp; linarith
    have hne : (σ:ℂ) ≠ 1 := by
      intro e; have := congrArg Complex.re e; simp at this; linarith
    have := zeta_eq_zH hre hne
    rw [hz, zero_div] at this
    exact riemannZeta_ne_zero_of_one_le_re (s := (σ:ℂ)) (by simp; linarith) this

lemma zH_deriv_cont : ContinuousOn (deriv zH) {s : ℂ | 0 < s.re} := by
  have hop : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  exact ((zH_diffOn.analyticOnNhd hop).deriv).continuousOn

lemma neg_logderiv_eq {σ : ℝ} (h1 : 1 < σ) :
    -deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)
      = 1 / ((σ:ℂ) - 1) - deriv zH (σ:ℂ) / zH (σ:ℂ) := by
  have hre : 0 < ((σ:ℂ)).re := by simp; linarith
  have hne : (σ:ℂ) - 1 ≠ 0 := by
    intro e; have := congrArg Complex.re e; simp at this; linarith
  have hzH : zH (σ:ℂ) ≠ 0 := zH_ne_zero_real h1.le
  have hU : {s : ℂ | 0 < s.re ∧ s ≠ 1} ∈ nhds (σ:ℂ) := by
    have o1 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have o2 : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
    exact (o1.inter o2).mem_nhds ⟨hre, by intro e; have := congrArg Complex.re e; simp at this; linarith⟩
  have hev : riemannZeta =ᶠ[nhds (σ:ℂ)] fun s => zH s / (s - 1) := by
    filter_upwards [hU] with s hs using zeta_eq_zH hs.1 hs.2
  have hd : DifferentiableAt ℂ zH (σ:ℂ) := zH_diffOn.differentiableAt (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds hre)
  have hder : HasDerivAt (fun s => zH s / (s - 1))
      ((deriv zH (σ:ℂ) * ((σ:ℂ) - 1) - zH (σ:ℂ) * 1) / ((σ:ℂ) - 1) ^ 2) (σ:ℂ) :=
    hd.hasDerivAt.div ((hasDerivAt_id _).sub_const 1) hne
  rw [hev.deriv_eq, hder.deriv, hev.eq_of_nhds]
  field_simp
  ring

theorem zetaHyp1_proof : ∃ C1 : ℝ, ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    (-deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)).re ≤ 1 / (σ - 1) + C1 := by
  have hK : IsCompact (Complex.ofReal '' Set.Icc (1:ℝ) 2) := isCompact_Icc.image Complex.continuous_ofReal
  have hsub : Complex.ofReal '' Set.Icc (1:ℝ) 2 ⊆ {s : ℂ | 0 < s.re} := by
    rintro _ ⟨x, hx, rfl⟩; simp; linarith [hx.1]
  have hc : ContinuousOn (fun s => deriv zH s / zH s) (Complex.ofReal '' Set.Icc (1:ℝ) 2) := by
    refine ContinuousOn.div (zH_deriv_cont.mono hsub) ((zH_diffOn.continuousOn).mono hsub) ?_
    rintro _ ⟨x, hx, rfl⟩; exact zH_ne_zero_real hx.1
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨M, fun σ h1 h2 => ?_⟩
  rw [neg_logderiv_eq h1]
  have hb := hM (σ:ℂ) ⟨σ, ⟨h1.le, h2⟩, rfl⟩
  have hre : (deriv zH (σ:ℂ) / zH (σ:ℂ)).re ≥ -M := by
    have := Complex.abs_re_le_norm (deriv zH (σ:ℂ) / zH (σ:ℂ))
    have := neg_abs_le (deriv zH (σ:ℂ) / zH (σ:ℂ)).re
    linarith
  have hr : (1 / ((σ:ℂ) - 1)).re = 1 / (σ - 1) := by
    have : (1 / ((σ:ℂ) - 1)) = ((1 / (σ - 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [Complex.sub_re, hr]; linarith


open Real

theorem L1_trig' (θ : ℝ) : 0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ) := by
  rw [Real.cos_two_mul]
  nlinarith [sq_nonneg (1 + Real.cos θ)]

lemma lam_term_re (σ t : ℝ) (n : ℕ) :
    (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((σ:ℂ) + t * Complex.I) n).re
      = ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (t * Real.log n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n:ℝ) ≠ 0 := by positivity
    have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [LSeries.term_of_ne_zero hn.ne', Complex.cpow_def_of_ne_zero hnc, div_eq_mul_inv,
      ← Complex.exp_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
    rw [Complex.re_ofReal_mul, Complex.exp_re, Real.rpow_def_of_pos (by positivity)]
    simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [Real.cos_neg]
    ring_nf


lemma neg_logderiv_re (σ t : ℝ) (hσ : 1 < σ) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (t * Real.log n)) ∧
    (-deriv riemannZeta ((σ:ℂ) + t * Complex.I) / riemannZeta ((σ:ℂ) + t * Complex.I)).re
      = ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (t * Real.log n) := by
  have hre : 1 < ((σ:ℂ) + t * Complex.I).re := by simpa using hσ
  have hs := ArithmeticFunction.LSeriesSummable_vonMangoldt hre
  have hsum : Summable (fun n : ℕ => (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((σ:ℂ) + t * Complex.I) n).re) :=
    hs.mapL Complex.reCLM
  simp_rw [lam_term_re] at hsum
  refine ⟨hsum, ?_⟩
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre, LSeries,
    Complex.re_tsum hs]
  exact tsum_congr (fun n => lam_term_re σ t n)

theorem logderiv_341 {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)).re
      + 4 * (-deriv riemannZeta ((σ:ℂ) + t * Complex.I) / riemannZeta ((σ:ℂ) + t * Complex.I)).re
      + (-deriv riemannZeta ((σ:ℂ) + (2*t:ℝ) * Complex.I) / riemannZeta ((σ:ℂ) + (2*t:ℝ) * Complex.I)).re := by
  have h0 := neg_logderiv_re σ 0 hσ
  have h1 := neg_logderiv_re σ t hσ
  have h2 := neg_logderiv_re σ (2*t) hσ
  simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_mul, Real.cos_zero, mul_one] at h0
  rw [h0.2, h1.2, h2.2, ← tsum_mul_left, ← tsum_mul_left,
    ← (h0.1.mul_left 3).tsum_add (h1.1.mul_left 4),
    ← ((h0.1.mul_left 3).add (h1.1.mul_left 4)).tsum_add h2.1]
  refine tsum_nonneg (fun n => ?_)
  have hc := L1_trig' (t * Real.log n)
  have hp : 0 ≤ ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have : 3 * (ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ))
      + 4 * (ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (t * Real.log n))
      + ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (2 * t * Real.log n)
      = (ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ)) * (3 + 4 * Real.cos (t * Real.log n) + Real.cos (2 * (t * Real.log n))) := by
    rw [show 2 * t * Real.log n = 2 * (t * Real.log n) by ring]; ring
  show 0 ≤ 3 * (ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ))
      + 4 * (ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (t * Real.log n))
      + ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (2 * t * Real.log n)
  rw [this]; exact mul_nonneg hp hc


def ZetaHyp1 : Prop := ∃ C1 : ℝ, ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
  (-deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)).re ≤ 1 / (σ - 1) + C1

def ZetaHyp3 : Prop := ∃ C : ℝ, ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ β : ℝ, 1 < σ → σ ≤ 2 → β < σ →
  riemannZeta ((β:ℂ) + (γ:ℂ) * Complex.I) = 0 →
  (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
    ≤ C * Real.log |γ| - 1 / (σ - β)

def ZetaHyp3b : Prop := ∃ C : ℝ, ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
  (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
    ≤ C * Real.log |γ|

theorem zeta_zero_free_of_hyp (H1 : ZetaHyp1) (H3 : ZetaHyp3) (H3b : ZetaHyp3b) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 2 ≤ |t| → 1 - c / Real.log |t| < σ →
      riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  obtain ⟨C1, h1⟩ := H1
  obtain ⟨C3, h3⟩ := H3
  obtain ⟨C4, h4⟩ := H3b
  set K : ℝ := 6 * |C1| + 4 * |C3| + 2 * |C4| + 1 with hK
  have hK1 : 1 ≤ K := by
    have := abs_nonneg C1; have := abs_nonneg C3; have := abs_nonneg C4; linarith
  have hKpos : 0 < K := by linarith
  refine ⟨1 / (14 * K), by positivity, ?_⟩
  intro β t ht hβ hz
  have hlog2 : (1:ℝ)/2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hL2 : Real.log 2 ≤ Real.log |t| := Real.log_le_log (by norm_num) ht
  set L := Real.log |t| with hL
  have hLpos : 0 < L := by linarith
  by_cases hb1 : 1 ≤ β
  · exact riemannZeta_ne_zero_of_one_le_re (s := (β:ℂ) + (t:ℂ) * Complex.I) (by simpa using hb1) hz
  push Not at hb1
  set a : ℝ := 1 / (2 * K * L) with ha
  have hapos : 0 < a := by positivity
  have hKL : 0 < K * L := by positivity
  have hσ1 : 1 < 1 + a := by linarith
  have hale : a ≤ 1 := by
    rw [ha, div_le_one (by positivity)]; nlinarith
  set σ : ℝ := 1 + a with hσ
  have hσ2 : σ ≤ 2 := by linarith
  have hβσ : β < σ := by linarith
  have e3 := logderiv_341 (σ := σ) (by linarith) t
  have hA := h1 σ (by linarith) hσ2
  have hB := h3 t ht σ β (by linarith) hσ2 hβσ hz
  have ht2 : 2 ≤ |2 * t| := by rw [abs_mul]; norm_num; linarith
  have hD := h4 (2*t) ht2 σ (by linarith) hσ2
  have hlog2t : Real.log |2 * t| ≤ 2 * L := by
    rw [abs_mul, Real.log_mul (by norm_num) (by positivity)]
    have : |(2:ℝ)| = 2 := by norm_num
    rw [this]; linarith
  have hsub : σ - 1 = a := by rw [hσ]; ring
  have hinv : 1 / (σ - 1) = 2 * K * L := by rw [hsub, ha]; field_simp
  rw [hinv] at hA
  have hd : 0 < σ - β := by linarith
  have hC1 : C1 ≤ 2 * |C1| * L := by
    have := le_abs_self C1; have := abs_nonneg C1; nlinarith
  have hC3 : C3 * L ≤ |C3| * L := mul_le_mul_of_nonneg_right (le_abs_self C3) hLpos.le
  have hC4 : C4 * Real.log |2 * t| ≤ |C4| * (2 * L) := by
    calc C4 * Real.log |2 * t| ≤ |C4| * Real.log |2 * t| :=
          mul_le_mul_of_nonneg_right (le_abs_self C4) (by linarith [Real.log_nonneg (show (1:ℝ) ≤ |2*t| by linarith)])
      _ ≤ |C4| * (2 * L) := mul_le_mul_of_nonneg_left hlog2t (abs_nonneg _)
  have hKe : K * L = 6 * |C1| * L + 4 * |C3| * L + 2 * |C4| * L + L := by rw [hK]; ring
  have hq : 4 * (1 / (σ - β)) ≤ 7 * K * L := by nlinarith
  have hqd : 4 ≤ 7 * K * L * (σ - β) := by
    have h1' : (1 / (σ - β)) * (σ - β) = 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right hq hd.le]
  have hx : 1 / (14 * K) / L = 1 / (14 * K * L) := by field_simp
  rw [hx] at hβ
  have hlt : σ - β < 4 / (7 * K * L) := by
    have : 4 / (7 * K * L) = 1 / (2 * K * L) + 1 / (14 * K * L) := by field_simp; norm_num
    rw [this]; linarith
  rw [lt_div_iff₀ (by positivity)] at hlt
  nlinarith


theorem zeta_zero_free_region_of_hyp3 (H3 : ZetaHyp3) (H3b : ZetaHyp3b) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 2 ≤ |t| → 1 - c / Real.log |t| < σ →
      riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 :=
  zeta_zero_free_of_hyp zetaHyp1_proof H3 H3b


lemma log_bounds (γ : ℝ) (hγ : 2 ≤ |γ|) :
    1/2 ≤ Real.log |γ| ∧ Real.log (250 * |γ|) + 1 ≤ 15 * Real.log |γ| := by
  have hl2 : 1/2 ≤ Real.log |γ| := by
    have := Real.log_le_log (by norm_num) hγ
    have := Real.log_two_gt_d9; linarith
  refine ⟨hl2, ?_⟩
  have h250 : Real.log 250 < 6 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he := Real.exp_one_gt_d9
    have : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7) (by linarith : (2.7:ℝ) ≤ Real.exp 1) 6]
  rw [Real.log_mul (by norm_num) (by positivity)]
  linarith

lemma landau_zeta_core (HL : LandauLemma) : ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * I)).re ≤ C * Real.log |γ| ∧
    ∀ β : ℝ, |2 - β| ≤ 7/5 → β < σ → riemannZeta ((β:ℂ) + (γ:ℂ) * I) = 0 →
      (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * I)).re
        ≤ C * Real.log |γ| - 1 / (σ - β) := by
  obtain ⟨K, hK⟩ := HL 1 (7/5) (9/5) one_pos (by norm_num) (by norm_num)
  refine ⟨15 * |K| + 1, by positivity, ?_⟩
  intro γ hγ σ hσ1 hσ2
  set s0 : ℂ := (2:ℂ) + (γ:ℂ) * I with hs0
  set z : ℂ := (σ:ℂ) + (γ:ℂ) * I with hz
  obtain ⟨hl2, hlM⟩ := log_bounds γ hγ
  have hγ0 : 0 < |γ| := by linarith
  have hgs0 : gz s0 ≠ 0 := by
    have := gz_disk_bound γ hγ s0 (Metric.mem_closedBall_self (by norm_num))
    intro h; rw [h] at this
    have hs01 : s0 ≠ 1 := by
      intro h'; have := congrArg Complex.im h'; simp [hs0] at this; rw [this] at hγ; simp at hγ; linarith
    rw [gz_of_ne hs01] at h
    rcases mul_eq_zero.mp h with h' | h'
    · exact hs01 (sub_eq_zero.mp h')
    · exact riemannZeta_ne_zero_of_one_le_re (by simp [hs0]) h'
  have han : AnalyticOnNhd ℂ gz (Metric.closedBall s0 (9/5)) :=
    fun w _ => gz_differentiable.analyticAt w
  have hzs : z - s0 = ((σ - 2 : ℝ) : ℂ) := by rw [hz, hs0]; push_cast; ring
  have hzd : ‖z - s0‖ ≤ 1 := by
    rw [hzs, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hzre : z.re = σ := by simp [hz]
  have hzeros : ∀ w ∈ Metric.closedBall s0 (7/5), gz w = 0 → w.re < z.re := by
    intro w _ hw0
    obtain ⟨_, hzw⟩ := gz_zero hw0
    rw [hzre]
    by_contra hc
    exact riemannZeta_ne_zero_of_one_le_re (by linarith) hzw
  obtain ⟨hA, hB⟩ := hK gz s0 _ han hgs0 (gz_disk_bound γ hγ) z hzd hzeros
  have hz1 : z ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp [hz] at this; rw [this] at hγ; simp at hγ; linarith
  have hzz : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hzre]; linarith)
  have hrel := gz_logderiv hz1 hzz
  have hlog : (-deriv riemannZeta z / riemannZeta z).re = (-deriv gz z / gz z).re + (1 / (z - 1)).re := by
    rw [hrel]; simp
  have hr1 : (1 / (z - 1)).re ≤ 1/2 := by
    have h1 : |γ| ≤ ‖z - 1‖ := by
      have := Complex.abs_im_le_norm (z - 1); simpa [hz] using this
    have h2 : (1 / (z - 1)).re ≤ ‖1 / (z - 1)‖ := Complex.re_le_norm _
    rw [norm_div, norm_one] at h2
    have h3 : 1 / ‖z - 1‖ ≤ 1/2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hKM : K * (Real.log (250 * |γ|) + 1) ≤ 15 * |K| * Real.log |γ| := by
    have h0 : 0 ≤ Real.log (250 * |γ|) + 1 := by
      have := Real.log_nonneg (by nlinarith : (1:ℝ) ≤ 250 * |γ|); linarith
    calc K * (Real.log (250 * |γ|) + 1) ≤ |K| * (Real.log (250 * |γ|) + 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self K) h0
      _ ≤ |K| * (15 * Real.log |γ|) := mul_le_mul_of_nonneg_left hlM (abs_nonneg K)
      _ = 15 * |K| * Real.log |γ| := by ring
  refine ⟨?_, ?_⟩
  · rw [hlog]; nlinarith
  · intro β hβ hβσ hβz
    set ρ : ℂ := (β:ℂ) + (γ:ℂ) * I with hρ
    have hρs : ρ - s0 = ((β - 2 : ℝ) : ℂ) := by rw [hρ, hs0]; push_cast; ring
    have hρm : ρ ∈ Metric.closedBall s0 (7/5) := by
      rw [Metric.mem_closedBall, dist_eq_norm, hρs, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact hβ
    have hρ0 : gz ρ = 0 := by
      have hρ1 : ρ ≠ 1 := by
        intro h; have := congrArg Complex.im h; simp [hρ] at this; rw [this] at hγ; simp at hγ; linarith
      rw [gz_of_ne hρ1, hβz, mul_zero]
    have hb := hB ρ hρm hρ0
    have hzr : z - ρ = ((σ - β : ℝ) : ℂ) := by rw [hz, hρ]; push_cast; ring
    have hre1 : (1 / (z - ρ)).re = 1 / (σ - β) := by
      rw [hzr, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hre1] at hb
    rw [hlog]; nlinarith

theorem zetaHyp3b_of_landau (HL : LandauLemma) : ZetaHyp3b := by
  obtain ⟨C, _, hC⟩ := landau_zeta_core HL
  exact ⟨C, fun γ hγ σ h1 h2 => (hC γ hγ σ h1 h2).1⟩

theorem zetaHyp3_of_landau (HL : LandauLemma) : ZetaHyp3 := by
  obtain ⟨C, hC0, hC⟩ := landau_zeta_core HL
  refine ⟨C + 6, fun γ hγ σ β h1 h2 hβσ hβz => ?_⟩
  obtain ⟨hl2, _⟩ := log_bounds γ hγ
  obtain ⟨hA, hB⟩ := hC γ hγ σ h1 h2
  by_cases hβ : |2 - β| ≤ 7/5
  · have := hB β hβ hβσ hβz
    have : 0 ≤ 6 * Real.log |γ| := by linarith
    nlinarith
  · have hβ' : β < 3/5 := by
      by_contra hc; push_neg at hc
      exact hβ (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hpos : 0 < σ - β := by linarith
    have hinv : 1 / (σ - β) ≤ 5/2 := by
      rw [div_le_iff₀ hpos]; linarith
    nlinarith

/-- The classical de la Vallée-Poussin zero-free region, modulo ONLY the zeta-free
  Landau/Borel–Carathéodory disk lemma. -/
theorem zeta_zero_free_region_of_landau (HL : LandauLemma) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 2 ≤ |t| → 1 - c / Real.log |t| < σ →
      riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 :=
  zeta_zero_free_region_of_hyp3 (zetaHyp3_of_landau HL) (zetaHyp3b_of_landau HL)


namespace EM

/-- each Euler-Maclaurin block is a nonnegative real at real s = σ > 0 -/
theorem RM01_emD_real_nonneg (a σ : ℝ) (ha : 0 < a) (hσ : 0 < σ) (h1 : σ ≠ 1) :
    0 ≤ (emD a (σ:ℂ)).re ∧ (emD a (σ:ℂ)).im = 0 := by
  have hs : (σ:ℂ) ≠ 1 := by exact_mod_cast h1
  rw [emD_integral a ha (σ:ℂ) hs]
  have hI : (∫ u in a..(a+1), (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-(σ:ℂ) - 1))
      = ((∫ u in a..(a+1), (u - a) * u ^ (-σ - 1) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    have hu0 : 0 < u := by
      rw [Set.uIcc_of_le (by linarith)] at hu
      linarith [hu.1]
    simp only [Complex.ofReal_mul]
    congr 1
    rw [show (-(σ:ℂ) - 1) = (((-σ - 1 : ℝ)) : ℂ) by push_cast; ring]
    exact (Complex.ofReal_cpow hu0.le _).symm
  have hnn : 0 ≤ ∫ u in a..(a+1), (u - a) * u ^ (-σ - 1) := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro u hu
    exact mul_nonneg (by linarith [hu.1]) (Real.rpow_nonneg (by linarith [hu.1]) _)
  rw [hI, ← Complex.ofReal_mul]
  simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
  exact mul_nonneg hσ.le hnn

/-- W4 whole: zeta has no real zeros in (0,1); in fact ζ(σ) ≤ σ/(σ-1) < 0. -/
theorem RM01_zeta_real_unit_interval (σ : ℝ) (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta (σ : ℂ) ≠ 0 := by
  have hs1 : (σ:ℂ) ≠ 1 := by exact_mod_cast h1.ne
  have hre : 0 < (σ:ℂ).re := by simpa using h0
  have hEM := zeta_euler_maclaurin 1 le_rfl (σ:ℂ) hre hs1
  have hsum : Summable (fun k : ℕ => emD (((1:ℕ):ℝ) + k) (σ:ℂ)) := emTail_summable 1 le_rfl _ hre hs1
  have htail : 0 ≤ (∑' k : ℕ, emD (((1:ℕ):ℝ) + k) (σ:ℂ)).re := by
    rw [Complex.re_tsum hsum]
    exact tsum_nonneg (fun k => (RM01_emD_real_nonneg _ σ (by positivity) h0 h1.ne).1)
  intro hz
  have hEM' : riemannZeta (σ:ℂ) = (((1 + 1 / (σ - 1) : ℝ)) : ℂ)
      - ∑' k : ℕ, emD (((1:ℕ):ℝ) + k) (σ:ℂ) := by
    rw [hEM]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, Nat.cast_one, Complex.one_cpow, div_one]
    push_cast
    ring
  have hval : (riemannZeta (σ:ℂ)).re = 1 + 1 / (σ - 1) - (∑' k : ℕ, emD (((1:ℕ):ℝ) + k) (σ:ℂ)).re := by
    rw [hEM', Complex.sub_re, Complex.ofReal_re]
  have hneg : 1 + 1 / (σ - 1) < 0 := by
    have hc : σ - 1 < 0 := by linarith
    have : 1 / (σ - 1) < -1 := by
      rw [div_lt_iff_of_neg hc]
      linarith
    linarith
  rw [hz, Complex.zero_re] at hval
  set T := (∑' k : ℕ, emD (((1:ℕ):ℝ) + k) (σ:ℂ)).re with hT
  have key : (0:ℝ) = (1 + 1 / (σ - 1)) - T := hval
  have : (1 + 1 / (σ - 1)) - T < 0 := by linarith [htail, hneg]
  rw [← key] at this
  exact lt_irrefl 0 this

end EM


namespace EM

open Filter Topology

/-- T's remainder E: the weighted Euler–Maclaurin tail at w+1 is complex-differentiable on Re w > 0,
for any weights 0 ≤ A k ≤ K (k+1). -/
theorem RM10_T_remainder (A : ℕ → ℝ) (K : ℝ) (hA0 : ∀ k, 0 ≤ A k) (hAK : ∀ k, A k ≤ K * ((k:ℝ) + 1)) :
    DifferentiableOn ℂ (fun w : ℂ => ∑' k : ℕ, ((A k : ℝ) : ℂ) * emD ((k:ℝ) + 1) (w + 1))
      {w : ℂ | 0 < w.re} := by
  intro z hz
  have hz0 : 0 < z.re := hz
  set δ := z.re / 2
  set R := ‖z‖ + 2
  set U : Set ℂ := {s | δ < s.re ∧ ‖s‖ < ‖z‖ + 1}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hzU : z ∈ U := ⟨by simp only [δ]; linarith, by linarith⟩
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hK : 0 ≤ K := by
    have h := (hA0 0).trans (hAK 0); simp at h; exact h
  have hsum : Summable (fun k : ℕ => K * R * ((k : ℝ) + 1) ^ (-(δ + 1))) := by
    apply Summable.mul_left
    have h := (Real.summable_nat_rpow (p := -(δ + 1))).2 (by linarith)
    have := (summable_nat_add_iff 1).2 h
    simpa using this
  have hd : DifferentiableOn ℂ (fun w : ℂ => ∑' k : ℕ, ((A k : ℝ) : ℂ) * emD ((k:ℝ) + 1) (w + 1)) U := by
    apply Complex.differentiableOn_tsum_of_summable_norm hsum
    · intro k s hs
      have hs0 : s ≠ 0 := by
        intro e; have := hs.1; rw [e] at this; simp at this; linarith
      have hs1 : s + 1 ≠ 1 := by intro e; apply hs0; linear_combination e
      have hpos : (0:ℝ) < (k:ℝ) + 1 := by positivity
      have hpos1 : (0:ℝ) < (k:ℝ) + 1 + 1 := by positivity
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.const_mul
      unfold emD
      apply DifferentiableAt.sub
      · refine DifferentiableAt.div ?_ ((differentiableAt_id.add (differentiableAt_const _)).sub
          (differentiableAt_const _)) (sub_ne_zero.2 hs1)
        · apply DifferentiableAt.sub
          · exact ((differentiableAt_const _).sub (differentiableAt_id.add (differentiableAt_const _))).const_cpow
              (Or.inl (by exact_mod_cast hpos.ne'))
          · exact ((differentiableAt_const _).sub (differentiableAt_id.add (differentiableAt_const _))).const_cpow
              (Or.inl (by exact_mod_cast hpos1.ne'))
      · exact ((differentiableAt_id.add (differentiableAt_const _)).neg).const_cpow
          (Or.inl (by exact_mod_cast hpos1.ne'))
    · exact hU
    · intro k s hs
      have hsre : δ < s.re := hs.1
      have hR : ‖s‖ < ‖z‖ + 1 := hs.2
      have hs0 : s ≠ 0 := by
        intro e; rw [e] at hsre; simp at hsre; linarith
      have hs1 : s + 1 ≠ 1 := by intro e; apply hs0; linear_combination e
      have hre1 : (s + 1).re = s.re + 1 := by simp
      have hpos : (0:ℝ) < (k:ℝ) + 1 := by positivity
      have hb := emD_bound_pt ((k:ℝ) + 1) hpos (s + 1) (by rw [hre1]; linarith) hs1
      rw [hre1] at hb
      have hn1 : ‖s + 1‖ ≤ R := by
        calc ‖s + 1‖ ≤ ‖s‖ + ‖(1:ℂ)‖ := norm_add_le _ _
          _ ≤ R := by simp only [R, norm_one]; linarith
      have hAn : ‖((A k : ℝ) : ℂ)‖ = A k := by rw [Complex.norm_real, Real.norm_of_nonneg (hA0 k)]
      have hpow : ((k:ℝ) + 1) * ((k:ℝ) + 1) ^ (-(s.re + 1 + 1)) = ((k:ℝ) + 1) ^ (-(s.re + 1)) := by
        have := Real.rpow_add hpos 1 (-(s.re + 1 + 1))
        rw [Real.rpow_one] at this
        rw [← this]; congr 1; ring
      have e1 : ((k:ℝ) + 1) ^ (-(s.re + 1)) ≤ ((k:ℝ) + 1) ^ (-(δ + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) (by linarith)
      have hp : 0 ≤ ((k:ℝ) + 1) ^ (-(s.re + 1 + 1)) := by positivity
      have hR0 : 0 ≤ R := by simp only [R]; positivity
      rw [norm_mul, hAn]
      calc A k * ‖emD ((k:ℝ) + 1) (s + 1)‖
          ≤ (K * ((k:ℝ) + 1)) * (R * ((k:ℝ) + 1) ^ (-(s.re + 1 + 1))) := by
            gcongr
            · exact hAK k
            · exact hb.trans (by gcongr)
        _ = K * R * (((k:ℝ) + 1) * ((k:ℝ) + 1) ^ (-(s.re + 1 + 1))) := by ring
        _ = K * R * ((k:ℝ) + 1) ^ (-(s.re + 1)) := by rw [hpow]
        _ ≤ K * R * ((k:ℝ) + 1) ^ (-(δ + 1)) := by
            have : 0 ≤ K * R := mul_nonneg hK hR0
            gcongr
  exact ((hd z hzU).differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

end EM

open Filter Topology

/-- zeta has no zeros on a thin half-strip around the real ray (a, ∞), a > 0 (s = 1 excluded). -/
theorem RM10_zeta_strip (a : ℝ) (ha : 0 < a) :
    ∃ η > 0, ∀ s : ℂ, a - η < s.re → |s.im| < η → s ≠ 1 → riemannZeta s ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have hx : ∀ n : ℕ, ∃ s : ℂ, a - 1 / ((n:ℝ) + 1) < s.re ∧ |s.im| < 1 / ((n:ℝ) + 1) ∧ s ≠ 1 ∧
      riemannZeta s = 0 := fun n => hcon _ (by positivity)
  choose x hxre hxim hx1 hx0 using hx
  have hxlt : ∀ n, (x n).re < 1 := fun n => by
    by_contra h; push_neg at h; exact riemannZeta_ne_zero_of_one_le_re h (hx0 n)
  have hinv : ∀ n : ℕ, 1 / ((n:ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hB : ∀ n, x n ∈ Metric.closedBall (0:ℂ) (|a| + 3) := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := Complex.norm_le_abs_re_add_abs_im (x n)
    have hre : |(x n).re| ≤ |a| + 2 := by
      rw [abs_le]; constructor
      · have := hxre n; have := hinv n; have := neg_abs_le a; linarith
      · have := hxlt n; have := abs_nonneg a; linarith
    have him : |(x n).im| ≤ 1 := (hxim n).le.trans (hinv n)
    linarith
  obtain ⟨L, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hB
  have hre_lim : Tendsto (fun n => (x (φ n)).re) atTop (𝓝 L.re) :=
    (Complex.continuous_re.tendsto L).comp hlim
  have him_lim : Tendsto (fun n => (x (φ n)).im) atTop (𝓝 L.im) :=
    (Complex.continuous_im.tendsto L).comp hlim
  have hε : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hLre_ge : a ≤ L.re := by
    have h : Tendsto (fun n => a - 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (a - 0)) := tendsto_const_nhds.sub hε
    rw [sub_zero] at h
    exact le_of_tendsto_of_tendsto h hre_lim (Eventually.of_forall fun n => (hxre (φ n)).le)
  have hLre_le : L.re ≤ 1 := le_of_tendsto hre_lim (Eventually.of_forall fun n => (hxlt (φ n)).le)
  have hLim : L.im = 0 := by
    have habs : Tendsto (fun n => |(x (φ n)).im|) atTop (𝓝 0) :=
      squeeze_zero (fun n => abs_nonneg _) (fun n => (hxim (φ n)).le) hε
    have h2 : Tendsto (fun n => |(x (φ n)).im|) atTop (𝓝 |L.im|) := (continuous_abs.tendsto _).comp him_lim
    exact abs_eq_zero.1 (tendsto_nhds_unique h2 habs)
  rcases hLre_le.lt_or_eq with hlt | heq
  · have hL : L = ((L.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hLim])
    have hL1 : L ≠ 1 := by intro e; rw [e] at hlt; simp at hlt
    have hcont : ContinuousAt riemannZeta L := (differentiableAt_riemannZeta hL1).continuousAt
    have hz : Tendsto (fun n => riemannZeta (x (φ n))) atTop (𝓝 (riemannZeta L)) := hcont.tendsto.comp hlim
    have hz' : Tendsto (fun n => riemannZeta (x (φ n))) atTop (𝓝 0) := by
      simp only [hx0]; exact tendsto_const_nhds
    have hz0 : riemannZeta L = 0 := tendsto_nhds_unique hz hz'
    rw [hL] at hz0
    exact EM.RM01_zeta_real_unit_interval L.re (by linarith) hlt hz0
  · have hL : L = 1 := Complex.ext (by simp [heq]) (by simp [hLim])
    rw [hL] at hlim
    rw [heq] at hre_lim
    have hn : ∀ᶠ n in atTop, ‖x (φ n) - 1‖ < 1 / 2 :=
      (tendsto_iff_norm_sub_tendsto_zero.1 hlim).eventually (gt_mem_nhds (by norm_num))
    have hr : ∀ᶠ n in atTop, (1:ℝ) / 2 < (x (φ n)).re := hre_lim.eventually (lt_mem_nhds (by norm_num))
    obtain ⟨n, hn1, hn2⟩ := (hn.and hr).exists
    exact EM.zeta_ne_zero_of_norm_sub_one_le (x (φ n)) (by linarith) (hx1 _) (by linarith) (hx0 _)



/-- If f is analytic at ρ, not locally zero, and f' = K f near ρ with K continuous at ρ, then f ρ ≠ 0.
(T's last step: zeta' = K zeta with K analytic forbids a zero.) -/
theorem RM10b_no_zero_of_ode (f K : ℂ → ℂ) (ρ : ℂ) (hf : AnalyticAt ℂ f ρ) (hK : ContinuousAt K ρ)
    (hnz : ¬ ∀ᶠ z in 𝓝 ρ, f z = 0) (hode : ∀ᶠ z in 𝓝 ρ, deriv f z = K z * f z) : f ρ ≠ 0 := by
  intro h0
  obtain ⟨n, g, hg, hg0, hfg⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnz
  simp only [smul_eq_mul] at hfg
  have hn : n ≠ 0 := by
    rintro rfl
    have := hfg.self_of_nhds
    simp at this
    rw [this] at h0
    exact hg0 h0
  have hder : ∀ᶠ z in 𝓝 ρ, deriv f z = (n:ℂ) * (z - ρ) ^ (n - 1) * g z + (z - ρ) ^ n * deriv g z := by
    have hfg' := hfg.eventually_nhds
    have hgd := hg.eventually_analyticAt
    filter_upwards [hfg', hgd] with z hz hgz
    have hz' : f =ᶠ[𝓝 z] fun w => (w - ρ) ^ n * g w := hz
    rw [hz'.deriv_eq]
    have h1 : HasDerivAt (fun w => (w - ρ) ^ n) ((n:ℂ) * (z - ρ) ^ (n - 1) * 1) z :=
      ((hasDerivAt_id z).sub_const ρ).pow n
    have h2 := h1.mul hgz.differentiableAt.hasDerivAt
    rw [show (fun w => (w - ρ) ^ n * g w) = (fun w => (w - ρ) ^ n) * g from rfl, h2.deriv]; ring
  set h : ℂ → ℂ := fun z => (n:ℂ) * g z + (z - ρ) * deriv g z - K z * ((z - ρ) * g z) with hdef
  have hcont : ContinuousAt h ρ := by
    have hgc := hg.continuousAt
    have hdg := hg.deriv.continuousAt
    exact ((continuousAt_const.mul hgc).add ((continuousAt_id.sub continuousAt_const).mul hdg)).sub
      (hK.mul ((continuousAt_id.sub continuousAt_const).mul hgc))
  have hzero : ∀ᶠ z in 𝓝[≠] ρ, h z = 0 := by
    have hall := hder.and (hode.and hfg)
    filter_upwards [nhdsWithin_le_nhds hall, self_mem_nhdsWithin] with z hz hzne
    obtain ⟨hd, ho, hf'⟩ := hz
    have hzρ : z - ρ ≠ 0 := sub_ne_zero.2 hzne
    rw [ho, hf'] at hd
    have hpow : (z - ρ) ^ n = (z - ρ) ^ (n - 1) * (z - ρ) := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
    rw [hpow] at hd
    have hp : (z - ρ) ^ (n - 1) ≠ 0 := pow_ne_zero _ hzρ
    simp only [hdef]
    apply mul_left_cancel₀ hp
    linear_combination (-1 : ℂ) * hd
  have hlim : Tendsto h (𝓝[≠] ρ) (𝓝 (h ρ)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim0 : Tendsto h (𝓝[≠] ρ) (𝓝 0) :=
    tendsto_const_nhds.congr' (hzero.mono fun z hz => hz.symm)
  have heq := tendsto_nhds_unique hlim hlim0
  have hng : (n:ℂ) * g ρ = 0 := by simpa [hdef] using heq
  exact hg0 ((mul_eq_zero.1 hng).resolve_left (by exact_mod_cast hn))



/-- the binomial re-expansion of a nonnegative power series, whole: if the re-expanded coefficients at x sum
against t^k, then the original series converges at x + t. (Pringsheim's Tonelli step.) -/
theorem RM03_tonelli_binomial (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (x t : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t)
    (hb : Summable (fun k : ℕ => (∑' n : ℕ, a n * (n.choose k : ℝ) * x ^ (n - k)) * t ^ k))
    (hinner : ∀ k : ℕ, Summable (fun n : ℕ => a n * (n.choose k : ℝ) * x ^ (n - k))) :
    Summable (fun n : ℕ => a n * (x + t) ^ n) := by
  set F : ℕ × ℕ → ℝ := fun p => a p.2 * (p.2.choose p.1 : ℝ) * x ^ (p.2 - p.1) * t ^ p.1 with hF
  have hF0 : 0 ≤ F := fun p => by
    simp only [hF]; have := ha p.2; positivity
  -- summable over (k, n): inner in n, outer in k
  have hsum : Summable F := by
    rw [summable_prod_of_nonneg hF0]
    refine ⟨fun k => ?_, ?_⟩
    · simpa [hF, mul_comm, mul_assoc, mul_left_comm] using (hinner k).mul_right (t ^ k)
    · refine hb.congr (fun k => ?_)
      simp only [hF]
      rw [tsum_mul_right]
  -- swap to (n, k) and read the outer sum
  have hswap : Summable (F ∘ Prod.swap) := hsum.comp_injective Prod.swap_injective
  have hF0' : 0 ≤ F ∘ Prod.swap := fun p => hF0 (Prod.swap p)
  rw [summable_prod_of_nonneg hF0'] at hswap
  refine hswap.2.congr (fun n => ?_)
  -- for fixed n the k-sum is finite and equals a n * (x + t)^n
  have hzero : ∀ k ∉ Finset.range (n + 1), (F ∘ Prod.swap) (n, k) = 0 := by
    intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    simp [hF, Nat.choose_eq_zero_of_lt (by omega : n < k)]
  rw [tsum_eq_sum hzero]
  simp only [Function.comp, Prod.swap, hF]
  rw [add_comm x t, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  ring_nf


/-- the complex re-expansion of a nonnegative power series, whole: if Σ a_n (x + |y|)^n converges, then
Σ_k b_k y^k = Σ_n a_n (x + y)^n with b_k = Σ_n a_n C(n,k) x^(n-k). (Pringsheim's coefficient identity.) -/
theorem RM05_reexpand_complex (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (x : ℝ) (hx : 0 ≤ x) (y : ℂ)
    (hs : Summable (fun n : ℕ => a n * (x + ‖y‖) ^ n))
    (hinner : ∀ k : ℕ, Summable (fun n : ℕ => a n * (n.choose k : ℝ) * x ^ (n - k))) :
    HasSum (fun k : ℕ => (((∑' n : ℕ, a n * (n.choose k : ℝ) * x ^ (n - k) : ℝ)) : ℂ) * y ^ k)
      (∑' n : ℕ, ((a n : ℝ) : ℂ) * ((x : ℂ) + y) ^ n) := by
  -- the real majorant, indexed (n, k)
  set F : ℕ × ℕ → ℝ := fun p => a p.1 * (p.1.choose p.2 : ℝ) * x ^ (p.1 - p.2) * ‖y‖ ^ p.2 with hF
  have hF0 : 0 ≤ F := fun p => by simp only [hF]; have := ha p.1; positivity
  have hFrow : ∀ n : ℕ, HasSum (fun k => F (n, k)) (a n * (x + ‖y‖) ^ n) := by
    intro n
    have hz : ∀ k ∉ Finset.range (n + 1), F (n, k) = 0 := by
      intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      simp [hF, Nat.choose_eq_zero_of_lt (by omega : n < k)]
    convert hasSum_sum_of_ne_finset_zero hz using 1
    all_goals first | infer_instance | skip
    rw [add_comm x, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [hF]; ring
  have hFsum : Summable F := by
    rw [summable_prod_of_nonneg hF0]
    exact ⟨fun n => (hFrow n).summable, hs.congr (fun n => ((hFrow n).tsum_eq).symm)⟩
  -- the complex family, indexed (n, k)
  set G : ℕ × ℕ → ℂ := fun p =>
    (((a p.1 * (p.1.choose p.2 : ℝ) * x ^ (p.1 - p.2) : ℝ)) : ℂ) * y ^ p.2 with hG
  have hGnorm : ∀ p, ‖G p‖ = F p := by
    intro p
    simp only [hG, hF, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by have := ha p.1; positivity)]
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (p.1.choose p.2 : ℝ)), abs_of_nonneg hx]
  have hGsum : Summable G := Summable.of_norm (hFsum.congr (fun p => (hGnorm p).symm))
  -- rows (fixed n): finite, equal a n (x + y)^n
  have hGrow : ∀ n : ℕ, HasSum (fun k => G (n, k)) (((a n : ℝ) : ℂ) * ((x : ℂ) + y) ^ n) := by
    intro n
    have hz : ∀ k ∉ Finset.range (n + 1), G (n, k) = 0 := by
      intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      simp [hG, Nat.choose_eq_zero_of_lt (by omega : n < k)]
    convert hasSum_sum_of_ne_finset_zero hz using 1
    all_goals first | infer_instance | skip
    rw [add_comm (x : ℂ), add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [hG]; push_cast; ring
  -- columns (fixed k): Σ_n G(n,k) = b k * y^k
  have hGcol : ∀ k : ℕ, HasSum (fun n => G (n, k))
      ((((∑' n : ℕ, a n * (n.choose k : ℝ) * x ^ (n - k) : ℝ)) : ℂ) * y ^ k) := by
    intro k
    have := ((hinner k).hasSum.mapL Complex.ofRealCLM).mul_right (y ^ k)
    simpa [hG, Complex.ofReal_tsum] using this
  -- assemble: both iterated sums equal the total
  have htot_rows := hGsum.hasSum.prod_fiberwise hGrow
  have hGsum' : Summable (G ∘ Prod.swap) := hGsum.comp_injective Prod.swap_injective
  have htot_cols := hGsum'.hasSum.prod_fiberwise (fun k => hGcol k)
  have hswap : ∑' p : ℕ × ℕ, (G ∘ Prod.swap) p = ∑' p : ℕ × ℕ, G p :=
    (Equiv.prodComm ℕ ℕ).tsum_eq G
  rw [hswap] at htot_cols
  rw [htot_rows.tsum_eq]
  exact htot_cols


open Complex

/-- the geometry: a closed ball around z0 = r - h of radius 3h/2 sits inside ball(r, ε) when 4h ≤ ε -/
theorem RM02_ball_inside (r ε h : ℝ) (hh : 0 < h) (hhe : 4 * h ≤ ε) :
    Metric.closedBall (((r - h : ℝ)) : ℂ) (3 * h / 2) ⊆ Metric.ball (r : ℂ) ε := by
  intro w hw
  rw [Metric.mem_closedBall] at hw
  rw [Metric.mem_ball]
  have hd : dist (((r - h : ℝ)) : ℂ) (r : ℂ) = h := by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [show r - h - r = -h by ring, abs_neg, abs_of_pos hh]
  calc dist w (r : ℂ) ≤ dist w (((r - h : ℝ)) : ℂ) + dist (((r - h : ℝ)) : ℂ) (r : ℂ) := dist_triangle _ _ _
    _ ≤ 3 * h / 2 + h := by rw [hd]; linarith
    _ < ε := by linarith

/-- Pringsheim, whole: nonnegative coefficients + analytic across r => the series converges past r. -/
theorem RM02_pringsheim (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (r ε : ℝ) (hr : 0 < r) (hε : 0 < ε) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r ∪ Metric.ball (r:ℂ) ε))
    (hser : ∀ z ∈ Metric.ball (0:ℂ) r, HasSum (fun n => (a n : ℂ) * z ^ n) (f z)) :
    ∃ δ > 0, Summable (fun n => a n * (r + δ) ^ n) := by
  set h : ℝ := min r ε / 4 with hhdef
  have hm : 0 < min r ε := lt_min hr hε
  have hh0 : 0 < h := by positivity
  have hhr : h < r := by have := min_le_left r ε; linarith
  have hhe : 4 * h ≤ ε := by have := min_le_right r ε; linarith
  set z0 : ℝ := r - h with hz0
  have hz0pos : 0 < z0 := by linarith
  -- f is analytic on the closed ball of radius 3h/2 around z0
  have hd : DifferentiableOn ℂ f (Metric.closedBall (z0 : ℂ) (3 * h / 2)) :=
    hf.mono ((RM02_ball_inside r ε h hh0 hhe).trans Set.subset_union_right)
  set R : NNReal := ⟨3 * h / 2, by positivity⟩ with hR
  have hRpos : (0 : NNReal) < R := by
    rw [← NNReal.coe_pos]; show (0:ℝ) < 3 * h / 2; positivity
  have hps : HasFPowerSeriesOnBall f (cauchyPowerSeries f (z0 : ℂ) R) (z0 : ℂ) R :=
    hd.hasFPowerSeriesOnBall hRpos
  -- the Taylor coefficients at z0 are the nonnegative reals b k = Σ a n C(n,k) z0^(n-k)
  set b : ℕ → ℝ := fun k => ∑' n, a n * (n.choose k : ℝ) * z0 ^ (n - k) with hb
  -- real convergence of Σ a_n (z0 + s)^n for 0 ≤ s ≤ h/2 (inside the original radius r)
  have hreal : ∀ s : ℝ, 0 ≤ s → s ≤ h / 2 → Summable (fun n : ℕ => a n * (z0 + s) ^ n) := by
    intro s hs0 hs1
    have hz : (((z0 + s : ℝ)) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      rw [hz0]; linarith
    have hc := (hser _ hz).summable
    have hfun : (fun n : ℕ => (((a n * (z0 + s) ^ n : ℝ)) : ℂ))
        = fun n : ℕ => ((a n : ℝ) : ℂ) * (((z0 + s : ℝ)) : ℂ) ^ n := by
      funext n; push_cast; ring
    exact Complex.summable_ofReal.mp (hfun ▸ hc)
  -- the columns Σ_n a_n C(n,k) z0^(n-k) converge (comparison with s = h/2)
  have hinner0 : ∀ k : ℕ, Summable (fun n : ℕ => a n * (n.choose k : ℝ) * z0 ^ (n - k)) := by
    intro k
    have hs : (0 : ℝ) < h / 2 := by positivity
    refine Summable.of_nonneg_of_le (fun n => by have := ha n; positivity) (fun n => ?_)
      ((hreal (h / 2) hs.le le_rfl).mul_right (1 / (h / 2) ^ k))
    have hbin : (n.choose k : ℝ) * z0 ^ (n - k) * (h / 2) ^ k ≤ (z0 + h / 2) ^ n := by
      by_cases hk : k ≤ n
      · rw [add_pow]
        have hle := Finset.single_le_sum (f := fun m => z0 ^ m * (h / 2) ^ (n - m) * (n.choose m : ℝ))
          (fun m _ => by positivity) (Finset.mem_range.2 (by omega : n - k < n + 1))
        rw [Nat.sub_sub_self hk, Nat.choose_symm hk] at hle
        linarith [hle, show (n.choose k : ℝ) * z0 ^ (n - k) * (h / 2) ^ k
          = z0 ^ (n - k) * (h / 2) ^ k * (n.choose k : ℝ) by ring]
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp only [Nat.cast_zero, zero_mul]
        positivity
    have hpow : (0 : ℝ) < (h / 2) ^ k := by positivity
    calc a n * (n.choose k : ℝ) * z0 ^ (n - k)
        = a n * ((n.choose k : ℝ) * z0 ^ (n - k) * (h / 2) ^ k) / (h / 2) ^ k := by
          field_simp
      _ ≤ a n * (z0 + h / 2) ^ n / (h / 2) ^ k := by
          gcongr
          · exact ha n
      _ = a n * (z0 + h / 2) ^ n * (1 / (h / 2) ^ k) := by ring
  -- the series with coefficients b k represents f on the disc of radius h/2 around z0
  have hcoef : ∀ k, (cauchyPowerSeries f (z0 : ℂ) R).coeff k = (b k : ℂ) := by
    set q : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (fun k => ((b k : ℝ) : ℂ))
      with hq_def
    set ρ : NNReal := ⟨h / 2, by positivity⟩ with hρ
    have hρpos : (0 : NNReal) < ρ := by
      rw [← NNReal.coe_pos]; show (0:ℝ) < h / 2; positivity
    have hb0 : ∀ k, 0 ≤ b k := fun k => tsum_nonneg (fun n => by have := ha n; positivity)
    have hq : HasFPowerSeriesOnBall f q (z0 : ℂ) ρ := by
      refine ⟨?_, by simpa using hρpos, ?_⟩
      · -- radius: Σ ‖q n‖ (h/2)^n = Σ b n (h/2)^n converges
        apply FormalMultilinearSeries.le_radius_of_summable
        have hn2 : ‖(((h / 2 : ℝ)) : ℂ)‖ = h / 2 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < h / 2)]
        have H := RM05_reexpand_complex a ha z0 hz0pos.le (((h / 2 : ℝ)) : ℂ)
          (by rw [hn2]; exact hreal (h / 2) (by positivity) le_rfl) hinner0
        have hsC := H.summable
        have hfun : (fun k : ℕ => (((b k * (h / 2) ^ k : ℝ)) : ℂ))
            = fun k : ℕ => (((b k : ℝ)) : ℂ) * ((((h / 2 : ℝ)) : ℂ)) ^ k := by
          funext k; push_cast; ring
        have hsR : Summable (fun k : ℕ => b k * (h / 2) ^ k) :=
          Complex.summable_ofReal.mp (hfun ▸ hsC)
        refine hsR.congr (fun k => ?_)
        rw [hq_def, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hb0 k)]
        rfl
      · intro y hy
        have hny : ‖y‖ < h / 2 := by
          have := EMetric.mem_ball.1 hy
          rw [edist_zero_right] at this
          have h2 : (‖y‖₊ : ENNReal) < (ρ : ENNReal) := this
          rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at h2
          exact h2
        have hs := hreal ‖y‖ (norm_nonneg y) hny.le
        have H := RM05_reexpand_complex a ha z0 hz0pos.le y hs hinner0
        have hzy : (((z0 : ℝ)) : ℂ) + y ∈ Metric.ball (0 : ℂ) r := by
          rw [Metric.mem_ball, dist_zero_right]
          calc ‖(((z0 : ℝ)) : ℂ) + y‖ ≤ ‖(((z0 : ℝ)) : ℂ)‖ + ‖y‖ := norm_add_le _ _
            _ = z0 + ‖y‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz0pos]
            _ < r := by rw [hz0]; linarith
        rw [(hser _ hzy).tsum_eq] at H
        simp_rw [hq_def, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
        exact H
    have heq := hps.hasFPowerSeriesAt.eq_formalMultilinearSeries hq.hasFPowerSeriesAt
    intro k
    rw [heq, hq_def, FormalMultilinearSeries.coeff_ofScalars]
  -- the Taylor series converges at t = 5h/4 < 3h/2
  set t : ℝ := 5 * h / 4 with ht
  have htR : ((‖((t : ℝ) : ℂ)‖₊ : NNReal) : ENNReal) < (R : ENNReal) := by
    rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    simp only [nnnorm_real, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_mk]
    rw [abs_of_pos (by positivity)]
    change (5 * h / 4 : ℝ) < 3 * h / 2
    linarith
  have hbt : Summable (fun k => b k * t ^ k) := by
    have hb0 : ∀ k, 0 ≤ b k := fun k => tsum_nonneg (fun n => by have := ha n; positivity)
    have hmem : ((t : ℝ) : ℂ) ∈ EMetric.ball (0 : ℂ) (cauchyPowerSeries f (z0 : ℂ) R).radius :=
      EMetric.mem_ball.2 (lt_of_lt_of_le (by simpa [edist_zero_right] using htR) hps.r_le)
    have hn := (cauchyPowerSeries f (z0 : ℂ) R).summable_norm_apply hmem
    refine hn.congr (fun k => ?_)
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, hcoef k, smul_eq_mul, norm_mul, norm_pow,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (hb0 k), abs_of_pos (by positivity : (0:ℝ) < t)]
    ring
  -- Tonelli: Σ_k b_k t^k = Σ_n a_n (z0 + t)^n, all terms nonnegative
  have htonelli : Summable (fun n => a n * (z0 + t) ^ n) := by
    have hinner : ∀ k : ℕ, Summable (fun n : ℕ => a n * (n.choose k : ℝ) * z0 ^ (n - k)) := by
      intro k
      have hs : (0 : ℝ) < h / 2 := by positivity
      have hrs : Summable (fun n : ℕ => a n * (z0 + h / 2) ^ n) := by
        have hz : (((z0 + h / 2 : ℝ)) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity)]
          rw [hz0]; linarith
        have hc := (hser _ hz).summable
        have hfun : (fun n : ℕ => (((a n * (z0 + h / 2) ^ n : ℝ)) : ℂ))
            = fun n : ℕ => ((a n : ℝ) : ℂ) * (((z0 + h / 2 : ℝ)) : ℂ) ^ n := by
          funext n; push_cast; ring
        exact Complex.summable_ofReal.mp (hfun ▸ hc)
      refine Summable.of_nonneg_of_le (fun n => by have := ha n; positivity) (fun n => ?_)
        (hrs.mul_right (1 / (h / 2) ^ k))
      have hbin : (n.choose k : ℝ) * z0 ^ (n - k) * (h / 2) ^ k ≤ (z0 + h / 2) ^ n := by
        by_cases hk : k ≤ n
        · rw [add_pow]
          have hle := Finset.single_le_sum (f := fun m => z0 ^ m * (h / 2) ^ (n - m) * (n.choose m : ℝ))
            (fun m _ => by positivity) (Finset.mem_range.2 (by omega : n - k < n + 1))
          rw [Nat.sub_sub_self hk, Nat.choose_symm hk] at hle
          linarith [hle, show (n.choose k : ℝ) * z0 ^ (n - k) * (h / 2) ^ k
            = z0 ^ (n - k) * (h / 2) ^ k * (n.choose k : ℝ) by ring]
        · rw [Nat.choose_eq_zero_of_lt (by omega)]
          simp only [Nat.cast_zero, zero_mul]
          positivity
      have hpow : (0 : ℝ) < (h / 2) ^ k := by positivity
      calc a n * (n.choose k : ℝ) * z0 ^ (n - k)
          = a n * ((n.choose k : ℝ) * z0 ^ (n - k) * (h / 2) ^ k) / (h / 2) ^ k := by
            field_simp
        _ ≤ a n * (z0 + h / 2) ^ n / (h / 2) ^ k := by
            gcongr
            · exact ha n
        _ = a n * (z0 + h / 2) ^ n * (1 / (h / 2) ^ k) := by ring
    exact RM03_tonelli_binomial a ha z0 t hz0pos.le (by positivity) hbt hinner
  refine ⟨h / 4, by positivity, ?_⟩
  have : r + h / 4 = z0 + t := by rw [hz0, ht]; ring
  rw [this]
  exact htonelli


/-- the exponential re-expansion, whole: for nonnegative c n and L n, if Σ c_n exp(L_n |w|) converges then
Σ_k (Σ_n c_n L_n^k / k!) w^k = Σ_n c_n exp(L_n w). (Landau's coefficient identity, the Dirichlet twin of RM05.) -/
theorem RM06_exp_reexpand (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (L : ℕ → ℝ) (hL : ∀ n, 0 ≤ L n) (w : ℂ)
    (hs : Summable (fun n : ℕ => c n * Real.exp (L n * ‖w‖)))
    (hinner : ∀ k : ℕ, Summable (fun n : ℕ => c n * (L n ^ k / (k.factorial : ℝ)))) :
    HasSum (fun k : ℕ => (((∑' n : ℕ, c n * (L n ^ k / (k.factorial : ℝ)) : ℝ)) : ℂ) * w ^ k)
      (∑' n : ℕ, ((c n : ℝ) : ℂ) * Complex.exp (((L n : ℝ) : ℂ) * w)) := by
  -- the real majorant, indexed (n, k)
  set F : ℕ × ℕ → ℝ := fun p => c p.1 * (L p.1 ^ p.2 / (p.2.factorial : ℝ)) * ‖w‖ ^ p.2 with hF
  have hF0 : 0 ≤ F := fun p => by simp only [hF]; have := hc p.1; have := hL p.1; positivity
  have hFrow : ∀ n : ℕ, HasSum (fun k => F (n, k)) (c n * Real.exp (L n * ‖w‖)) := by
    intro n
    have he := NormedSpace.expSeries_div_hasSum_exp ((L n * ‖w‖ : ℝ))
    rw [← Real.exp_eq_exp_ℝ] at he
    convert he.mul_left (c n) using 1
    funext k
    simp only [hF]
    rw [mul_pow]
    ring
  have hFsum : Summable F := by
    rw [summable_prod_of_nonneg hF0]
    exact ⟨fun n => (hFrow n).summable, hs.congr (fun n => ((hFrow n).tsum_eq).symm)⟩
  -- the complex family
  set G : ℕ × ℕ → ℂ := fun p =>
    (((c p.1 * (L p.1 ^ p.2 / (p.2.factorial : ℝ)) : ℝ)) : ℂ) * w ^ p.2 with hG
  have hGnorm : ∀ p, ‖G p‖ = F p := by
    intro p
    simp only [hG, hF, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by have := hc p.1; have := hL p.1; positivity : (0:ℝ) ≤ c p.1)]
    rw [abs_of_nonneg (by have := hL p.1; positivity : (0:ℝ) ≤ L p.1 ^ p.2 / (p.2.factorial : ℝ))]
  have hGsum : Summable G := Summable.of_norm (hFsum.congr (fun p => (hGnorm p).symm))
  have hGrow : ∀ n : ℕ, HasSum (fun k => G (n, k)) (((c n : ℝ) : ℂ) * Complex.exp (((L n : ℝ) : ℂ) * w)) := by
    intro n
    have he := NormedSpace.expSeries_div_hasSum_exp ((((L n : ℝ) : ℂ) * w : ℂ))
    rw [← Complex.exp_eq_exp_ℂ] at he
    have := he.mul_left ((c n : ℝ) : ℂ)
    convert this using 1
    funext k
    simp only [hG]; push_cast; ring
  have hGcol : ∀ k : ℕ, HasSum (fun n => G (n, k))
      ((((∑' n : ℕ, c n * (L n ^ k / (k.factorial : ℝ)) : ℝ)) : ℂ) * w ^ k) := by
    intro k
    have := ((hinner k).hasSum.mapL Complex.ofRealCLM).mul_right (w ^ k)
    simpa [hG, Complex.ofReal_tsum] using this
  have htot_rows := hGsum.hasSum.prod_fiberwise hGrow
  have hGsum' : Summable (G ∘ Prod.swap) := hGsum.comp_injective Prod.swap_injective
  have htot_cols := hGsum'.hasSum.prod_fiberwise (fun k => hGcol k)
  have hswap : ∑' p : ℕ × ℕ, (G ∘ Prod.swap) p = ∑' p : ℕ × ℕ, G p :=
    (Equiv.prodComm ℕ ℕ).tsum_eq G
  rw [hswap] at htot_cols
  rw [htot_rows.tsum_eq]
  exact htot_cols

/-- the Dirichlet-to-exponential bridge, whole: (n+1)^(-s) = (n+1)^(-(σ0+1)) · exp(log(n+1) · ((σ0+1) - s)). -/
theorem RM06_cpow_exp_bridge (n : ℕ) (σ0 : ℝ) (s : ℂ) :
    (((n + 1 : ℕ) : ℂ)) ^ (-s)
      = ((((n + 1 : ℕ) : ℝ) ^ (-(σ0 + 1)) : ℝ) : ℂ)
        * Complex.exp (((Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (((σ0 + 1 : ℝ) : ℂ) - s)) := by
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hne : (((n + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast hpos.ne'
  have hlog : Complex.log (((n + 1 : ℕ) : ℂ)) = ((Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [show (((n + 1 : ℕ) : ℂ)) = ((((n + 1 : ℕ) : ℝ)) : ℂ) by push_cast; ring]
    exact (Complex.ofReal_log hpos.le).symm
  rw [Complex.cpow_def_of_ne_zero hne, hlog]
  rw [Real.rpow_def_of_pos hpos, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring


/-- LANDAU'S THEOREM for Dirichlet series with nonnegative coefficients, whole: if Σ c_n (n+1)^(-s) converges to F
for Re s > σ0 and F is analytic on a disc around the real point σ0, the series converges a little left of σ0. -/
theorem RM06_landau_dirichlet (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (σ0 ε : ℝ) (hε : 0 < ε) (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F (Set.preimage Complex.re (Set.Ioi σ0) ∪ Metric.ball (σ0 : ℂ) ε))
    (hser : ∀ s : ℂ, σ0 < s.re → HasSum (fun n : ℕ => (c n : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)) (F s)) :
    ∃ δ > 0, Summable (fun n : ℕ => c n * ((n + 1 : ℕ) : ℝ) ^ (-(σ0 - δ))) := by
  set N : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ) with hN
  have hNpos : ∀ n, 0 < N n := fun n => by simp only [hN]; positivity
  set L : ℕ → ℝ := fun n => Real.log (N n) with hLdef
  have hL : ∀ n, 0 ≤ L n := fun n => Real.log_nonneg (by simp only [hN]; exact_mod_cast Nat.succ_pos n)
  set c' : ℕ → ℝ := fun n => c n * N n ^ (-(σ0 + 1)) with hc'def
  have hc' : ∀ n, 0 ≤ c' n := fun n => mul_nonneg (hc n) (Real.rpow_nonneg (hNpos n).le _)
  -- the real identity c n N^(-(σ0+1-t)) = c' n exp(L t)
  have hreal_id : ∀ (n : ℕ) (t : ℝ), c n * N n ^ (-(σ0 + 1 - t)) = c' n * Real.exp (L n * t) := by
    intro n t
    simp only [hc'def, hLdef]
    rw [show -(σ0 + 1 - t) = -(σ0 + 1) + t by ring, Real.rpow_add (hNpos n),
      Real.rpow_def_of_pos (hNpos n) t]
    ring
  -- real convergence strictly right of σ0
  have hsR : ∀ t : ℝ, t < 1 → Summable (fun n : ℕ => c' n * Real.exp (L n * t)) := by
    intro t ht
    have hs := hser (((σ0 + 1 - t : ℝ)) : ℂ) (by simp; linarith)
    have hfun : (fun n : ℕ => (((c n * N n ^ (-(σ0 + 1 - t)) : ℝ)) : ℂ))
        = fun n : ℕ => ((c n : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-((((σ0 + 1 - t : ℝ)) : ℂ))) := by
      funext n
      rw [Complex.ofReal_mul, Complex.ofReal_cpow (hNpos n).le]
      simp [hN]
    have hR : Summable (fun n : ℕ => c n * N n ^ (-(σ0 + 1 - t))) :=
      Complex.summable_ofReal.mp (hfun ▸ hs.summable)
    exact hR.congr (fun n => hreal_id n t)
  -- columns: c' n L^k / k! <= c' n exp(L/2) 2^k
  have hinner : ∀ k : ℕ, Summable (fun n : ℕ => c' n * (L n ^ k / (k.factorial : ℝ))) := by
    intro k
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hc' n) (by have := hL n; positivity))
      (fun n => ?_) ((hsR (1 / 2) (by norm_num)).mul_right ((2 : ℝ) ^ k))
    have hb := Real.pow_div_factorial_le_exp (L n / 2) (by have := hL n; positivity) k
    have h2 : L n ^ k / (k.factorial : ℝ) = (L n / 2) ^ k / (k.factorial : ℝ) * 2 ^ k := by
      rw [div_pow]; field_simp
    rw [h2]
    calc c' n * ((L n / 2) ^ k / (k.factorial : ℝ) * 2 ^ k)
        ≤ c' n * (Real.exp (L n / 2) * 2 ^ k) := by
          gcongr
          · exact hc' n
      _ = c' n * Real.exp (L n * (1 / 2)) * 2 ^ k := by ring_nf
  -- the power series g(w) = F(σ0 + 1 - w)
  set a : ℕ → ℝ := fun k => ∑' n : ℕ, c' n * (L n ^ k / (k.factorial : ℝ)) with hadef
  have ha : ∀ k, 0 ≤ a k := fun k => tsum_nonneg (fun n => mul_nonneg (hc' n) (by have := hL n; positivity))
  set g : ℂ → ℂ := fun w => F ((((σ0 + 1 : ℝ)) : ℂ) - w) with hgdef
  have hg : DifferentiableOn ℂ g (Metric.ball 0 1 ∪ Metric.ball ((1 : ℝ) : ℂ) ε) := by
    refine hF.comp ((differentiableOn_const _).sub differentiableOn_id) ?_
    intro w hw
    rcases hw with hw | hw
    · left
      simp only [Set.mem_preimage, Set.mem_Ioi, Complex.sub_re, Complex.ofReal_re]
      rw [Metric.mem_ball, dist_zero_right] at hw
      have hre : w.re < 1 := lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt (Complex.abs_re_le_norm w) hw)
      linarith
    · right
      rw [Metric.mem_ball] at hw ⊢
      have hid : (((σ0 + 1 : ℝ)) : ℂ) - w - (σ0 : ℂ) = -(w - ((1 : ℝ) : ℂ)) := by push_cast; ring
      rw [dist_eq_norm, hid, norm_neg, ← dist_eq_norm]
      exact hw
  have hgser : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k => ((a k : ℝ) : ℂ) * w ^ k) (g w) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have H := RM06_exp_reexpand c' hc' L hL w (hsR ‖w‖ hw) hinner
    have hs := hser ((((σ0 + 1 : ℝ)) : ℂ) - w) (by
      simp only [Complex.sub_re, Complex.ofReal_re]
      have := lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt (Complex.abs_re_le_norm w) hw)
      linarith)
    have hterm : ∀ n : ℕ, ((c n : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-((((σ0 + 1 : ℝ)) : ℂ) - w))
        = ((c' n : ℝ) : ℂ) * Complex.exp (((L n : ℝ) : ℂ) * w) := by
      intro n
      rw [RM06_cpow_exp_bridge n σ0 ((((σ0 + 1 : ℝ)) : ℂ) - w)]
      simp only [hc'def, hLdef, hN]
      push_cast
      ring_nf
    rw [show g w = ∑' n : ℕ, ((c' n : ℝ) : ℂ) * Complex.exp (((L n : ℝ) : ℂ) * w) by
      rw [hgdef]; simp only; rw [← hs.tsum_eq]; exact tsum_congr hterm]
    exact H
  obtain ⟨δ, hδ, hsum⟩ := RM02_pringsheim a ha 1 ε one_pos hε g (by simpa using hg) hgser
  -- swap back: Σ_k a_k (1+δ)^k < ∞  =>  Σ_n c' n exp(L n (1+δ)) < ∞
  set G : ℕ × ℕ → ℝ := fun p => c' p.2 * (L p.2 ^ p.1 / (p.1.factorial : ℝ)) * (1 + δ) ^ p.1 with hGdef
  have hG0 : 0 ≤ G := fun p => by
    simp only [hGdef]; have := hc' p.2; have := hL p.2; positivity
  have hGs : Summable G := by
    rw [summable_prod_of_nonneg hG0]
    refine ⟨fun k => ?_, ?_⟩
    · have := (hinner k).mul_right ((1 + δ) ^ k)
      exact this
    · refine hsum.congr (fun k => ?_)
      show (∑' n : ℕ, c' n * (L n ^ k / (k.factorial : ℝ))) * (1 + δ) ^ k
        = ∑' n : ℕ, c' n * (L n ^ k / (k.factorial : ℝ)) * (1 + δ) ^ k
      rw [tsum_mul_right]
  have hGs' := hGs.comp_injective Prod.swap_injective
  rw [summable_prod_of_nonneg (f := G ∘ Prod.swap) (fun p => hG0 (Prod.swap p))] at hGs'
  refine ⟨δ, hδ, hGs'.2.congr (fun n => ?_)⟩
  have he := NormedSpace.expSeries_div_hasSum_exp ((L n * (1 + δ) : ℝ))
  rw [← Real.exp_eq_exp_ℝ] at he
  have he2 : HasSum (fun k => G (k, n)) (c' n * Real.exp (L n * (1 + δ))) := by
    convert he.mul_left (c' n) using 1
    funext k; simp only [hGdef]; rw [mul_pow]; ring
  simp only [Function.comp, Prod.swap]
  rw [he2.tsum_eq, ← hreal_id n (1 + δ)]
  congr 2
  ring

open Filter Topology

/-- Landau's abscissa theorem, whole: a nonnegative Dirichlet series whose sum continues analytically along a
thin strip around every real point right of θ converges at every real point right of θ. -/
theorem RM10_landau_abscissa (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (θ σ1 : ℝ) (hθ1 : θ < σ1)
    (h1 : Summable (fun n : ℕ => c n * ((n + 1 : ℕ) : ℝ) ^ (-σ1)))
    (Φ : ℂ → ℂ)
    (hΦ : ∀ a : ℝ, θ < a → ∃ η > 0, DifferentiableOn ℂ Φ {s : ℂ | a - η < s.re ∧ |s.im| < η})
    (hagree : ∀ s : ℂ, σ1 < s.re →
      HasSum (fun n : ℕ => (c n : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)) (Φ s)) :
    ∀ σ : ℝ, θ < σ → Summable (fun n : ℕ => c n * ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
  have hone : ∀ n : ℕ, (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := fun n => by exact_mod_cast Nat.le_add_left 1 n
  have mono : ∀ σ σ' : ℝ, σ ≤ σ' → Summable (fun n : ℕ => c n * ((n + 1 : ℕ) : ℝ) ^ (-σ)) →
      Summable (fun n : ℕ => c n * ((n + 1 : ℕ) : ℝ) ^ (-σ')) := by
    intro σ σ' h hs
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hc n) (by positivity)) (fun n => ?_) hs
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hone n) (by linarith)) (hc n)
  set S : Set ℝ := {σ : ℝ | θ < σ ∧ Summable (fun n : ℕ => c n * ((n + 1 : ℕ) : ℝ) ^ (-σ))} with hSdef
  have hSne : S.Nonempty := ⟨σ1, hθ1, h1⟩
  have hSbdd : BddBelow S := ⟨θ, fun x hx => hx.1.le⟩
  have hσs1 : sInf S ≤ σ1 := csInf_le hSbdd ⟨hθ1, h1⟩
  have above : ∀ σ : ℝ, sInf S < σ → Summable (fun n : ℕ => c n * ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
    intro σ hσ
    obtain ⟨x, hxS, hx⟩ := exists_lt_of_csInf_lt hSne hσ
    exact mono x σ hx.le hxS.2
  intro σ hσ
  by_cases hcase : sInf S < σ
  · exact above σ hcase
  exfalso
  set σs := sInf S with hσsdef
  have hθs : θ < σs := lt_of_lt_of_le hσ (not_lt.1 hcase)
  obtain ⟨η, hη, hΦd⟩ := hΦ σs hθs
  have hnorm : ∀ (n : ℕ) (s : ℂ), ‖(c n : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)‖
      = c n * ((n + 1 : ℕ) : ℝ) ^ (-s.re) := by
    intro n s
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc n),
      Complex.norm_natCast_cpow_of_pos (by omega : 0 < n + 1)]
    simp
  have hsumG : ∀ s : ℂ, σs < s.re → HasSum (fun n : ℕ => (c n : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s))
      (∑' n : ℕ, (c n : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
    intro s hs
    exact (Summable.of_norm ((above s.re hs).congr (fun n => (hnorm n s).symm))).hasSum
  have hGd : DifferentiableOn ℂ (fun s : ℂ => ∑' n : ℕ, (c n : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s))
      {s : ℂ | σs < s.re} := by
    intro z hz
    have hz' : σs < z.re := hz
    set U : Set ℂ := {s : ℂ | (σs + z.re) / 2 < s.re} with hUdef
    have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hzU : z ∈ U := by show (σs + z.re) / 2 < z.re; linarith
    have hd : DifferentiableOn ℂ (fun s : ℂ => ∑' n : ℕ, (c n : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)) U := by
      apply Complex.differentiableOn_tsum_of_summable_norm (above ((σs + z.re) / 2) (by linarith))
      · intro n s _
        apply DifferentiableAt.differentiableWithinAt
        apply DifferentiableAt.const_mul
        exact (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast (Nat.succ_pos n).ne'))
      · exact hU
      · intro n s hs
        have hs' : (σs + z.re) / 2 < s.re := hs
        rw [hnorm]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hone n) (by linarith)) (hc n)
    exact ((hd z hzU).differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt
  set G : ℂ → ℂ := fun s => ∑' n : ℕ, (c n : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s) with hGdef
  -- the identity theorem on the thin half-strip V
  set V : Set ℂ := {s : ℂ | σs < s.re} ∩ ({s : ℂ | s.im < η} ∩ {s : ℂ | -η < s.im}) with hVdef
  have hVo : IsOpen V := (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_im continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im))
  have hVc : IsPreconnected V := ((convex_halfSpace_re_gt σs).inter
    ((convex_halfSpace_im_lt η).inter (convex_halfSpace_im_gt (-η)))).isPreconnected
  have hVstrip : V ⊆ {s : ℂ | σs - η < s.re ∧ |s.im| < η} := by
    intro s hs
    exact ⟨by linarith [hs.1.out], abs_lt.2 ⟨hs.2.2.out, hs.2.1.out⟩⟩
  have hVhalf : V ⊆ {s : ℂ | σs < s.re} := fun s hs => hs.1
  have hz0 : ((σ1 + 1 : ℝ) : ℂ) ∈ V := by
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith
  have hev : G =ᶠ[𝓝 ((σ1 + 1 : ℝ) : ℂ)] Φ := by
    have hop : IsOpen {s : ℂ | σ1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hop.mem_nhds (by simp : σ1 < (((σ1 + 1 : ℝ) : ℂ)).re)] with s hs
    have hs' : σ1 < s.re := hs
    exact (hsumG s (by linarith)).unique (hagree s hs')
  have hEq : Set.EqOn G Φ V :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq ((hGd.mono hVhalf).analyticOnNhd hVo)
      ((hΦd.mono hVstrip).analyticOnNhd hVo) hVc hz0 hev
  -- the glued function
  set Ft : ℂ → ℂ := fun s => if σs < s.re then G s else Φ s with hFtdef
  have hball : ∀ w ∈ Metric.ball (σs : ℂ) η, σs - η < w.re ∧ |w.im| < η := by
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have h1' := Complex.abs_re_le_norm (w - σs)
    have h2' := Complex.abs_im_le_norm (w - σs)
    simp at h1' h2'
    exact ⟨by linarith [(abs_lt.1 (lt_of_le_of_lt h1' hw)).1], lt_of_le_of_lt h2' hw⟩
  have hFtball : ∀ w ∈ Metric.ball (σs : ℂ) η, Ft w = Φ w := by
    intro w hw
    simp only [hFtdef]
    split_ifs with h
    · obtain ⟨_, him⟩ := hball w hw
      exact hEq ⟨h, (abs_lt.1 him).2, (abs_lt.1 him).1⟩
    · rfl
  have hFthalf : ∀ w : ℂ, σs < w.re → Ft w = G w := fun w hw => by simp only [hFtdef]; rw [if_pos hw]
  have hFtd : DifferentiableOn ℂ Ft (Set.preimage Complex.re (Set.Ioi σs) ∪ Metric.ball (σs : ℂ) η) := by
    intro w hw
    rcases hw with hw | hw
    · have hw' : σs < w.re := hw
      have hop : IsOpen {s : ℂ | σs < s.re} := isOpen_lt continuous_const Complex.continuous_re
      have hGa : DifferentiableAt ℂ G w := (hGd w hw').differentiableAt (hop.mem_nhds hw')
      refine (hGa.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hop.mem_nhds hw'] with s hs
      exact hFthalf s hs
    · have hstrip_open : IsOpen {s : ℂ | σs - η < s.re ∧ |s.im| < η} :=
        (isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
      have hΦa : DifferentiableAt ℂ Φ w :=
        (hΦd w (hball w hw)).differentiableAt (hstrip_open.mem_nhds (hball w hw))
      refine (hΦa.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with s hs
      exact hFtball s hs
  have hser : ∀ s : ℂ, σs < s.re → HasSum (fun n : ℕ => (c n : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)) (Ft s) := by
    intro s hs
    rw [hFthalf s hs]
    exact hsumG s hs
  obtain ⟨δ, hδ, hsδ⟩ := RM06_landau_dirichlet c hc σs η hη Ft hFtd hser
  set x := max (σs - δ) ((θ + σs) / 2) with hxdef
  have hxS : x ∈ S := ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), mono (σs - δ) x (le_max_left _ _) hsδ⟩
  have hxlt : x < σs := max_lt (by linarith) (by linarith)
  have := csInf_le hSbdd hxS
  linarith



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


/-- Landau's oscillation theorem T, core (0 ≤ θ < 1, C ≥ 0): a one-sided bound ψ(x) - x ≤ C x^θ forces
ζ to have no zeros with Re s > θ. -/
theorem RM10_T_core (θ C : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hC : 0 ≤ C)
    (hψ : ∀ x : ℝ, 2 ≤ x →
      (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - x ≤ C * x ^ θ) :
    ∀ ρ : ℂ, θ < ρ.re → riemannZeta ρ ≠ 0 := by
  have hθ' : θ - 1 ≤ 0 := by linarith
  -- coefficients
  obtain ⟨αr, hαr⟩ : ∃ αr : ℕ → ℝ, αr = fun n => C * ((n + 1 : ℕ) : ℝ) ^ (θ - 1) + 1
      - (ArithmeticFunction.vonMangoldt (n + 1) : ℝ) := ⟨_, rfl⟩
  obtain ⟨cr, hcrdef⟩ : ∃ cr : ℕ → ℝ, cr = fun n => ∑ j ∈ Finset.range n, αr j := ⟨_, rfl⟩
  obtain ⟨α, hαdef⟩ : ∃ α : ℕ → ℂ, α = fun n => ((αr n : ℝ) : ℂ) := ⟨_, rfl⟩
  have hcr0 : cr 0 = 0 := by simp [hcrdef]
  have hΛsum : ∀ n : ℕ, ∑ j ∈ Finset.range n, (ArithmeticFunction.vonMangoldt (j + 1) : ℝ)
      = ∑ m ∈ Finset.range (n + 1), (ArithmeticFunction.vonMangoldt m : ℝ) := by
    intro n; rw [Finset.sum_range_succ']; simp
  have hcr : ∀ n : ℕ, cr n = C * ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) ^ (θ - 1) + n
      - ∑ m ∈ Finset.range (n + 1), (ArithmeticFunction.vonMangoldt m : ℝ) := by
    intro n
    simp only [hcrdef, hαr]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hΛsum n]
    simp
  have hψnn : ∀ n : ℕ, 0 ≤ ∑ m ∈ Finset.range (n + 1), (ArithmeticFunction.vonMangoldt m : ℝ) :=
    fun n => Finset.sum_nonneg (fun m _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hpowle : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (θ - 1) ≤ 1 := fun j =>
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.le_add_left 1 j) hθ'
  have hsumlow : ∀ n : ℕ, 1 ≤ n → (n:ℝ) ^ θ ≤ ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) ^ (θ - 1) := by
    intro n hn
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn
    calc (n:ℝ) ^ θ = ∑ j ∈ Finset.range n, (n:ℝ) ^ (θ - 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.rpow_sub_one hnpos.ne']
          field_simp
      _ ≤ ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) ^ (θ - 1) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' : j + 1 ≤ n := Finset.mem_range.1 hj
          exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hj') hθ'
  have hcr_nn : ∀ n : ℕ, 0 ≤ cr n := by
    intro n
    rcases n with _ | _ | n
    · simp [hcr0]
    · rw [hcr]; simp [Finset.sum_range_succ]; positivity
    · have hn2 : (2:ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
      have h := hψ ((n + 2 : ℕ) : ℝ) hn2
      rw [Nat.floor_natCast] at h
      have hl := hsumlow (n + 2) (by omega)
      rw [hcr]
      have : C * ((n + 2 : ℕ) : ℝ) ^ θ ≤ C * ∑ j ∈ Finset.range (n + 2), ((j + 1 : ℕ) : ℝ) ^ (θ - 1) :=
        mul_le_mul_of_nonneg_left hl hC
      push_cast at h this ⊢
      linarith
  have hcr_le : ∀ n : ℕ, cr n ≤ (C + 1) * (n:ℝ) := by
    intro n
    rw [hcr]
    have hs : ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) ^ (θ - 1) ≤ n := by
      calc ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) ^ (θ - 1) ≤ ∑ j ∈ Finset.range n, (1:ℝ) :=
            Finset.sum_le_sum (fun j _ => hpowle j)
        _ = n := by simp
    have := mul_le_mul_of_nonneg_left hs hC
    have := hψnn n
    nlinarith
  have hc_cast : ∀ n : ℕ, ∑ j ∈ Finset.range n, α j = ((cr n : ℝ) : ℂ) := by
    intro n; simp [hαdef, hcrdef]
  have hK : ∀ n : ℕ, ‖∑ j ∈ Finset.range n, α j‖ ≤ (C + 1) * ((n:ℝ) + 1) := by
    intro n
    rw [hc_cast, Complex.norm_real, Real.norm_of_nonneg (hcr_nn n)]
    have := hcr_le n
    nlinarith
  have hαexp : ∀ n : ℕ, α n = (C:ℂ) * ((n + 1 : ℕ) : ℂ) ^ ((θ:ℂ) - 1) + 1
      - ((ArithmeticFunction.vonMangoldt (n + 1) : ℝ) : ℂ) := by
    intro n
    simp only [hαdef, hαr]
    rw [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_cpow (by positivity), Complex.ofReal_one]
    push_cast
    try ring
  -- Dirichlet series pieces on Re w > 1
  have hnorm1 : ∀ (n : ℕ) (w : ℂ), ‖((n + 1 : ℕ) : ℂ) ^ (-w)‖ = ((n + 1 : ℕ) : ℝ) ^ (-w.re) := by
    intro n w
    rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < n + 1)]
    simp
  have hP1 : ∀ w : ℂ, 1 < w.re → HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-w)) (riemannZeta w) := by
    intro w hw
    have hs : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-w)) := by
      refine Summable.of_norm ?_
      simp_rw [hnorm1]
      exact (summable_nat_add_iff 1).2 ((Real.summable_nat_rpow (p := -w.re)).2 (by linarith))
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hw]
    convert hs.hasSum using 1
    apply tsum_congr
    intro n
    simp [Complex.cpow_neg]
  have hP2 : ∀ w : ℂ, 1 < w.re → HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ ((θ:ℂ) - 1) * ((n + 1 : ℕ) : ℂ) ^ (-w))
      (riemannZeta (w + 1 - θ)) := by
    intro w hw
    have h := hP1 (w + 1 - θ) (by simp; linarith)
    convert h using 1
    funext n
    have hx : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [← Complex.cpow_add _ _ hx]
    congr 1
    ring
  have hP3 : ∀ w : ℂ, 1 < w.re → HasSum (fun n : ℕ => ((ArithmeticFunction.vonMangoldt (n + 1) : ℝ) : ℂ)
      * ((n + 1 : ℕ) : ℂ) ^ (-w)) (-deriv riemannZeta w / riemannZeta w) := by
    intro w hw
    have hL : HasSum (LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) w)
        (LSeries (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) w) :=
      (ArithmeticFunction.LSeriesSummable_vonMangoldt hw).hasSum
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hw] at hL
    have hL1 := (hasSum_nat_add_iff' 1).2 hL
    rw [Finset.sum_range_one, LSeries.term_zero, sub_zero] at hL1
    convert hL1 using 1
    funext n
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), Complex.cpow_neg, div_eq_mul_inv]
  have hS : ∀ w : ℂ, 1 < w.re → HasSum (fun n : ℕ => α n * ((n + 1 : ℕ) : ℂ) ^ (-w))
      ((C:ℂ) * riemannZeta (w + 1 - θ) + riemannZeta w - (-deriv riemannZeta w / riemannZeta w)) := by
    intro w hw
    have h := (((hP2 w hw).mul_left (C:ℂ)).add (hP1 w hw)).sub (hP3 w hw)
    convert h using 1
    funext n
    rw [hαexp n]
    ring
  -- zeta + zeta'/zeta through gz
  have zl : ∀ w : ℂ, w ≠ 1 → riemannZeta w ≠ 0 →
      riemannZeta w + deriv riemannZeta w / riemannZeta w = dslope EM.gz 1 w + deriv EM.gz w / EM.gz w := by
    intro w hw hz
    have h := EM.gz_logderiv hw hz
    have hg : deriv EM.gz w / EM.gz w = deriv riemannZeta w / riemannZeta w + 1 / (w - 1) := by
      linear_combination (-1:ℂ) * h
    have h1 : w - 1 ≠ 0 := sub_ne_zero.2 hw
    rw [hg, dslope_of_ne _ hw, slope_def_field, EM.gz_one, EM.gz_of_ne hw]
    field_simp
    ring
  -- the remainder function
  obtain ⟨ER, hERdef⟩ : ∃ ER : ℂ → ℂ,
      ER = fun w => ∑' k : ℕ, ((cr (k + 1) : ℝ) : ℂ) * EM.emD ((k:ℝ) + 1) (w + 1) := ⟨_, rfl⟩
  have hER : DifferentiableOn ℂ ER {w : ℂ | 0 < w.re} := by
    rw [hERdef]
    refine EM.RM10_T_remainder (fun k => cr (k + 1)) (2 * (C + 1)) (fun k => hcr_nn (k + 1)) (fun k => ?_)
    have := hcr_le (k + 1)
    push_cast at this
    nlinarith
  have shift : ∀ f : ℕ → ℂ, f 0 = 0 → ∑' n, f n = ∑' n, f (n + 1) := by
    intro f hf0
    by_cases h : Summable (fun n => f (n + 1))
    · rw [tsum_eq_zero_add' h, hf0, zero_add]
    · rw [tsum_eq_zero_of_not_summable h,
        tsum_eq_zero_of_not_summable (fun h' => h ((summable_nat_add_iff 1).2 h'))]
  -- Φ
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℂ → ℂ, Φ = fun s => ((C:ℂ) * riemannZeta (s - θ) + dslope EM.gz 1 (s - 1)
      + deriv EM.gz (s - 1) / EM.gz (s - 1)) / (s - 1) - ER (s - 1) := ⟨_, rfl⟩
  have hDsum : ∀ s : ℂ, 2 < s.re → Summable (fun n : ℕ => ((cr n : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
    intro s hs
    have hg : Summable (fun n : ℕ => (C + 1) * ((n + 1 : ℕ) : ℝ) ^ (-(s.re - 1))) :=
      ((summable_nat_add_iff 1).2 ((Real.summable_nat_rpow (p := -(s.re - 1))).2 (by linarith))).mul_left _
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hg)
    have hpos : (0:ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcr_nn n), hnorm1]
    have hc := hcr_le n
    have hc' : cr n ≤ (C + 1) * ((n + 1 : ℕ) : ℝ) := by push_cast; nlinarith
    have hp : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ (-s.re) := by positivity
    have hadd := Real.rpow_add hpos 1 (-s.re)
    rw [Real.rpow_one] at hadd
    calc cr n * ((n + 1 : ℕ) : ℝ) ^ (-s.re) ≤ (C + 1) * ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right hc' hp
      _ = (C + 1) * ((n + 1 : ℕ) : ℝ) ^ ((1:ℝ) + -s.re) := by rw [hadd]; ring
      _ = (C + 1) * ((n + 1 : ℕ) : ℝ) ^ (-(s.re - 1)) := by congr 2; ring
  -- the identity on Re s > 3
  have hagree : ∀ s : ℂ, 3 < s.re →
      HasSum (fun n : ℕ => ((cr n : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)) (Φ s) := by
    intro s hs
    have hw : 1 < (s - 1).re := by simp; linarith
    have hs1 : s - 1 ≠ 0 := by intro e; rw [e] at hw; simp at hw
    have hne1 : s - 1 ≠ 1 := by intro e; rw [e] at hw; simp at hw
    have hz : riemannZeta (s - 1) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hw
    have hab := RM10_T_abel_identity α (C + 1) (s - 1) hw hK (hS (s - 1) hw).summable
    rw [(hS (s - 1) hw).tsum_eq] at hab
    simp only [hc_cast, sub_add_cancel] at hab
    have hEeq : ∑' n : ℕ, ((cr n : ℝ) : ℂ) * EM.emD (n:ℝ) s = ER (s - 1) := by
      rw [hERdef]
      simp only [sub_add_cancel]
      rw [shift _ (by simp [hcr0])]
      apply tsum_congr
      intro k
      push_cast
      rfl
    rw [hEeq] at hab
    have hV : (C:ℂ) * riemannZeta (s - θ) + riemannZeta (s - 1)
        - (-deriv riemannZeta (s - 1) / riemannZeta (s - 1))
        = (C:ℂ) * riemannZeta (s - θ) + dslope EM.gz 1 (s - 1) + deriv EM.gz (s - 1) / EM.gz (s - 1) := by
      have := zl (s - 1) hne1 hz
      linear_combination this
    have hsum := (hDsum s (by linarith)).hasSum
    convert hsum using 1
    rw [hΦdef]
    show _ = _
    rw [eq_comm, eq_sub_iff_add_eq, eq_div_iff hs1]
    linear_combination (-1:ℂ) * hab + hV
  -- Φ on thin strips
  have hgzd : ∀ z, DifferentiableAt ℂ EM.gz z := fun z => EM.gz_differentiable z
  have hdsl : ∀ z, DifferentiableAt ℂ (dslope EM.gz 1) z := fun z =>
    (((differentiableOn_dslope Filter.univ_mem).2 EM.gz_differentiable.differentiableOn) z
      (Set.mem_univ z)).differentiableAt Filter.univ_mem
  have hdgz : ∀ z, DifferentiableAt ℂ (deriv EM.gz) z := fun z =>
    (EM.gz_differentiable.analyticAt z).deriv.differentiableAt
  have hreop : ∀ a : ℝ, IsOpen {w : ℂ | a < w.re} := fun a => isOpen_lt continuous_const Complex.continuous_re
  have hΦat : ∀ s : ℂ, 0 < (s - 1).re → EM.gz (s - 1) ≠ 0 → s - (θ:ℂ) ≠ 1 → s - 1 ≠ 0 →
      DifferentiableAt ℂ Φ s := by
    intro s hre hg0 hzt hs1
    have h1 : DifferentiableAt ℂ (fun s : ℂ => s - 1) s := differentiableAt_id.sub_const 1
    have hz : DifferentiableAt ℂ (fun s : ℂ => riemannZeta (s - θ)) s :=
      (differentiableAt_riemannZeta hzt).comp s (differentiableAt_id.sub_const (θ:ℂ))
    have hq : DifferentiableAt ℂ (fun s : ℂ => dslope EM.gz 1 (s - 1)) s := (hdsl (s - 1)).comp s h1
    have hd : DifferentiableAt ℂ (fun s : ℂ => deriv EM.gz (s - 1)) s := (hdgz (s - 1)).comp s h1
    have hg : DifferentiableAt ℂ (fun s : ℂ => EM.gz (s - 1)) s := (hgzd (s - 1)).comp s h1
    have hE : DifferentiableAt ℂ (fun s : ℂ => ER (s - 1)) s :=
      ((hER (s - 1) hre).differentiableAt ((hreop 0).mem_nhds hre)).comp s h1
    rw [hΦdef]
    exact ((((hz.const_mul (C:ℂ)).add hq).add (hd.div hg hg0)).div h1 hs1).sub hE
  have hgz_ne : ∀ w : ℂ, (w ≠ 1 → riemannZeta w ≠ 0) → EM.gz w ≠ 0 := by
    intro w hw
    by_cases h1 : w = 1
    · rw [h1, EM.gz_one]; exact one_ne_zero
    · rw [EM.gz_of_ne h1]; exact mul_ne_zero (sub_ne_zero.2 h1) (hw h1)
  have hΦ : ∀ a : ℝ, θ + 1 < a → ∃ η > 0, DifferentiableOn ℂ Φ {s : ℂ | a - η < s.re ∧ |s.im| < η} := by
    intro a ha
    obtain ⟨η0, hη0, hstrip⟩ := RM10_zeta_strip (a - 1) (by linarith)
    refine ⟨min η0 ((a - 1 - θ) / 2), lt_min hη0 (by linarith), ?_⟩
    intro s hs
    obtain ⟨hsre, hsim⟩ := hs
    have hm1 := min_le_left η0 ((a - 1 - θ) / 2)
    have hm2 := min_le_right η0 ((a - 1 - θ) / 2)
    have hre1 : (s - 1).re = s.re - 1 := by simp
    have him1 : (s - 1).im = s.im := by simp
    have hwre : θ < (s - 1).re := by rw [hre1]; linarith
    refine (hΦat s (by linarith) (hgz_ne (s - 1) (fun h => hstrip (s - 1) (by rw [hre1]; linarith)
      (by rw [him1]; linarith) h)) ?_ ?_).differentiableWithinAt
    · intro e
      have : (s - (θ:ℂ)).re = 1 := by rw [e]; simp
      simp at this; linarith
    · intro e
      rw [e] at hwre; simp at hwre; linarith
  -- Landau's abscissa theorem
  have h3 : Summable (fun n : ℕ => cr n * ((n + 1 : ℕ) : ℝ) ^ (-(3:ℝ))) := by
    have h := (hDsum (3:ℂ) (by norm_num)).norm
    refine h.congr (fun n => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcr_nn n), hnorm1]
    simp
  have hconv := RM10_landau_abscissa cr hcr_nn (θ + 1) 3 (by linarith) h3 Φ hΦ hagree
  -- the Dirichlet series is analytic on Re s > θ + 1
  have hnormD : ∀ (n : ℕ) (s : ℂ), ‖((cr n : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)‖
      = cr n * ((n + 1 : ℕ) : ℝ) ^ (-s.re) := by
    intro n s
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcr_nn n), hnorm1]
  obtain ⟨Dz, hDzdef⟩ : ∃ Dz : ℂ → ℂ,
      Dz = fun s => ∑' n : ℕ, ((cr n : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s) := ⟨_, rfl⟩
  have hDd : DifferentiableOn ℂ Dz {s : ℂ | θ + 1 < s.re} := by
    intro z hz
    have hz' : θ + 1 < z.re := hz
    have hU : IsOpen {s : ℂ | (θ + 1 + z.re) / 2 < s.re} := hreop _
    have hzU : z ∈ {s : ℂ | (θ + 1 + z.re) / 2 < s.re} := by show (θ + 1 + z.re) / 2 < z.re; linarith
    have hone : ∀ n : ℕ, (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := fun n => by exact_mod_cast Nat.le_add_left 1 n
    have hd : DifferentiableOn ℂ Dz {s : ℂ | (θ + 1 + z.re) / 2 < s.re} := by
      rw [hDzdef]
      apply Complex.differentiableOn_tsum_of_summable_norm (hconv ((θ + 1 + z.re) / 2) (by linarith))
      · intro n s _
        apply DifferentiableAt.differentiableWithinAt
        apply DifferentiableAt.const_mul
        exact (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast (Nat.succ_pos n).ne'))
      · exact hU
      · intro n s hs
        have hs' : (θ + 1 + z.re) / 2 < s.re := hs
        rw [hnormD]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hone n) (by linarith)) (hcr_nn n)
    exact ((hd z hzU).differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt
  -- K and the ODE gz' = K gz on Re w > θ
  obtain ⟨Kf, hKdef⟩ : ∃ Kf : ℂ → ℂ, Kf = fun w => w * Dz (w + 1) + w * ER w
      - (C:ℂ) * riemannZeta (w + 1 - θ) - dslope EM.gz 1 w := ⟨_, rfl⟩
  have hKd : ∀ w : ℂ, θ < w.re → DifferentiableAt ℂ Kf w := by
    intro w hw
    have hw1 : θ + 1 < (w + 1).re := by simp; linarith
    have hDa : DifferentiableAt ℂ (fun w : ℂ => Dz (w + 1)) w :=
      ((hDd (w + 1) hw1).differentiableAt ((hreop _).mem_nhds hw1)).comp w (differentiableAt_id.add_const 1)
    have hw0 : 0 < w.re := by linarith
    have hEa : DifferentiableAt ℂ ER w := (hER w hw0).differentiableAt ((hreop 0).mem_nhds hw0)
    have hzt : w + 1 - (θ:ℂ) ≠ 1 := by
      intro e
      have : (w + 1 - (θ:ℂ)).re = 1 := by rw [e]; simp
      simp at this; linarith
    have hza : DifferentiableAt ℂ (fun w : ℂ => riemannZeta (w + 1 - θ)) w :=
      (differentiableAt_riemannZeta hzt).comp w ((differentiableAt_id.add_const 1).sub_const (θ:ℂ))
    rw [hKdef]
    exact (((differentiableAt_id.mul hDa).add (differentiableAt_id.mul hEa)).sub
      (hza.const_mul (C:ℂ))).sub (hdsl w)
  have hUo : IsOpen {w : ℂ | θ < w.re} := hreop θ
  have hUc : IsPreconnected {w : ℂ | θ < w.re} := (convex_halfSpace_re_gt θ).isPreconnected
  have hA1 : AnalyticOnNhd ℂ (deriv EM.gz) {w : ℂ | θ < w.re} := fun z _ =>
    (EM.gz_differentiable.analyticAt z).deriv
  have hA2 : AnalyticOnNhd ℂ (fun w => Kf w * EM.gz w) {w : ℂ | θ < w.re} := by
    apply DifferentiableOn.analyticOnNhd _ hUo
    intro w hw
    exact ((hKd w hw).mul (hgzd w)).differentiableWithinAt
  have h3U : ((3:ℝ) : ℂ) ∈ {w : ℂ | θ < w.re} := by show θ < ((3:ℝ):ℂ).re; simp; linarith
  have hev : deriv EM.gz =ᶠ[𝓝 ((3:ℝ) : ℂ)] fun w => Kf w * EM.gz w := by
    filter_upwards [(hreop 2).mem_nhds (by simp : (2:ℝ) < ((3:ℝ):ℂ).re)] with w hw
    have hw' : 2 < w.re := hw
    have hw1 : w ≠ 1 := by intro e; rw [e] at hw'; simp at hw'; linarith
    have hw0 : w ≠ 0 := by intro e; rw [e] at hw'; simp at hw'; linarith
    have hzw : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by linarith)
    have hg0 : EM.gz w ≠ 0 := hgz_ne w (fun _ => hzw)
    have hD : Dz (w + 1) = Φ (w + 1) := by
      rw [hDzdef]
      exact (hagree (w + 1) (by simp; linarith)).tsum_eq
    rw [hKdef]
    show deriv EM.gz w = (w * Dz (w + 1) + w * ER w - (C:ℂ) * riemannZeta (w + 1 - θ) - dslope EM.gz 1 w) * EM.gz w
    rw [hD, hΦdef]
    simp only [add_sub_cancel_right]
    field_simp
    ring
  have hode := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hA1 hA2 hUc h3U hev
  -- the end: no zero right of θ
  intro ρ hρ hzero
  by_cases hρ1 : 1 ≤ ρ.re
  · exact riemannZeta_ne_zero_of_one_le_re hρ1 hzero
  push_neg at hρ1
  have hρne : ρ ≠ 1 := by intro e; rw [e] at hρ1; simp at hρ1
  have hgρ : EM.gz ρ = 0 := by rw [EM.gz_of_ne hρne, hzero, mul_zero]
  have hnz : ¬ ∀ᶠ z in 𝓝 ρ, EM.gz z = 0 := by
    intro h
    have hall := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun z _ => EM.gz_differentiable.analyticAt z) isPreconnected_univ (Set.mem_univ ρ) h
    have h2 := hall (Set.mem_univ (2:ℂ))
    simp only [Pi.zero_apply] at h2
    rw [EM.gz_of_ne (by norm_num)] at h2
    have hz2 : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
    exact mul_ne_zero (by norm_num) hz2 h2
  have hodeρ : ∀ᶠ z in 𝓝 ρ, deriv EM.gz z = Kf z * EM.gz z := by
    filter_upwards [hUo.mem_nhds hρ] with z hz
    exact hode hz
  exact RM10b_no_zero_of_ode EM.gz Kf ρ (EM.gz_differentiable.analyticAt ρ)
    (hKd ρ hρ).continuousAt hnz hodeρ hgρ

#print axioms RM10_T_core
