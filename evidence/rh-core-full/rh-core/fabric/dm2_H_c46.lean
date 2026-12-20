import Mathlib
open Complex

namespace EM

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

noncomputable def Rr (σ t : ℝ) : ℝ := (σ-1) + (2:ℝ)^(-σ)*((σ+1)*Real.cos (t*Real.log 2) + t*Real.sin (t*Real.log 2))
noncomputable def Ii (σ t : ℝ) : ℝ := t + (2:ℝ)^(-σ)*(t*Real.cos (t*Real.log 2) - (σ+1)*Real.sin (t*Real.log 2))
def CN2 (σ t : ℝ) : Prop := (σ^2+t^2)*((σ-1)^2+t^2)*((2:ℝ)^(-σ))^2 < σ^2*(Rr σ t^2 + Ii σ t^2)

theorem CN2_of_abs (σ t : ℝ) (h : CN2 σ |t|) : CN2 σ t := by
  unfold CN2 Rr Ii at *
  rcases abs_cases t with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1] at h; exact h
  · rw [h1] at h
    simp only [neg_mul, Real.cos_neg, Real.sin_neg, sq_abs, neg_sq] at h ⊢
    nlinarith [h]

theorem w_eq (s : ℂ) : (2:ℂ)^(-s) = ⟨(2:ℝ)^(-s.re)*Real.cos (s.im*Real.log 2), -((2:ℝ)^(-s.re)*Real.sin (s.im*Real.log 2))⟩ := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num)]
  have hre : (Complex.log 2).re = Real.log 2 := by
    rw [Complex.log_re]; simp
  have him : (Complex.log 2).im = 0 := by
    rw [Complex.log_im]; simpa using Complex.arg_ofReal_of_nonneg (x := 2) (by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num)]
  apply Complex.ext
  · simp [Complex.exp_re, hre, him, mul_comm]
  · simp [Complex.exp_im, hre, him, mul_comm]
theorem zeta_ne_zero_N2 (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) (hC : CN2 s.re s.im) :
    riemannZeta s ≠ 0 := by
  apply zeta_ne_zero_of_main_gt 2 (by norm_num) s h0 h1
  have hu : s - 1 ≠ 0 := sub_ne_zero.2 h1
  set w : ℂ := (2:ℂ)^(-s) with hw
  have h2 : (2:ℂ)^(1-s) = 2*w := by
    rw [hw, Complex.cpow_sub _ _ (by norm_num), Complex.cpow_neg, Complex.cpow_one]; ring
  have h3 : (1:ℂ)/(((1:ℕ):ℂ)+1)^s = w := by
    rw [hw, Complex.cpow_neg]; norm_num
  have hsum : ∑ n ∈ Finset.range 2, 1 / ((n : ℂ) + 1) ^ s + ((2:ℕ) : ℂ) ^ (1 - s) / (s - 1)
      = ((s - 1) + w * (s + 1)) / (s - 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_ofNat, h2]
    simp only [Nat.cast_zero, zero_add, Complex.one_cpow, div_one] 
    rw [h3]
    field_simp
    ring
  rw [hsum, norm_div]
  have hwre : w.re = (2:ℝ)^(-s.re)*Real.cos (s.im*Real.log 2) := by rw [hw, w_eq]
  have hwim : w.im = -((2:ℝ)^(-s.re)*Real.sin (s.im*Real.log 2)) := by rw [hw, w_eq]
  have hQ : ‖(s - 1) + w * (s + 1)‖^2 = Rr s.re s.im ^2 + Ii s.re s.im ^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im, hwre, hwim]
    unfold Rr Ii
    ring
  have hs2 : ‖s‖^2 = s.re^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hu2 : ‖s - 1‖^2 = (s.re-1)^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hun : 0 < ‖s - 1‖ := norm_pos_iff.2 hu
  simp only [Nat.cast_ofNat]
  rw [div_lt_div_iff₀ h0 hun]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  have : (‖s‖ * 2 ^ (-s.re) * ‖s - 1‖)^2 = (s.re^2 + s.im^2) * ((s.re-1)^2 + s.im^2) * ((2:ℝ)^(-s.re))^2 := by
    rw [mul_pow, mul_pow, hs2, hu2]; ring
  rw [this, mul_pow, hQ]
  unfold CN2 at hC
  linarith
theorem two_rpow_lo (q : ℝ) (k m : ℕ) (hq : 0 ≤ q) (hm : 0 < m) (h : q^m * 2^k ≤ 1) :
    q ≤ (2:ℝ)^(-((k:ℝ)/m)) := by
  have h2 : (0:ℝ) < 2^k := by positivity
  have e : ((2:ℝ)^(-((k:ℝ)/m)))^m = 1 / 2^k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have : -((k:ℝ)/m) * m = -(k:ℝ) := by field_simp
    rw [this, Real.rpow_neg (by norm_num), Real.rpow_natCast]; simp
  have hp : 0 ≤ (2:ℝ)^(-((k:ℝ)/m)) := by positivity
  by_contra hc
  push_neg at hc
  have := pow_lt_pow_left₀ hc hp (Nat.pos_iff_ne_zero.1 hm)
  rw [e] at this
  have h3 : q^m ≤ 1 / 2^k := by rw [le_div_iff₀ h2]; exact h
  linarith

theorem two_rpow_hi (q : ℝ) (k m : ℕ) (hq : 0 ≤ q) (hm : 0 < m) (h : 1 ≤ q^m * 2^k) :
    (2:ℝ)^(-((k:ℝ)/m)) ≤ q := by
  have h2 : (0:ℝ) < 2^k := by positivity
  have e : ((2:ℝ)^(-((k:ℝ)/m)))^m = 1 / 2^k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have : -((k:ℝ)/m) * m = -(k:ℝ) := by field_simp
    rw [this, Real.rpow_neg (by norm_num), Real.rpow_natCast]; simp
  by_contra hc
  push_neg at hc
  have := pow_lt_pow_left₀ hc hq (Nat.pos_iff_ne_zero.1 hm)
  rw [e] at this
  have h3 : 1 / 2^k ≤ q^m := by rw [div_le_iff₀ h2]; linarith
  linarith

theorem sqaux (a σ R Iv Rl Il : ℝ) (ha : 0 ≤ a) (h1 : a * Rl ≤ σ * R) (h2 : a * Il ≤ σ * Iv)
    (h3 : 0 ≤ a * Rl) (h4 : 0 ≤ a * Il) : a^2*(Rl^2 + Il^2) ≤ σ^2*(R^2+Iv^2) := by
  have e1 := pow_le_pow_left₀ h3 h1 2
  have e2 := pow_le_pow_left₀ h4 h2 2
  rw [mul_pow] at e1 e2 
  rw [mul_pow] at e1 e2
  nlinarith

set_option maxHeartbeats 4000000 in
theorem box2 (a b τ0 τ1 r0 r1 clo elo k Rlo : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hτ0 : 0 ≤ τ0) (hτ : τ0 ≤ τ1) (hτ1 : τ1 ≤ 1)
    (hr0 : 0 < r0) (hr0' : r0 ≤ (2:ℝ)^(-b)) (hr1 : (2:ℝ)^(-a) ≤ r1)
    (hclo : clo ≤ 1 - (τ1*(6932/10000))^2/2) (hclo0 : 0 ≤ clo)
    (helo : elo ≤ τ0^2*(693/1000)*(1 - (τ1*(6932/10000))^2/4)) (helo0 : 0 ≤ elo)
    (hk : k ≤ 1 + r0*clo - (b+1)*r1*(6932/10000)) (hk0 : 0 ≤ k)
    (hR0 : 0 ≤ Rlo) (hR : Rlo ≤ (a-1) + (a+1)*r0*clo + r0*elo)
    (hnum : r1^2*(b^2+τ1^2)*((1-a)^2+τ1^2) < a^2*(Rlo^2 + (τ0*k)^2))
    (σ τ : ℝ) (h1 : a ≤ σ) (h2 : σ ≤ b) (h3 : τ0 ≤ τ) (h4 : τ ≤ τ1) : CN2 σ τ := by
  unfold CN2 Rr Ii
  have hL0 : (693/1000:ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hL1 : Real.log 2 < 6932/10000 := by have := Real.log_two_lt_d9; linarith
  set L := Real.log 2 with hL
  set r : ℝ := (2:ℝ)^(-σ) with hr
  have hrlo : r0 ≤ r := le_trans hr0' (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have hrhi : r ≤ r1 := le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hr1
  have hτpos : 0 ≤ τ := le_trans hτ0 h3
  set x := τ * L with hx
  have hx0 : 0 ≤ x := by positivity
  have hxle : x ≤ τ1 * (6932/10000) := by rw [hx]; nlinarith
  have hx1 : x ≤ 1 := by linarith
  -- cos bound
  have hc : clo ≤ Real.cos x := by
    have := Real.one_sub_sq_div_two_le_cos (x := x)
    have : x^2 ≤ (τ1 * (6932/10000))^2 := by gcongr
    linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  have hc1 : Real.cos x ≤ 1 := Real.cos_le_one x
  have hs1 : Real.sin x ≤ x := Real.sin_le hx0
  have hs0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_gt_three])
  have hs2 : x - x^3/4 ≤ Real.sin x := by
    rcases hx0.eq_or_lt with h | h
    · rw [← h]; simp
    · exact (Real.sin_gt_sub_cube h hx1).le
  -- e' = τ sin x lower bound
  have he : elo ≤ τ * Real.sin x := by
    have h5 : τ * (x - x^3/4) ≤ τ * Real.sin x := by gcongr
    have h6 : τ * (x - x^3/4) = τ^2 * L * (1 - x^2/4) := by rw [hx]; ring
    have h7 : x^2 ≤ (τ1 * (6932/10000))^2 := by gcongr
    have h8 : τ0^2 * (693/1000) * (1 - (τ1*(6932/10000))^2/4) ≤ τ^2 * L * (1 - x^2/4) := by
      have hpos : 0 ≤ 1 - (τ1*(6932/10000))^2/4 := by nlinarith
      have : 1 - (τ1*(6932/10000))^2/4 ≤ 1 - x^2/4 := by linarith
      calc τ0^2 * (693/1000) * (1 - (τ1*(6932/10000))^2/4) ≤ τ^2 * L * (1 - (τ1*(6932/10000))^2/4) := by gcongr
        _ ≤ _ := by gcongr
    linarith
  have hR' : Rlo ≤ (σ-1) + r*((σ+1)*Real.cos x + τ*Real.sin x) := by
    have hrpos : 0 < r := lt_of_lt_of_le hr0 hrlo
    have e1 : (a+1)*r0*clo ≤ (σ+1)*r*Real.cos x := by
      calc (a+1)*r0*clo ≤ (σ+1)*r*clo := mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hrlo hr0.le (by linarith)) hclo0
        _ ≤ (σ+1)*r*Real.cos x := mul_le_mul_of_nonneg_left hc (mul_nonneg (by linarith) hrpos.le)
    have e2 : r0*elo ≤ r*(τ*Real.sin x) := mul_le_mul hrlo he helo0 hrpos.le
    have e3 : (σ-1) + r*((σ+1)*Real.cos x + τ*Real.sin x) = (σ-1) + (σ+1)*r*Real.cos x + r*(τ*Real.sin x) := by ring
    rw [e3]; linarith
  have hI' : τ0 * k ≤ τ + r*(τ*Real.cos x - (σ+1)*Real.sin x) := by
    have hrpos0 : 0 < r := lt_of_lt_of_le hr0 hrlo
    have e1 : r0*clo ≤ r*Real.cos x := mul_le_mul hrlo hc hclo0 hrpos0.le
    have hrpos : 0 < r := hrpos0
    have hs1' : 0 < σ + 1 := by linarith
    have e2 : (σ+1)*r*L ≤ (b+1)*r1*(6932/10000) := by
      have a1 : (σ+1)*r ≤ (b+1)*r1 := mul_le_mul (by linarith) hrhi hrpos.le (by linarith)
      have a2 : 0 ≤ (σ+1)*r := by positivity
      calc (σ+1)*r*L ≤ (σ+1)*r*(6932/10000) := mul_le_mul_of_nonneg_left hL1.le a2
        _ ≤ _ := mul_le_mul_of_nonneg_right a1 (by norm_num)
    have e3 : τ * ((σ+1)*r*L) ≥ (σ+1)*r*Real.sin x := by
      have : (σ+1)*r*Real.sin x ≤ (σ+1)*r*x := mul_le_mul_of_nonneg_left hs1 (by positivity)
      have h9 : τ * ((σ+1)*r*L) = (σ+1)*r*x := by rw [hx]; ring
      linarith
    have e4 : τ * k ≤ τ * (1 + r*Real.cos x - (σ+1)*r*L) := by
      apply mul_le_mul_of_nonneg_left _ hτpos; linarith
    have e5 : τ0 * k ≤ τ * k := mul_le_mul_of_nonneg_right h3 hk0
    have e6 : τ * (1 + r*Real.cos x - (σ+1)*r*L) = τ + r*(τ*Real.cos x) - τ * ((σ+1)*r*L) := by ring
    have e7 : r*(τ*Real.cos x - (σ+1)*Real.sin x) = r*(τ*Real.cos x) - (σ+1)*r*Real.sin x := by ring
    rw [e7]; linarith
  have hRq : a * Rlo ≤ σ * ((σ-1) + r*((σ+1)*Real.cos x + τ*Real.sin x)) := by
    exact mul_le_mul h1 hR' hR0 (by linarith)
  have hIq : a * (τ0*k) ≤ σ * (τ + r*(τ*Real.cos x - (σ+1)*Real.sin x)) := by
    exact mul_le_mul h1 hI' (mul_nonneg hτ0 hk0) (by linarith)
  have hsq : a^2*(Rlo^2 + (τ0*k)^2) ≤ σ^2 * (((σ-1) + r*((σ+1)*Real.cos x + τ*Real.sin x))^2 + (τ + r*(τ*Real.cos x - (σ+1)*Real.sin x))^2) := by
    exact sqaux a σ _ _ Rlo (τ0*k) ha.le hRq hIq (mul_nonneg ha.le hR0) (mul_nonneg ha.le (mul_nonneg hτ0 hk0))
  have hlhs : (σ^2+τ^2)*((σ-1)^2+τ^2)*r^2 ≤ r1^2*(b^2+τ1^2)*((1-a)^2+τ1^2) := by
    have hrpos : 0 < r := lt_of_lt_of_le hr0 hrlo
    have hr' : r^2 ≤ r1^2 := pow_le_pow_left₀ hrpos.le hrhi 2
    have hσ2 : σ^2 ≤ b^2 := pow_le_pow_left₀ (by linarith) h2 2
    have hτ2 : τ^2 ≤ τ1^2 := pow_le_pow_left₀ hτpos h4 2
    have hs3 : (1-σ)^2 ≤ (1-a)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have e1 : σ^2+τ^2 ≤ b^2+τ1^2 := by linarith
    have e2 : (σ-1)^2+τ^2 ≤ (1-a)^2+τ1^2 := by nlinarith
    have e0 : 0 ≤ (σ-1)^2+τ^2 := by positivity
    have e00 : 0 ≤ σ^2+τ^2 := by positivity
    calc (σ^2+τ^2)*((σ-1)^2+τ^2)*r^2 ≤ ((b^2+τ1^2)*((1-a)^2+τ1^2))*r1^2 :=
          mul_le_mul (mul_le_mul e1 e2 e0 (by positivity)) hr' (by positivity) (by positivity)
      _ = _ := by ring
  linarith
theorem box2n (ka kb : ℕ) (τ0 τ1 r0 r1 clo elo k Rlo : ℝ)
    (ha : 0 < ka) (hab : ka ≤ kb) (hb : kb < 64)
    (hτ0 : 0 ≤ τ0) (hτ : τ0 ≤ τ1) (hτ1 : τ1 ≤ 1)
    (hr0 : 0 < r0) (hr1 : 0 < r1) (hr0' : r0^64 * 2^kb ≤ 1) (hr1' : 1 ≤ r1^64 * 2^ka)
    (hclo : clo ≤ 1 - (τ1*(6932/10000))^2/2) (hclo0 : 0 ≤ clo)
    (helo : elo ≤ τ0^2*(693/1000)*(1 - (τ1*(6932/10000))^2/4)) (helo0 : 0 ≤ elo)
    (hk : k ≤ 1 + r0*clo - (((kb:ℝ)/64)+1)*r1*(6932/10000)) (hk0 : 0 ≤ k)
    (hR0 : 0 ≤ Rlo) (hR : Rlo ≤ (((ka:ℝ)/64)-1) + (((ka:ℝ)/64)+1)*r0*clo + r0*elo)
    (hnum : r1^2*((((kb:ℝ)/64))^2+τ1^2)*((1-((ka:ℝ)/64))^2+τ1^2) < ((ka:ℝ)/64)^2*(Rlo^2 + (τ0*k)^2))
    (σ τ : ℝ) (h1 : (ka:ℝ)/64 ≤ σ) (h2 : σ ≤ (kb:ℝ)/64) (h3 : τ0 ≤ τ) (h4 : τ ≤ τ1) : CN2 σ τ := by
  have hka : (0:ℝ) < ka := by exact_mod_cast ha
  have hkab : (ka:ℝ) ≤ kb := by exact_mod_cast hab
  have hkb : (kb:ℝ) < 64 := by exact_mod_cast hb
  have hlo := two_rpow_lo r0 kb 64 hr0.le (by norm_num) (by exact_mod_cast hr0')
  have hhi := two_rpow_hi r1 ka 64 hr1.le (by norm_num) (by exact_mod_cast hr1')
  exact box2 ((ka:ℝ)/64) ((kb:ℝ)/64) τ0 τ1 r0 r1 clo elo k Rlo (by positivity) (by gcongr) (by rw [div_lt_one (by norm_num)]; exact hkb) hτ0 hτ hτ1 hr0 hlo hhi hclo hclo0 helo helo0 hk hk0 hR0 hR hnum σ τ h1 h2 h3 h4
theorem strip2_b0 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : 0 ≤ τ) (h4 : τ ≤ (27/200)) : CN2 σ τ :=
  box2n 32 40 0 (27/200) (648417/1000000) (707109/1000000) (2489053/2500000) 0 (8490547/10000000) (936733/2000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b1 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : 0 ≤ τ) (h4 : τ ≤ (27/200)) : CN2 σ τ :=
  box2n 40 48 0 (27/200) (594601/1000000) (324211/500000) (2489053/2500000) 0 (4026983/5000000) (5869957/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b2 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (27/200) ≤ τ) (h4 : τ ≤ (81/400)) : CN2 σ τ :=
  box2n 32 36 (27/200) (81/400) (5417/8000) (707109/1000000) (9901477/10000000) (125677/10000000) (9045663/10000000) (1028381/2000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b3 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (27/200) ≤ τ) (h4 : τ ≤ (81/400)) : CN2 σ τ :=
  box2n 36 40 (27/200) (81/400) (648417/1000000) (67713/100000) (9901477/10000000) (125677/10000000) (1758551/2000000) (5738187/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b4 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (81/400) ≤ τ) (h4 : τ ≤ (27/100)) : CN2 σ τ :=
  box2n 32 36 (81/400) (27/100) (5417/8000) (707109/1000000) (614053/625000) (70421/2500000) (359751/400000) (516971/1000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b5 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (81/400) ≤ τ) (h4 : τ ≤ (27/100)) : CN2 σ τ :=
  box2n 36 40 (81/400) (27/100) (648417/1000000) (67713/100000) (614053/625000) (70421/2500000) (8743067/10000000) (1440427/2500000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b6 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (27/200) ≤ τ) (h4 : τ ≤ (27/100)) : CN2 σ τ :=
  box2n 40 48 (27/200) (27/100) (594601/1000000) (324211/500000) (614053/625000) (125193/10000000) (7975857/10000000) (5817469/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b7 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (27/100) ≤ τ) (h4 : τ ≤ (27/80)) : CN2 σ τ :=
  box2n 32 36 (27/100) (27/80) (5417/8000) (707109/1000000) (389053/400000) (124571/2500000) (8927063/10000000) (5216307/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b8 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (27/100) ≤ τ) (h4 : τ ≤ (27/80)) : CN2 σ τ :=
  box2n 36 40 (27/100) (27/80) (648417/1000000) (67713/100000) (389053/400000) (124571/2500000) (8679183/10000000) (5802337/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b9 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (27/80) ≤ τ) (h4 : τ ≤ (297/800)) : CN2 σ τ :=
  box2n 32 36 (27/80) (297/800) (5417/8000) (707109/1000000) (9668853/10000000) (7763/100000) (8888147/10000000) (1069237/2000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b10 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (297/800) ≤ τ) (h4 : τ ≤ (81/200)) : CN2 σ τ :=
  box2n 32 36 (297/800) (81/200) (5417/8000) (707109/1000000) (2401477/2500000) (936317/10000000) (4422763/5000000) (1347651/2500000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b11 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (27/80) ≤ τ) (h4 : τ ≤ (81/200)) : CN2 σ τ :=
  box2n 36 40 (27/80) (81/200) (648417/1000000) (67713/100000) (2401477/2500000) (96727/1250000) (8601103/10000000) (1464749/2500000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b12 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (27/100) ≤ τ) (h4 : τ ≤ (81/200)) : CN2 σ τ :=
  box2n 40 48 (27/100) (81/200) (594601/1000000) (324211/500000) (2401477/2500000) (247621/5000000) (313827/400000) (1165191/2000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b13 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (81/200) ≤ τ) (h4 : τ ≤ (351/800)) : CN2 σ τ :=
  box2n 32 34 (81/200) (351/800) (43247/62500) (707109/1000000) (9537489/10000000) (555203/5000000) (9093787/10000000) (2833787/5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b14 (σ τ : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (81/200) ≤ τ) (h4 : τ ≤ (351/800)) : CN2 σ τ :=
  box2n 34 36 (81/200) (351/800) (5417/8000) (691957/1000000) (9537489/10000000) (555203/5000000) (560207/625000) (2976653/5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b15 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (351/800) ≤ τ) (h4 : τ ≤ (189/400)) : CN2 σ τ :=
  box2n 32 34 (351/800) (189/400) (43247/62500) (707109/1000000) (9463597/10000000) (81141/625000) (4521329/5000000) (5720863/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b16 (σ τ : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (351/800) ≤ τ) (h4 : τ ≤ (189/400)) : CN2 σ τ :=
  box2n 34 36 (351/800) (189/400) (5417/8000) (691957/1000000) (9463597/10000000) (81141/625000) (4456639/5000000) (6003889/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b17 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (81/200) ≤ τ) (h4 : τ ≤ (189/400)) : CN2 σ τ :=
  box2n 36 40 (81/200) (189/400) (648417/1000000) (67713/100000) (9463597/10000000) (553103/5000000) (4254413/5000000) (296517/500000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b18 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (189/400) ≤ τ) (h4 : τ ≤ (783/1600)) : CN2 σ τ :=
  box2n 32 34 (189/400) (783/1600) (43247/62500) (707109/1000000) (4712299/5000000) (1502653/10000000) (1126959/1250000) (5821817/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b19 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (783/1600) ≤ τ) (h4 : τ ≤ (81/160)) : CN2 σ τ :=
  box2n 32 33 (783/1600) (81/160) (699487/1000000) (707109/1000000) (9384231/10000000) (1608553/10000000) (9135039/10000000) (5971383/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b20 (σ τ : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (783/1600) ≤ τ) (h4 : τ ≤ (81/160)) : CN2 σ τ :=
  box2n 33 34 (783/1600) (81/160) (43247/62500) (174873/250000) (9384231/10000000) (1608553/10000000) (566787/625000) (6110907/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b21 (σ τ : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (189/400) ≤ τ) (h4 : τ ≤ (81/160)) : CN2 σ τ :=
  box2n 34 36 (189/400) (81/160) (5417/8000) (691957/1000000) (9384231/10000000) (1499531/10000000) (4429769/5000000) (6057887/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b22 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (81/160) ≤ τ) (h4 : τ ≤ (837/1600)) : CN2 σ τ :=
  box2n 32 33 (81/160) (837/1600) (699487/1000000) (707109/1000000) (291953/312500) (858847/5000000) (4552923/5000000) (187623/312500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b23 (σ τ : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (81/160) ≤ τ) (h4 : τ ≤ (837/1600)) : CN2 σ τ :=
  box2n 33 34 (81/160) (837/1600) (43247/62500) (174873/250000) (291953/312500) (858847/5000000) (9039713/10000000) (3071329/5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b24 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (837/1600) ≤ τ) (h4 : τ ≤ (1701/3200)) : CN2 σ τ :=
  box2n 32 33 (837/1600) (1701/3200) (699487/1000000) (707109/1000000) (1864223/2000000) (229011/1250000) (909089/1000000) (6061519/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b25 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (1701/3200) ≤ τ) (h4 : τ ≤ (3429/6400)) : CN2 σ τ :=
  box2n 32 33 (1701/3200) (3429/6400) (699487/1000000) (707109/1000000) (1163787/1250000) (378121/2000000) (4541661/5000000) (60911/100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b26 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (3429/6400) ≤ τ) (h4 : τ ≤ (27/50)) : CN2 σ τ :=
  box2n 32 33 (3429/6400) (27/50) (699487/1000000) (707109/1000000) (145303/156250) (1919649/10000000) (1815139/2000000) (243999/400000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b27 (σ τ : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (837/1600) ≤ τ) (h4 : τ ≤ (27/50)) : CN2 σ τ :=
  box2n 33 34 (837/1600) (27/50) (43247/62500) (174873/250000) (145303/156250) (457507/2500000) (9009887/10000000) (6175183/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b28 (σ τ : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (81/160) ≤ τ) (h4 : τ ≤ (27/50)) : CN2 σ τ :=
  box2n 34 36 (81/160) (27/50) (5417/8000) (691957/1000000) (145303/156250) (856933/5000000) (8802091/10000000) (3057527/5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b29 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (189/400) ≤ τ) (h4 : τ ≤ (27/50)) : CN2 σ τ :=
  box2n 36 40 (189/400) (27/50) (648417/1000000) (67713/100000) (145303/156250) (186621/1250000) (525147/625000) (6014759/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b30 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (81/200) ≤ τ) (h4 : τ ≤ (27/50)) : CN2 σ τ :=
  box2n 40 48 (81/200) (27/50) (594601/1000000) (324211/500000) (145303/156250) (548437/5000000) (383171/500000) (2943761/5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

set_option maxHeartbeats 8000000 in
theorem strip2 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : 0 ≤ τ) (h4 : τ ≤ (27/50)) : CN2 σ τ := by
  rcases le_total τ (27/100) with hh | hh
  · 
    rcases le_total τ (27/200) with hh | hh
    · 
      rcases le_total σ (5/8) with hh | hh
      · 
        exact strip2_b0 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
      · 
        exact strip2_b1 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
    · 
      rcases le_total σ (5/8) with hh | hh
      · 
        rcases le_total τ (81/400) with hh | hh
        · 
          rcases le_total σ (9/16) with hh | hh
          · 
            exact strip2_b2 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            exact strip2_b3 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          rcases le_total σ (9/16) with hh | hh
          · 
            exact strip2_b4 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            exact strip2_b5 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
      · 
        exact strip2_b6 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
  · 
    rcases le_total τ (81/200) with hh | hh
    · 
      rcases le_total σ (5/8) with hh | hh
      · 
        rcases le_total τ (27/80) with hh | hh
        · 
          rcases le_total σ (9/16) with hh | hh
          · 
            exact strip2_b7 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            exact strip2_b8 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          rcases le_total σ (9/16) with hh | hh
          · 
            rcases le_total τ (297/800) with hh | hh
            · 
              exact strip2_b9 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact strip2_b10 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            exact strip2_b11 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
      · 
        exact strip2_b12 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
    · 
      rcases le_total σ (5/8) with hh | hh
      · 
        rcases le_total τ (189/400) with hh | hh
        · 
          rcases le_total σ (9/16) with hh | hh
          · 
            rcases le_total τ (351/800) with hh | hh
            · 
              rcases le_total σ (17/32) with hh | hh
              · 
                exact strip2_b13 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                exact strip2_b14 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              rcases le_total σ (17/32) with hh | hh
              · 
                exact strip2_b15 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                exact strip2_b16 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            exact strip2_b17 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          rcases le_total σ (9/16) with hh | hh
          · 
            rcases le_total τ (81/160) with hh | hh
            · 
              rcases le_total σ (17/32) with hh | hh
              · 
                rcases le_total τ (783/1600) with hh | hh
                · 
                  exact strip2_b18 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  rcases le_total σ (33/64) with hh | hh
                  · 
                    exact strip2_b19 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                  · 
                    exact strip2_b20 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                exact strip2_b21 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              rcases le_total σ (17/32) with hh | hh
              · 
                rcases le_total τ (837/1600) with hh | hh
                · 
                  rcases le_total σ (33/64) with hh | hh
                  · 
                    exact strip2_b22 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                  · 
                    exact strip2_b23 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  rcases le_total σ (33/64) with hh | hh
                  · 
                    rcases le_total τ (1701/3200) with hh | hh
                    · 
                      exact strip2_b24 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                    · 
                      rcases le_total τ (3429/6400) with hh | hh
                      · 
                        exact strip2_b25 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                      · 
                        exact strip2_b26 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                  · 
                    exact strip2_b27 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                exact strip2_b28 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            exact strip2_b29 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
      · 
        exact strip2_b30 σ τ (by linarith) (by linarith) (by linarith) (by linarith)

theorem zeta_ne_zero_low2 (s : ℂ) (h1 : 1/2 ≤ s.re) (h2 : s.re < 1) (h3 : |s.im| ≤ 27/50) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  have h0 : 0 < s.re := by linarith
  by_cases hs : s.re ≤ 3/4
  · exact zeta_ne_zero_N2 s h0 hs1 (CN2_of_abs _ _ (strip2 s.re |s.im| h1 hs (abs_nonneg _) h3))
  · push_neg at hs
    apply zeta_ne_zero_parabola s (by linarith) h2
    have h5 : s.im^2 ≤ (27/50)^2 := by
      rw [← sq_abs s.im]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    linarith

end EM

#print axioms EM.zeta_ne_zero_low2

namespace EM

noncomputable def emQ (x : ℝ) : ℝ := (x ^ 2 - x + 1 / 6) / 2

noncomputable def emR (a : ℝ) (s : ℂ) : ℂ :=
  emD a s - ((((a:ℝ):ℂ) ^ (-s) - (((a + 1 : ℝ)) : ℂ) ^ (-s)) / 2)
    - s / 12 * ((((a + 1 : ℝ)) : ℂ) ^ (-s - 1) - ((a:ℝ):ℂ) ^ (-s - 1))

theorem emR_integral (a : ℝ) (ha : 0 < a) (s : ℂ) (hs : s ≠ 1) :
    emR a s = s * (s + 1) * ∫ u in a..(a+1), ((emQ (u - a) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2) := by
  have h1s : (1 - s) ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  set G : ℝ → ℂ := fun u => (u : ℂ) ^ (1 - s) / (1 - s) - (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s)
      - s * ((emQ (u - a) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) + (u : ℂ) ^ (-s) / 2 with hG
  have hF : ∀ x ∈ Set.uIcc a (a+1),
      HasDerivAt G (s * (s + 1) * (((emQ (x - a) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2))) x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    have hsl := Complex.ofReal_mem_slitPlane.2 hxp
    have d1 := (Complex.hasStrictDerivAt_cpow_const (c := -s) hsl).hasDerivAt.comp_ofReal
    have d2 := (Complex.hasStrictDerivAt_cpow_const (c := 1 - s) hsl).hasDerivAt.comp_ofReal
    have d3 := (Complex.hasStrictDerivAt_cpow_const (c := -s - 1) hsl).hasDerivAt.comp_ofReal
    have d0 : HasDerivAt (fun u : ℝ => (((u - a : ℝ)) : ℂ)) 1 x := by
      have := ((hasDerivAt_id x).sub_const a).ofReal_comp
      simpa using this
    have dq : HasDerivAt (fun u : ℝ => ((emQ (u - a) : ℝ) : ℂ)) ((((x - a) - 1/2 : ℝ)) : ℂ) x := by
      have h : HasDerivAt (fun u : ℝ => emQ (u - a)) ((x - a) - 1/2) x := by
        have h0 := (((hasDerivAt_id x).sub_const a).pow 2).sub ((hasDerivAt_id x).sub_const a)
        have h1 := (h0.add_const (1/6)).div_const 2
        convert h1 using 1
        simp; ring
      exact h.ofReal_comp
    have := (((d2.div_const (1 - s)).sub (d0.mul d1)).sub ((dq.const_mul s).mul d3)).add (d1.div_const 2)
    convert this using 1
    have e1 : (1 - s - 1) = -s := by ring
    have e2 : (-s - 1 - 1) = -s - 2 := by ring
    simp only [e1, e2]
    rw [mul_div_cancel_left₀ _ h1s]
    push_cast
    ring
  have hcont : ContinuousOn
      (fun x : ℝ => s * (s + 1) * (((emQ (x - a) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2))) (Set.uIcc a (a+1)) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.mul
    · unfold emQ; fun_prop
    exact (Complex.hasStrictDerivAt_cpow_const (c := -s - 2) (Complex.ofReal_mem_slitPlane.2 hxp)).hasDerivAt.continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable)
  rw [intervalIntegral.integral_const_mul] at hI
  rw [hI]
  simp only [hG, emR, emD, emQ]
  rw [show (s - 1) = -(1 - s) by ring]
  push_cast
  field_simp
  ring

theorem emR_bound_tele (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emR a s‖ ≤ ‖s‖ * ‖s + 1‖ / 12 * ((a ^ (-(s.re + 1)) - (a + 1) ^ (-(s.re + 1))) / (s.re + 1)) := by
  rw [emR_integral a ha s hs, norm_mul, norm_mul]
  have hq : ∀ u ∈ Set.Icc a (a+1),
      ‖((emQ (u - a) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)‖ ≤ (1/12) * u ^ (-(s.re + 2)) := by
    intro u hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real]
    have : (-s - 2).re = -(s.re + 2) := by simp; ring
    rw [this]
    have hp : 0 ≤ u ^ (-(s.re + 2)) := by positivity
    have hQ : ‖emQ (u - a)‖ ≤ 1/12 := by
      rw [Real.norm_eq_abs, abs_le]; unfold emQ
      constructor <;> nlinarith [sq_nonneg (u - a - 1/2), mul_nonneg (sub_nonneg.2 hu.1) (sub_nonneg.2 hu.2)]
    exact mul_le_mul_of_nonneg_right hQ hp
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => ((emQ (u - a) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2))
    (g := fun u : ℝ => (1/12) * u ^ (-(s.re + 2))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => hq u ⟨hu.1.le, hu.2⟩)) ?_
  · have hI : ∫ u in a..(a+1), (1/12:ℝ) * u ^ (-(s.re + 2))
        = (1/12) * ((a ^ (-(s.re + 1)) - (a + 1) ^ (-(s.re + 1))) / (s.re + 1)) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, by
        rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)]
      have : -(s.re + 2) + 1 = -(s.re + 1) := by ring
      rw [this]
      have : s.re + 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [hI] at hle
    calc ‖s‖ * ‖s + 1‖ * ‖∫ u in a..(a+1), ((emQ (u - a) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)‖
        ≤ ‖s‖ * ‖s + 1‖ * ((1/12) * ((a ^ (-(s.re + 1)) - (a + 1) ^ (-(s.re + 1))) / (s.re + 1))) := by
          gcongr
      _ = _ := by ring
  · apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne'))).continuousWithinAt

open Filter Topology

theorem emR_shift_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) (k : ℕ) :
    ‖emR ((N:ℝ) + k) s‖ ≤ ‖s‖ * ‖s + 1‖ / 12 / (s.re + 1) *
      (((N:ℝ) + k) ^ (-(s.re + 1)) - ((N:ℝ) + (k+1:ℕ)) ^ (-(s.re + 1))) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h := emR_bound_tele ((N:ℝ) + k) (by positivity) s hs0 hs
  refine h.trans (le_of_eq ?_)
  push_cast
  rw [show (N:ℝ) + (k + 1) = (N:ℝ) + k + 1 by ring]
  ring

theorem emRTail_summable (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    Summable (fun k : ℕ => emR ((N:ℝ) + k) s) :=
  Summable.of_norm_bounded ((tele_real N hN (s.re + 1) (by linarith)).1.mul_left
    (‖s‖ * ‖s + 1‖ / 12 / (s.re + 1))) (emR_shift_bound N hN s hs0 hs)

/-- order-2 remainder tail bound. -/
theorem emRTail_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖∑' k : ℕ, emR ((N:ℝ) + k) s‖ ≤ ‖s‖ * ‖s + 1‖ * (N:ℝ) ^ (-s.re - 1) / (12 * (s.re + 1)) := by
  have ht := tele_real N hN (s.re + 1) (by linarith)
  refine (norm_tsum_le_tsum_norm (emRTail_summable N hN s hs0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum (emR_shift_bound N hN s hs0 hs) (emRTail_summable N hN s hs0 hs).norm
    (ht.1.mul_left _)).trans (le_of_eq ?_)
  rw [tsum_mul_left, ht.2, show -s.re - 1 = -(s.re + 1) by ring, mul_comm 12, ← div_div]
  ring

theorem emTail_split (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    emTail N s = (N:ℂ) ^ (-s) / 2 - s / 12 * (N:ℂ) ^ (-s - 1) + ∑' k : ℕ, emR ((N:ℝ) + k) s := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  set h : ℕ → ℂ := fun k => ((((N:ℝ) + k : ℝ)) : ℂ) ^ (-s) with hh
  set h1 : ℕ → ℂ := fun k => ((((N:ℝ) + k : ℝ)) : ℂ) ^ (-s - 1) with hh1
  set f : ℕ → ℂ := fun k => h k / 2 - s / 12 * h1 k with hf
  have hA : ∀ k : ℕ, emD ((N:ℝ) + k) s - emR ((N:ℝ) + k) s = f k - f (k+1) := by
    intro k
    simp only [emR, hf, hh, hh1]
    push_cast
    ring_nf
  have hS : Summable (fun k => f k - f (k+1)) :=
    ((emTail_summable N hN s hs0 hs).sub (emRTail_summable N hN s hs0 hs)).congr hA
  have hnorm : ∀ (c : ℂ) (σ : ℝ), c.re = -σ → ∀ k : ℕ,
      ‖((((N:ℝ) + k : ℝ)) : ℂ) ^ c‖ = ((N:ℝ) + k) ^ (-σ) := by
    intro c σ hc k
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hc]
  have t1 : Tendsto h atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hh, hnorm (-s) s.re (by rw [Complex.neg_re])]
    exact rpow_tend_zero N hN s.re hs0
  have t2 : Tendsto h1 atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hh1, hnorm (-s - 1) (s.re + 1) (by rw [Complex.sub_re, Complex.neg_re, Complex.one_re]; ring)]
    exact rpow_tend_zero N hN (s.re + 1) (by linarith)
  have tf : Tendsto f atTop (𝓝 0) := by
    have := (t1.div_const 2).sub (t2.const_mul (s / 12))
    simpa [hf] using this
  have hT := tele_tsum f 0 hS tf
  have hsplit : emTail N s = (∑' k : ℕ, (emD ((N:ℝ) + k) s - emR ((N:ℝ) + k) s))
      + ∑' k : ℕ, emR ((N:ℝ) + k) s := by
    unfold emTail
    rw [(emTail_summable N hN s hs0 hs).tsum_sub (emRTail_summable N hN s hs0 hs)]
    ring
  rw [hsplit, tsum_congr hA, hT]
  simp only [hf, hh, hh1, Nat.cast_zero, add_zero, sub_zero, Complex.ofReal_natCast]

/-- ORDER-2 EULER-MACLAURIN for zeta on Re s > 0, s ≠ 1. -/
theorem zeta_em2 (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) :
    ‖riemannZeta s - (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)
        - (N:ℂ) ^ (-s) / 2 + s * (N:ℂ) ^ (-s - 1) / 12)‖
      ≤ ‖s‖ * ‖s + 1‖ * (N:ℝ) ^ (-s.re - 1) / (12 * (s.re + 1)) := by
  rw [zeta_euler_maclaurin N hN s h0 h1]
  have := emTail_split N hN s h0 h1
  unfold emTail at this
  rw [this]
  have e : ∀ (x y z w r : ℂ), x + y - (z / 2 - s / 12 * w + r) - (x + y - z / 2 + s * w / 12) = -r := by
    intros; ring
  rw [e, norm_neg]
  exact emRTail_bound N hN s h0 h1

end EM

#print axioms EM.zeta_em2

namespace EM

theorem zeta_ne_zero_of_em2 (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (hB : ‖s‖ * ‖s + 1‖ * (N:ℝ) ^ (-s.re - 1) / (12 * (s.re + 1)) <
      ‖∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)
        - (N:ℂ) ^ (-s) / 2 + s * (N:ℂ) ^ (-s - 1) / 12‖) :
    riemannZeta s ≠ 0 := by
  intro hz
  have h := zeta_em2 N hN s h0 h1
  rw [hz, zero_sub, norm_neg] at h
  linarith

end EM


namespace EM
namespace RB2_T0

theorem nb (z : ℂ) (c : ℝ) (hc : 0 ≤ c) (h : z.re * z.re + z.im * z.im ≤ c ^ 2) : ‖z‖ ≤ c := by
  have e := Complex.sq_norm z
  rw [Complex.normSq_apply] at e
  nlinarith [norm_nonneg z]

theorem nlb (z : ℂ) (c : ℝ) (hc : 0 ≤ c) (h : c ^ 2 ≤ z.re * z.re + z.im * z.im) : c ≤ ‖z‖ := by
  have e := Complex.sq_norm z
  rw [Complex.normSq_apply] at e
  nlinarith [norm_nonneg z]

theorem rp_half : (2:ℝ) ^ (-(1/2:ℝ)) ≤ 7072/10000 := by
  have hp : 0 < (2:ℝ) ^ (-(1/2:ℝ)) := by positivity
  have hx : ((2:ℝ) ^ (-(1/2:ℝ))) ^ 2 = 1/2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  nlinarith

theorem tile (s : ℂ) : 1/2 ≤ s.re → s.re ≤ 129/256 → 2 ≤ s.im → s.im ≤ 2 + 1/64 → riemannZeta s ≠ 0 := by
  intro h1 h2 h3 h4
  have h0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by intro h; rw [h] at h3; simp at h3; linarith
  have hsm : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  apply zeta_ne_zero_of_em2 2 (by norm_num) s h0 hs1
  simp only [Nat.cast_ofNat]
  -- algebra: B = 1 + w * g
  set w : ℂ := (2:ℂ) ^ (-s) with hw
  have e1 : (2:ℂ) ^ (1 - s) = 2 * w := by
    rw [show (1:ℂ) - s = 1 + -s by ring, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
  have e2 : (2:ℂ) ^ (-s - 1) = w / 2 := by
    rw [show -s - 1 = -s + -1 by ring, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_neg_one]; ring
  have e3 : 1 / (2:ℂ) ^ s = w := by rw [hw, Complex.cpow_neg, one_div]
  have hB : (∑ n ∈ Finset.range 2, 1 / ((n : ℂ) + 1) ^ s + (2 : ℂ) ^ (1 - s) / (s - 1)
        - (2:ℂ) ^ (-s) / 2 + s * (2:ℂ) ^ (-s - 1) / 12) = 1 + w * ((s + 3) / (2 * (s - 1)) + s / 24) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, e1, e2, ← hw]
    simp only [Nat.cast_zero, Nat.cast_one, zero_add, Complex.one_cpow, one_add_one_eq_two, e3]
    field_simp
    ring
  rw [hB]
  -- numeric have-chain
  have hn1 : ‖s‖ ≤ 208/100 := nb s _ (by norm_num) (by nlinarith)
  have hn2 : ‖s + 1‖ ≤ 252/100 := nb _ _ (by norm_num) (by simp; nlinarith)
  have hn3 : ‖s + 3‖ ≤ 405/100 := nb _ _ (by norm_num) (by simp; nlinarith)
  have hn4 : 206/100 ≤ ‖s - 1‖ := nlb _ _ (by norm_num) (by simp; nlinarith)
  have hpw : (2:ℝ) ^ (-s.re) ≤ 7072/10000 :=
    le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) rp_half
  have hwn : ‖w‖ ≤ 7072/10000 := by
    rw [hw, show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    simpa using hpw
  have hR : (2:ℝ) ^ (-s.re - 1) ≤ 3536/10000 := by
    rw [show -s.re - 1 = -s.re + -1 by ring, Real.rpow_add (by norm_num), Real.rpow_neg_one]
    linarith
  have hg1 : ‖(s + 3) / (2 * (s - 1))‖ ≤ 405/412 := by
    simp only [norm_div, norm_mul, Complex.norm_ofNat]
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hg2 : ‖s / 24‖ ≤ 208/2400 := by
    rw [norm_div]; simp only [Complex.norm_ofNat]; linarith
  have hg : ‖(s + 3) / (2 * (s - 1)) + s / 24‖ ≤ 405/412 + 208/2400 :=
    le_trans (norm_add_le _ _) (by linarith)
  have hwg : ‖w * ((s + 3) / (2 * (s - 1)) + s / 24)‖ ≤ 7072/10000 * (405/412 + 208/2400) := by
    rw [norm_mul]; exact mul_le_mul hwn hg (norm_nonneg _) (by norm_num)
  have hlo : 1 - 7072/10000 * (405/412 + 208/2400) ≤ ‖1 + w * ((s + 3) / (2 * (s - 1)) + s / 24)‖ := by
    have := norm_sub_le (1 + w * ((s + 3) / (2 * (s - 1)) + s / 24)) (w * ((s + 3) / (2 * (s - 1)) + s / 24))
    simp only [add_sub_cancel_right, norm_one] at this
    linarith
  have hhi : ‖s‖ * ‖s + 1‖ * (2:ℝ) ^ (-s.re - 1) / (12 * (s.re + 1)) ≤ 208/100 * (252/100) * (3536/10000) / 18 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have a : ‖s‖ * ‖s + 1‖ ≤ 208/100 * (252/100) := mul_le_mul hn1 hn2 (norm_nonneg _) (by norm_num)
    have b : ‖s‖ * ‖s + 1‖ * (2:ℝ) ^ (-s.re - 1) ≤ 208/100 * (252/100) * (3536/10000) :=
      mul_le_mul a hR (by positivity) (by norm_num)
    nlinarith [mul_nonneg (mul_nonneg (norm_nonneg s) (norm_nonneg (s+1))) (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (-s.re - 1))]
  linarith

end RB2_T0
end EM

#print axioms EM.RB2_T0.tile

namespace EM

noncomputable def rr (n : ℕ) (σ t : ℝ) : ℝ := (n:ℝ)^(-σ) * Real.cos (t * Real.log n)
noncomputable def ii (n : ℕ) (σ t : ℝ) : ℝ := (n:ℝ)^(-σ) * Real.sin (t * Real.log n)
noncomputable def SR (N : ℕ) (σ t : ℝ) : ℝ := ∑ k ∈ Finset.range N, rr (k+1) σ t
noncomputable def SI (N : ℕ) (σ t : ℝ) : ℝ := ∑ k ∈ Finset.range N, ii (k+1) σ t
noncomputable def PRe (N : ℕ) (σ t : ℝ) : ℝ := (σ-1) * SR N σ t + t * SI N σ t + (N:ℝ) * rr N σ t
noncomputable def PIm (N : ℕ) (σ t : ℝ) : ℝ := t * SR N σ t - (σ-1) * SI N σ t - (N:ℝ) * ii N σ t

theorem ncpow_eq (n : ℕ) (hn : 0 < n) (s : ℂ) :
    ((n:ℂ))^(-s) = ⟨rr n s.re s.im, -ii n s.re s.im⟩ := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hne : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_def_of_ne_zero hne]
  have hre : (Complex.log (n:ℂ)).re = Real.log n := by
    rw [Complex.log_re]; simp
  have him : (Complex.log (n:ℂ)).im = 0 := by
    rw [Complex.log_im]; simpa using Complex.arg_ofReal_of_nonneg hn'.le
  unfold rr ii
  rw [Real.rpow_def_of_pos hn']
  apply Complex.ext
  · simp [Complex.exp_re, hre, him, mul_comm]
  · simp [Complex.exp_im, hre, him, mul_comm]

theorem term_re (k : ℕ) (s : ℂ) : (1 / ((k:ℂ) + 1) ^ s).re = rr (k+1) s.re s.im := by
  have e : ((k:ℂ) + 1) = (((k+1:ℕ)):ℂ) := by push_cast; ring
  rw [e, one_div, ← Complex.cpow_neg, ncpow_eq (k+1) (by omega) s]

theorem term_im (k : ℕ) (s : ℂ) : (1 / ((k:ℂ) + 1) ^ s).im = -ii (k+1) s.re s.im := by
  have e : ((k:ℂ) + 1) = (((k+1:ℕ)):ℂ) := by push_cast; ring
  rw [e, one_div, ← Complex.cpow_neg, ncpow_eq (k+1) (by omega) s]

/-! ## ORDER-2 DMSL machinery. Convention: (N:ℂ)^(-s) = ⟨rr N σ t, -ii N σ t⟩ (ncpow_eq). -/

noncomputable def PRe2 (N : ℕ) (σ t : ℝ) : ℝ :=
  PRe N σ t - ((σ-1) * rr N σ t + t * ii N σ t) / 2
    + (((σ-1)*σ - t^2) * rr N σ t + (t*(2*σ-1)) * ii N σ t) / (12 * (N:ℝ))
noncomputable def PIm2 (N : ℕ) (σ t : ℝ) : ℝ :=
  PIm N σ t - (t * rr N σ t - (σ-1) * ii N σ t) / 2
    + ((t*(2*σ-1)) * rr N σ t - ((σ-1)*σ - t^2) * ii N σ t) / (12 * (N:ℝ))

theorem bridge2 (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h1 : s ≠ 1) :
    (s - 1) * (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)
        - (N:ℂ) ^ (-s) / 2 + s * (N:ℂ) ^ (-s - 1) / 12) = ⟨PRe2 N s.re s.im, PIm2 N s.re s.im⟩ := by
  have hu : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hN0 : 0 < N := by omega
  have hNe : (N:ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  have hNr : (N:ℝ) ≠ 0 := by exact_mod_cast hN0.ne'
  set S : ℂ := ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s with hS
  set w : ℂ := (N:ℂ)^(-s) with hwdef
  have e1 : (N : ℂ) ^ (1 - s) = N * w := by
    rw [show (1:ℂ) - s = 1 + -s by ring, Complex.cpow_add _ _ hNe, Complex.cpow_one]
  have e2 : (N : ℂ) ^ (-s - 1) = w / N := by
    rw [show -s - 1 = -s + -1 by ring, Complex.cpow_add _ _ hNe, Complex.cpow_neg_one]; ring
  have hX : (s - 1) * (S + (N : ℂ) ^ (1 - s) / (s - 1) - w / 2 + s * (N:ℂ) ^ (-s - 1) / 12)
      = (s-1) * S + N * w - ((s-1) * w) * (((1/2:ℝ)):ℂ) + ((s-1) * s * w) * (((1/(12*(N:ℝ)):ℝ)):ℂ) := by
    rw [e1, e2]; push_cast; field_simp; try ring
  rw [hX]
  have hSre : S.re = SR N s.re s.im := by
    rw [hS, Complex.re_sum]; unfold SR; exact Finset.sum_congr rfl (fun k _ => term_re k s)
  have hSim : S.im = -SI N s.re s.im := by
    rw [hS, Complex.im_sum]; unfold SI; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun k _ => term_im k s)
  have hw : w = ⟨rr N s.re s.im, -ii N s.re s.im⟩ := ncpow_eq N hN0 s
  rw [hw]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im,
      Complex.ofReal_re, Complex.ofReal_im, hSre, hSim]
    unfold PRe2 PRe
    ring
  · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im,
      Complex.ofReal_re, Complex.ofReal_im, hSre, hSim]
    unfold PIm2 PIm
    ring

end EM

#print axioms EM.bridge2

namespace EM

set_option maxHeartbeats 1000000 in
theorem crit2_of_bounds (N : ℕ) (σ t a b t1 q1 dR dI : ℝ) (hN : 1 ≤ N) (ha : 0 < a) (h1 : a ≤ σ)
    (h2 : σ ≤ b) (hb : b ≤ 1) (ht : 0 < t) (ht1 : t ≤ t1) (hq : (N:ℝ)^(-σ) ≤ q1)
    (hR : dR^2 ≤ PRe2 N σ t ^ 2) (hI : dI^2 ≤ PIm2 N σ t ^ 2)
    (hnum : (q1/N)^2 * ((1-a)^2 + t1^2) * (b^2 + t1^2) * ((b+1)^2 + t1^2)
      < (12*(a+1))^2 * (dR^2 + dI^2)) :
    riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  set s : ℂ := (σ:ℂ) + (t:ℂ) * Complex.I with hsdef
  have hre : s.re = σ := by simp [hsdef]
  have him : s.im = t := by simp [hsdef]
  have hs1 : s ≠ 1 := by
    intro h; have := congrArg Complex.im h; rw [him] at this; simp at this; linarith
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply zeta_ne_zero_of_em2 N hN s (by rw [hre]; linarith) hs1
  have hb2 := bridge2 N hN s hs1
  rw [hre, him] at hb2
  set B : ℂ := ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)
        - (N:ℂ) ^ (-s) / 2 + s * (N:ℂ) ^ (-s - 1) / 12 with hB
  have hP2 : (‖s - 1‖ * ‖B‖)^2 = PRe2 N σ t ^ 2 + PIm2 N σ t ^ 2 := by
    rw [← norm_mul, hb2, Complex.sq_norm, Complex.normSq_apply]; ring
  have hs2 : ‖s‖^2 = σ^2 + t^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
  have hs3 : ‖s + 1‖^2 = (σ+1)^2 + t^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [hre, him]; ring
  have hs4 : ‖s - 1‖^2 = (σ-1)^2 + t^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [hre, him]; ring
  have hu : 0 < ‖s - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hs1)
  rw [hre, Real.rpow_sub_one hN0.ne' (-σ)]
  set L : ℝ := ‖s‖ * ‖s + 1‖ * ((N:ℝ) ^ (-σ) / N) with hL
  rw [div_lt_iff₀ (by linarith)]
  have hpos : 0 ≤ ‖B‖ * (12 * (σ + 1)) * ‖s - 1‖ :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (by linarith)) (norm_nonneg _)
  suffices hk : L * ‖s - 1‖ < ‖B‖ * (12 * (σ + 1)) * ‖s - 1‖ from lt_of_mul_lt_mul_right hk hu.le
  apply lt_of_pow_lt_pow_left₀ 2 hpos
  have hLs : (L * ‖s - 1‖)^2 = (σ^2 + t^2) * ((σ+1)^2 + t^2) * ((σ-1)^2 + t^2) * ((N:ℝ) ^ (-σ) / N)^2 := by
    rw [hL, mul_pow, mul_pow, mul_pow, hs2, hs3, hs4]; ring
  have hRs : (‖B‖ * (12 * (σ + 1)) * ‖s - 1‖)^2 = (12*(σ+1))^2 * (PRe2 N σ t ^ 2 + PIm2 N σ t ^ 2) := by
    rw [← hP2]; ring
  rw [hLs, hRs]
  have hr0 : 0 ≤ (N:ℝ)^(-σ) / N := by positivity
  have hqq : ((N:ℝ)^(-σ) / N)^2 ≤ (q1/N)^2 :=
    pow_le_pow_left₀ hr0 (div_le_div_of_nonneg_right hq hN0.le) 2
  have hσ2 : σ^2 ≤ b^2 := pow_le_pow_left₀ (by linarith) h2 2
  have hσ3 : (σ+1)^2 ≤ (b+1)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hτ2 : t^2 ≤ t1^2 := pow_le_pow_left₀ ht.le ht1 2
  have hs5 : (σ-1)^2 ≤ (1-a)^2 := by
    have e : (1-a)^2 - (σ-1)^2 = (σ-a)*(2-a-σ) := by ring
    have := mul_nonneg (sub_nonneg.2 h1) (show (0:ℝ) ≤ 2 - a - σ by linarith)
    linarith
  have hA : (σ^2 + t^2) * ((σ+1)^2 + t^2) * ((σ-1)^2 + t^2)
      ≤ (b^2 + t1^2) * ((b+1)^2 + t1^2) * ((1-a)^2 + t1^2) :=
    mul_le_mul (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
      (by linarith) (by positivity) (by positivity)
  have hLL : (σ^2 + t^2) * ((σ+1)^2 + t^2) * ((σ-1)^2 + t^2) * ((N:ℝ) ^ (-σ) / N)^2
      ≤ (q1/N)^2 * ((1-a)^2 + t1^2) * (b^2 + t1^2) * ((b+1)^2 + t1^2) := by
    calc _ ≤ ((b^2 + t1^2) * ((b+1)^2 + t1^2) * ((1-a)^2 + t1^2)) * (q1/N)^2 :=
          mul_le_mul hA hqq (by positivity) (by positivity)
      _ = _ := by ring
  have hσa : (12*(a+1))^2 ≤ (12*(σ+1))^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hRR : (12*(a+1))^2 * (dR^2 + dI^2) ≤ (12*(σ+1))^2 * (PRe2 N σ t ^ 2 + PIm2 N σ t ^ 2) :=
    mul_le_mul hσa (by linarith) (by positivity) (by positivity)
  linarith

end EM

#print axioms EM.crit2_of_bounds

namespace EM

/-! ## DMSL rh_boxes ORDER-2 interval machinery (oracle/dmsl/rh_boxes.py) -/

theorem iadd (lo hi : ℝ) {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h : lo ≤ a + c ∧ b + d ≤ hi) : lo ≤ x + y ∧ x + y ≤ hi :=
  ⟨by linarith [hx.1, hy.1, h.1], by linarith [hx.2, hy.2, h.2]⟩
theorem isub (lo hi : ℝ) {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h : lo ≤ a - d ∧ b - c ≤ hi) : lo ≤ x - y ∧ x - y ≤ hi :=
  ⟨by linarith [hx.1, hy.2, h.1], by linarith [hx.2, hy.1, h.2]⟩
theorem icmul (lo hi c : ℝ) (hc : 0 ≤ c) {x a b : ℝ} (hx : a ≤ x ∧ x ≤ b)
    (h : lo ≤ c * a ∧ c * b ≤ hi) : lo ≤ c * x ∧ c * x ≤ hi :=
  ⟨le_trans h.1 (mul_le_mul_of_nonneg_left hx.1 hc), le_trans (mul_le_mul_of_nonneg_left hx.2 hc) h.2⟩
theorem imul_nn (lo hi : ℝ) {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h : 0 ≤ a ∧ 0 ≤ c ∧ lo ≤ a * c ∧ b * d ≤ hi) : lo ≤ x * y ∧ x * y ≤ hi := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  constructor
  · exact le_trans h2 (mul_le_mul hx.1 hy.1 h1 (by linarith [hx.1]))
  · exact le_trans (mul_le_mul hx.2 hy.2 (by linarith [hy.1]) (by linarith [hx.1, hx.2])) h3
theorem imul_px (lo hi : ℝ) {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h : 0 ≤ a ∧ lo ≤ a*c ∧ lo ≤ b*c ∧ a*d ≤ hi ∧ b*d ≤ hi) : lo ≤ x * y ∧ x * y ≤ hi := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨h0, g1, g2, g3, g4⟩ := h
  have hx0 : 0 ≤ x := le_trans h0 hx1
  have e1 : x*c ≤ x*y := mul_le_mul_of_nonneg_left hy1 hx0
  have e2 : x*y ≤ x*d := mul_le_mul_of_nonneg_left hy2 hx0
  constructor
  · rcases le_total 0 c with hc | hc
    · have := mul_le_mul_of_nonneg_right hx1 hc; linarith
    · have := mul_le_mul_of_nonpos_right hx2 hc; linarith
  · rcases le_total 0 d with hd | hd
    · have := mul_le_mul_of_nonneg_right hx2 hd; linarith
    · have := mul_le_mul_of_nonpos_right hx1 hd; linarith
theorem imul_py (lo hi : ℝ) {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h : 0 ≤ c ∧ lo ≤ a*c ∧ lo ≤ a*d ∧ b*c ≤ hi ∧ b*d ≤ hi) : lo ≤ x * y ∧ x * y ≤ hi := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨h0, g1, g2, g3, g4⟩ := h
  have hy0 : 0 ≤ y := le_trans h0 hy1
  have e1 : a*y ≤ x*y := mul_le_mul_of_nonneg_right hx1 hy0
  have e2 : x*y ≤ b*y := mul_le_mul_of_nonneg_right hx2 hy0
  constructor
  · rcases le_total 0 a with ha | ha
    · have := mul_le_mul_of_nonneg_left hy1 ha; linarith
    · have := mul_le_mul_of_nonpos_left hy2 ha; linarith
  · rcases le_total 0 b with hb | hb
    · have := mul_le_mul_of_nonneg_left hy2 hb; linarith
    · have := mul_le_mul_of_nonpos_left hy1 hb; linarith
theorem imul_nx (lo hi : ℝ) {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h : b ≤ 0 ∧ lo ≤ a*d ∧ lo ≤ b*d ∧ a*c ≤ hi ∧ b*c ≤ hi) : lo ≤ x * y ∧ x * y ≤ hi := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨h0, g1, g2, g3, g4⟩ := h
  have hx0 : x ≤ 0 := le_trans hx2 h0
  have e1 : x*d ≤ x*y := mul_le_mul_of_nonpos_left hy2 hx0
  have e2 : x*y ≤ x*c := mul_le_mul_of_nonpos_left hy1 hx0
  constructor
  · rcases le_total 0 d with hd | hd
    · have := mul_le_mul_of_nonneg_right hx1 hd; linarith
    · have := mul_le_mul_of_nonpos_right hx2 hd; linarith
  · rcases le_total 0 c with hc | hc
    · have := mul_le_mul_of_nonneg_right hx2 hc; linarith
    · have := mul_le_mul_of_nonpos_right hx1 hc; linarith
theorem imul (lo hi : ℝ) {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h : lo ≤ a*c ∧ lo ≤ a*d ∧ lo ≤ b*c ∧ lo ≤ b*d ∧ a*c ≤ hi ∧ a*d ≤ hi ∧ b*c ≤ hi ∧ b*d ≤ hi) :
    lo ≤ x * y ∧ x * y ≤ hi := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h
  constructor
  · rcases le_total 0 y with hy0 | hy0
    · have e1 : a*y ≤ x*y := mul_le_mul_of_nonneg_right hx1 hy0
      rcases le_total 0 a with ha | ha
      · have := mul_le_mul_of_nonneg_left hy1 ha; linarith
      · have := mul_le_mul_of_nonpos_left hy2 ha; linarith
    · have e1 : b*y ≤ x*y := mul_le_mul_of_nonpos_right hx2 hy0
      rcases le_total 0 b with hb | hb
      · have := mul_le_mul_of_nonneg_left hy1 hb; linarith
      · have := mul_le_mul_of_nonpos_left hy2 hb; linarith
  · rcases le_total 0 y with hy0 | hy0
    · have e1 : x*y ≤ b*y := mul_le_mul_of_nonneg_right hx2 hy0
      rcases le_total 0 b with hb | hb
      · have := mul_le_mul_of_nonneg_left hy2 hb; linarith
      · have := mul_le_mul_of_nonpos_left hy1 hb; linarith
    · have e1 : x*y ≤ a*y := mul_le_mul_of_nonpos_right hx1 hy0
      rcases le_total 0 a with ha | ha
      · have := mul_le_mul_of_nonneg_left hy2 ha; linarith
      · have := mul_le_mul_of_nonpos_left hy1 ha; linarith

theorem SR_one (σ t : ℝ) : SR 1 σ t = 1 := by simp [SR, rr]
theorem SI_one (σ t : ℝ) : SI 1 σ t = 0 := by simp [SI, ii]
theorem SR_step (n : ℕ) {σ t lo1 hi1 lo2 hi2 lo hi : ℝ} (h : lo1 ≤ SR n σ t ∧ SR n σ t ≤ hi1)
    (hr : lo2 ≤ rr (n+1) σ t ∧ rr (n+1) σ t ≤ hi2) (hc : lo ≤ lo1 + lo2 ∧ hi1 + hi2 ≤ hi) :
    lo ≤ SR (n+1) σ t ∧ SR (n+1) σ t ≤ hi := by
  have e : SR (n+1) σ t = SR n σ t + rr (n+1) σ t := Finset.sum_range_succ _ _
  rw [e]; exact iadd lo hi h hr hc
theorem SI_step (n : ℕ) {σ t lo1 hi1 lo2 hi2 lo hi : ℝ} (h : lo1 ≤ SI n σ t ∧ SI n σ t ≤ hi1)
    (hr : lo2 ≤ ii (n+1) σ t ∧ ii (n+1) σ t ≤ hi2) (hc : lo ≤ lo1 + lo2 ∧ hi1 + hi2 ≤ hi) :
    lo ≤ SI (n+1) σ t ∧ SI (n+1) σ t ≤ hi := by
  have e : SI (n+1) σ t = SI n σ t + ii (n+1) σ t := Finset.sum_range_succ _ _
  rw [e]; exact iadd lo hi h hr hc

theorem rpow_key (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 0 < m) (k : ℕ) :
    ((n:ℝ)^(-((k:ℝ)/m)))^m = 1 / (n:ℝ)^k := by
  have hn0 : (0:ℝ) < n := by have : (1:ℝ) ≤ n := by exact_mod_cast hn
                             linarith
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
  have : -((k:ℝ)/m) * m = -(k:ℝ) := by field_simp
  rw [this, Real.rpow_neg hn0.le, Real.rpow_natCast]; simp

theorem rpow_lo (n : ℕ) (hn : 1 ≤ n) (b : ℝ) (kb m : ℕ) (q0 : ℝ) (hm : 0 < m)
    (hb : b = (kb:ℝ)/m) (hq0 : 0 ≤ q0) (h0 : q0^m * (n:ℝ)^kb ≤ 1) : q0 ≤ (n:ℝ)^(-b) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpk : (0:ℝ) < (n:ℝ)^kb := by positivity
  rw [hb]
  have hp : 0 ≤ (n:ℝ)^(-((kb:ℝ)/m)) := by positivity
  by_contra hc
  have hc' : (n:ℝ)^(-((kb:ℝ)/m)) < q0 := not_le.1 hc
  have := pow_lt_pow_left₀ hc' hp (Nat.pos_iff_ne_zero.1 hm)
  rw [rpow_key n hn m hm kb] at this
  have h3 : q0^m ≤ 1 / (n:ℝ)^kb := by rw [le_div_iff₀ hpk]; exact h0
  linarith

theorem rpow_hi (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (ka m : ℕ) (q1 : ℝ) (hm : 0 < m)
    (ha : a = (ka:ℝ)/m) (hq1 : 0 ≤ q1) (h1 : 1 ≤ q1^m * (n:ℝ)^ka) : (n:ℝ)^(-a) ≤ q1 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpk : (0:ℝ) < (n:ℝ)^ka := by positivity
  rw [ha]
  by_contra hc
  have hc' : q1 < (n:ℝ)^(-((ka:ℝ)/m)) := not_le.1 hc
  have := pow_lt_pow_left₀ hc' hq1 (Nat.pos_iff_ne_zero.1 hm)
  rw [rpow_key n hn m hm ka] at this
  have h3 : 1 / (n:ℝ)^ka ≤ q1^m := by rw [div_le_iff₀ hpk]; linarith
  linarith

theorem rpow_mid (n : ℕ) (hn : 1 ≤ n) {σ a b q0 q1 : ℝ} (hlo : q0 ≤ (n:ℝ)^(-b)) (hhi : (n:ℝ)^(-a) ≤ q1)
    (h1 : a ≤ σ) (h2 : σ ≤ b) : q0 ≤ (n:ℝ)^(-σ) ∧ (n:ℝ)^(-σ) ≤ q1 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨le_trans hlo (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)),
    le_trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hhi⟩

theorem log_next (k : ℕ) (hk : 1 ≤ k) (K : ℕ) (lo hi lo' hi' : ℝ)
    (h1 : lo ≤ Real.log (k:ℝ)) (h2 : Real.log (k:ℝ) ≤ hi)
    (h3 : lo' ≤ lo + (∑ i ∈ Finset.range K, (1/((k:ℝ)+1))^(i+1)/((i:ℝ)+1))
      - (1/((k:ℝ)+1))^(K+1)/(1 - 1/((k:ℝ)+1)))
    (h4 : hi + (∑ i ∈ Finset.range K, (1/((k:ℝ)+1))^(i+1)/((i:ℝ)+1))
      + (1/((k:ℝ)+1))^(K+1)/(1 - 1/((k:ℝ)+1)) ≤ hi') :
    lo' ≤ Real.log ((k+1:ℕ):ℝ) ∧ Real.log ((k+1:ℕ):ℝ) ≤ hi' := by
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k:ℝ) + 1 ≠ 0 := by positivity
  set x : ℝ := 1/((k:ℝ)+1) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by rw [hx, div_lt_one (by linarith)]; linarith
  have hb := Real.abs_log_sub_add_sum_range_le (show |x| < 1 by rw [abs_of_pos hx0]; exact hx1) K
  rw [abs_of_pos hx0] at hb
  have hl : Real.log (1 - x) = Real.log (k:ℝ) - Real.log ((k+1:ℕ):ℝ) := by
    have e : 1 - x = (k:ℝ) / ((k+1:ℕ):ℝ) := by
      rw [hx]; push_cast; field_simp <;> ring
    have hkp : (0:ℝ) < ((k+1:ℕ):ℝ) := by push_cast; linarith
    rw [e, Real.log_div (ne_of_gt (by linarith)) hkp.ne']
  rw [hl] at hb
  have := abs_le.1 hb
  constructor <;> linarith [this.1, this.2]

noncomputable def Cp (p : ℝ) : ℝ := ∑ j ∈ Finset.range 20, (-1:ℝ)^j * p^(2*j) / ((2*j).factorial : ℝ)
noncomputable def Sp (p : ℝ) : ℝ := ∑ j ∈ Finset.range 20, (-1:ℝ)^j * p^(2*j+1) / ((2*j+1).factorial : ℝ)

theorem sum_even_odd (f : ℕ → ℂ) (n : ℕ) :
    ∑ m ∈ Finset.range (2*n), f m = ∑ j ∈ Finset.range n, (f (2*j) + f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]; ring

theorem pI_pow_even (p : ℝ) (j : ℕ) : ((p:ℂ)*Complex.I)^(2*j) = (((-1:ℝ)^j * p^(2*j) : ℝ) : ℂ) := by
  rw [pow_mul, mul_pow, Complex.I_sq]; push_cast; ring

theorem cs_taylor (p : ℝ) (hp0 : 0 ≤ p) (hp : p ≤ 20) :
    |Real.cos p - Cp p| ≤ p^40 / (Nat.factorial 40) * 2 ∧
    |Real.sin p - Sp p| ≤ p^40 / (Nat.factorial 40) * 2 := by
  have hn : ‖(p:ℂ)*Complex.I‖ = p := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hp0]
  have hb := Complex.exp_bound' (x := (p:ℂ) * Complex.I) (n := 40) (by rw [hn]; norm_num; linarith)
  rw [hn] at hb
  have hs : ∑ m ∈ Finset.range 40, ((p:ℂ)*Complex.I)^m / (m.factorial : ℂ)
      = ((Cp p : ℝ) : ℂ) + ((Sp p : ℝ) : ℂ) * Complex.I := by
    rw [show (40:ℕ) = 2*20 from rfl, sum_even_odd]
    unfold Cp Sp
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ, pI_pow_even]
    push_cast
    ring
  have he : Complex.exp ((p:ℂ)*Complex.I) = ((Real.cos p : ℝ):ℂ) + ((Real.sin p:ℝ):ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hs, he] at hb
  have hre : (((Real.cos p:ℝ):ℂ) + ((Real.sin p:ℝ):ℂ) * Complex.I - (((Cp p:ℝ):ℂ) + ((Sp p:ℝ):ℂ)*Complex.I)).re
      = Real.cos p - Cp p := by simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have him : (((Real.cos p:ℝ):ℂ) + ((Real.sin p:ℝ):ℂ) * Complex.I - (((Cp p:ℝ):ℂ) + ((Sp p:ℝ):ℂ)*Complex.I)).im
      = Real.sin p - Sp p := by simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  constructor
  · rw [← hre]; exact le_trans (Complex.abs_re_le_norm _) hb
  · rw [← him]; exact le_trans (Complex.abs_im_le_norm _) hb

theorem cs_pt (p cl ch sl sh : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 20)
    (h : cl ≤ Cp p - p^40 / (Nat.factorial 40) * 2 ∧ Cp p + p^40 / (Nat.factorial 40) * 2 ≤ ch ∧
         sl ≤ Sp p - p^40 / (Nat.factorial 40) * 2 ∧ Sp p + p^40 / (Nat.factorial 40) * 2 ≤ sh) :
    (cl ≤ Real.cos p ∧ Real.cos p ≤ ch) ∧ (sl ≤ Real.sin p ∧ Real.sin p ≤ sh) := by
  obtain ⟨hc, hs⟩ := cs_taylor p h0 h1
  obtain ⟨a1, a2, a3, a4⟩ := h
  have c := abs_le.1 hc
  have s := abs_le.1 hs
  exact ⟨⟨by linarith [c.1], by linarith [c.2]⟩, by linarith [s.1], by linarith [s.2]⟩

theorem dtrig (x c w : ℝ) {lo hi : ℝ} (hw : 0 ≤ w ∧ w ≤ 1 ∧ c - w ≤ lo ∧ hi ≤ c + w)
    (hx : lo ≤ x ∧ x ≤ hi) :
    (1 - w^2/2 ≤ Real.cos (x - c) ∧ Real.cos (x - c) ≤ 1) ∧ (-w ≤ Real.sin (x - c) ∧ Real.sin (x - c) ≤ w) := by
  obtain ⟨hw0, hw1, hl, hh⟩ := hw
  have hp := Real.pi_gt_three
  have d1 : -w ≤ x - c := by linarith [hx.1]
  have d2 : x - c ≤ w := by linarith [hx.2]
  have hsq : (x - c)^2 ≤ w^2 := by nlinarith
  refine ⟨⟨by linarith [Real.one_sub_sq_div_two_le_cos (x := x - c)], Real.cos_le_one _⟩, ?_⟩
  rcases le_total 0 (x - c) with h | h
  · have := Real.sin_le h
    have := Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith)
    constructor <;> linarith
  · have e1 := Real.sin_le (show 0 ≤ -(x - c) by linarith)
    have e2 := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ -(x - c) by linarith) (by linarith)
    rw [Real.sin_neg] at e1 e2
    constructor <;> linarith

theorem cos_encl2 (x c : ℝ) {lo hi : ℝ}
    (h : lo ≤ Real.cos c * Real.cos (x - c) - Real.sin c * Real.sin (x - c) ∧
         Real.cos c * Real.cos (x - c) - Real.sin c * Real.sin (x - c) ≤ hi) :
    lo ≤ Real.cos x ∧ Real.cos x ≤ hi := by
  have e := Real.cos_add c (x - c)
  rw [show c + (x - c) = x by ring] at e
  rw [e]; exact h

theorem sin_encl2 (x c : ℝ) {lo hi : ℝ}
    (h : lo ≤ Real.sin c * Real.cos (x - c) + Real.cos c * Real.sin (x - c) ∧
         Real.sin c * Real.cos (x - c) + Real.cos c * Real.sin (x - c) ≤ hi) :
    lo ≤ Real.sin x ∧ Real.sin x ≤ hi := by
  have e := Real.sin_add c (x - c)
  rw [show c + (x - c) = x by ring] at e
  rw [e]; exact h

theorem sq_lo_pos {x lo hi d : ℝ} (h : lo ≤ x ∧ x ≤ hi) (hd : 0 ≤ d) (hdl : d ≤ lo) : d^2 ≤ x^2 :=
  pow_le_pow_left₀ hd (le_trans hdl h.1) 2
theorem sq_lo_neg {x lo hi d : ℝ} (h : lo ≤ x ∧ x ≤ hi) (hd : 0 ≤ d) (hdh : hi ≤ -d) : d^2 ≤ x^2 := by
  have := pow_le_pow_left₀ hd (show d ≤ -x by linarith [h.2]) 2
  rwa [neg_sq] at this
theorem sq_lo_zero {x : ℝ} : (0:ℝ)^2 ≤ x^2 := by nlinarith [sq_nonneg x]

theorem logb1 : (0:ℝ) ≤ Real.log ((1:ℕ):ℝ) ∧ Real.log ((1:ℕ):ℝ) ≤ 0 := by simp

theorem isq {x lo hi : ℝ} (h0 : 0 ≤ lo) (h : lo ≤ x ∧ x ≤ hi) : lo^2 ≤ x^2 ∧ x^2 ≤ hi^2 :=
  ⟨pow_le_pow_left₀ h0 h.1 2, pow_le_pow_left₀ (le_trans h0 h.1) h.2 2⟩

theorem ared (k : ℕ) (lo' hi' : ℝ) {x lo hi : ℝ} (hx : lo ≤ x ∧ x ≤ hi)
    (h : lo' ≤ lo - (k:ℝ) * (2 * 3.141593) ∧ hi - (k:ℝ) * (2 * 3.141592) ≤ hi') :
    lo' ≤ x - (k:ℝ) * (2 * Real.pi) ∧ x - (k:ℝ) * (2 * Real.pi) ≤ hi' := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have m1 : (k:ℝ) * (2 * Real.pi) ≤ (k:ℝ) * (2 * 3.141593) := mul_le_mul_of_nonneg_left (by linarith) hk
  have m2 : (k:ℝ) * (2 * 3.141592) ≤ (k:ℝ) * (2 * Real.pi) := mul_le_mul_of_nonneg_left (by linarith) hk
  constructor <;> linarith [hx.1, hx.2, h.1, h.2]

theorem PRe2_encl (N : ℕ) (hN : 1 ≤ N) {σ t lo hi a1 b1 a2 b2 a3 b3 : ℝ}
    (hP : a1 ≤ PRe N σ t ∧ PRe N σ t ≤ b1)
    (hY : a2 ≤ (σ-1) * rr N σ t + t * ii N σ t ∧ (σ-1) * rr N σ t + t * ii N σ t ≤ b2)
    (hZ : a3 ≤ ((σ-1)*σ - t^2) * rr N σ t + (t*(2*σ-1)) * ii N σ t ∧
      ((σ-1)*σ - t^2) * rr N σ t + (t*(2*σ-1)) * ii N σ t ≤ b3)
    (h : lo ≤ a1 - b2/2 + a3/(12*(N:ℝ)) ∧ b1 - a2/2 + b3/(12*(N:ℝ)) ≤ hi) :
    lo ≤ PRe2 N σ t ∧ PRe2 N σ t ≤ hi := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hc : (0:ℝ) < 12*(N:ℝ) := by linarith
  obtain ⟨z1, z2⟩ := hZ
  have w1 : a3/(12*(N:ℝ)) ≤ (((σ-1)*σ - t^2) * rr N σ t + (t*(2*σ-1)) * ii N σ t)/(12*(N:ℝ)) := by
    gcongr
  have w2 : (((σ-1)*σ - t^2) * rr N σ t + (t*(2*σ-1)) * ii N σ t)/(12*(N:ℝ)) ≤ b3/(12*(N:ℝ)) := by
    gcongr
  unfold PRe2
  constructor <;> linarith [hP.1, hP.2, hY.1, hY.2, h.1, h.2]

theorem PIm2_encl (N : ℕ) (hN : 1 ≤ N) {σ t lo hi a1 b1 a2 b2 a3 b3 : ℝ}
    (hP : a1 ≤ PIm N σ t ∧ PIm N σ t ≤ b1)
    (hY : a2 ≤ t * rr N σ t - (σ-1) * ii N σ t ∧ t * rr N σ t - (σ-1) * ii N σ t ≤ b2)
    (hZ : a3 ≤ (t*(2*σ-1)) * rr N σ t - ((σ-1)*σ - t^2) * ii N σ t ∧
      (t*(2*σ-1)) * rr N σ t - ((σ-1)*σ - t^2) * ii N σ t ≤ b3)
    (h : lo ≤ a1 - b2/2 + a3/(12*(N:ℝ)) ∧ b1 - a2/2 + b3/(12*(N:ℝ)) ≤ hi) :
    lo ≤ PIm2 N σ t ∧ PIm2 N σ t ≤ hi := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hc : (0:ℝ) < 12*(N:ℝ) := by linarith
  obtain ⟨z1, z2⟩ := hZ
  have w1 : a3/(12*(N:ℝ)) ≤ ((t*(2*σ-1)) * rr N σ t - ((σ-1)*σ - t^2) * ii N σ t)/(12*(N:ℝ)) := by
    gcongr
  have w2 : ((t*(2*σ-1)) * rr N σ t - ((σ-1)*σ - t^2) * ii N σ t)/(12*(N:ℝ)) ≤ b3/(12*(N:ℝ)) := by
    gcongr
  unfold PIm2
  constructor <;> linarith [hP.1, hP.2, hY.1, hY.2, h.1, h.2]

theorem Cp_eq (p : ℝ) : Cp p = 0 + p^0/1 - p^2/2 + p^4/24 - p^6/720 + p^8/40320 - p^10/3628800 + p^12/479001600 - p^14/87178291200 + p^16/20922789888000 - p^18/6402373705728000 + p^20/2432902008176640000 - p^22/1124000727777607680000 + p^24/620448401733239439360000 - p^26/403291461126605635584000000 + p^28/304888344611713860501504000000 - p^30/265252859812191058636308480000000 + p^32/263130836933693530167218012160000000 - p^34/295232799039604140847618609643520000000 + p^36/371993326789901217467999448150835200000000 - p^38/523022617466601111760007224100074291200000000 := by
  simp only [Cp, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]
  ring

theorem Sp_eq (p : ℝ) : Sp p = 0 + p^1/1 - p^3/6 + p^5/120 - p^7/5040 + p^9/362880 - p^11/39916800 + p^13/6227020800 - p^15/1307674368000 + p^17/355687428096000 - p^19/121645100408832000 + p^21/51090942171709440000 - p^23/25852016738884976640000 + p^25/15511210043330985984000000 - p^27/10888869450418352160768000000 + p^29/8841761993739701954543616000000 - p^31/8222838654177922817725562880000000 + p^33/8683317618811886495518194401280000000 - p^35/10333147966386144929666651337523200000000 + p^37/13763753091226345046315979581580902400000000 - p^39/20397882081197443358640281739902897356800000000 := by
  simp only [Sp, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]
  ring

end EM

-- @@PRELUDE_END

namespace EM
namespace RB2_H_c46

theorem logb2 : (346573590279507/500000000000000) ≤ Real.log (((2:ℕ)):ℝ) ∧ Real.log (((2:ℕ)):ℝ) ≤ (346573590280417/500000000000000) :=
  log_next 1 (by norm_num) 40 (0) (0) (346573590279507/500000000000000) (346573590280417/500000000000000) logb1.1 logb1.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb3 : (549306144333589/500000000000000) ≤ Real.log (((3:ℕ)):ℝ) ∧ Real.log (((3:ℕ)):ℝ) ≤ (1098612288668999/1000000000000000) :=
  log_next 2 (by norm_num) 40 (346573590279507/500000000000000) (346573590280417/500000000000000) (549306144333589/500000000000000) (1098612288668999/1000000000000000) logb2.1 logb2.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb4 : (693147180559479/500000000000000) ≤ Real.log (((4:ℕ)):ℝ) ∧ Real.log (((4:ℕ)):ℝ) ≤ (69314718056039/50000000000000) :=
  log_next 3 (by norm_num) 40 (549306144333589/500000000000000) (1098612288668999/1000000000000000) (693147180559479/500000000000000) (69314718056039/50000000000000) logb3.1 logb3.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb5 : (1609437912433167/1000000000000000) ≤ Real.log (((5:ℕ)):ℝ) ∧ Real.log (((5:ℕ)):ℝ) ≤ (160943791243499/100000000000000) :=
  log_next 4 (by norm_num) 40 (693147180559479/500000000000000) (69314718056039/50000000000000) (1609437912433167/1000000000000000) (160943791243499/100000000000000) logb4.1 logb4.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb6 : (1791759469227121/1000000000000000) ≤ Real.log (((6:ℕ)):ℝ) ∧ Real.log (((6:ℕ)):ℝ) ≤ (358351893845789/200000000000000) :=
  log_next 5 (by norm_num) 40 (1609437912433167/1000000000000000) (160943791243499/100000000000000) (1791759469227121/1000000000000000) (358351893845789/200000000000000) logb5.1 logb5.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb7 : (1945910149054379/1000000000000000) ≤ Real.log (((7:ℕ)):ℝ) ∧ Real.log (((7:ℕ)):ℝ) ≤ (486477537264051/250000000000000) :=
  log_next 6 (by norm_num) 40 (1791759469227121/1000000000000000) (358351893845789/200000000000000) (1945910149054379/1000000000000000) (486477537264051/250000000000000) logb6.1 logb6.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb8 : (2079441541678901/1000000000000000) ≤ Real.log (((8:ℕ)):ℝ) ∧ Real.log (((8:ℕ)):ℝ) ≤ (2079441541680727/1000000000000000) :=
  log_next 7 (by norm_num) 40 (1945910149054379/1000000000000000) (486477537264051/250000000000000) (2079441541678901/1000000000000000) (2079441541680727/1000000000000000) logb7.1 logb7.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb9 : (549306144333821/250000000000000) ≤ Real.log (((9:ℕ)):ℝ) ∧ Real.log (((9:ℕ)):ℝ) ≤ (2197224577337111/1000000000000000) :=
  log_next 8 (by norm_num) 40 (2079441541678901/1000000000000000) (2079441541680727/1000000000000000) (549306144333821/250000000000000) (2197224577337111/1000000000000000) logb8.1 logb8.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb10 : (230258509299311/100000000000000) ≤ Real.log (((10:ℕ)):ℝ) ∧ Real.log (((10:ℕ)):ℝ) ≤ (1151292546497469/500000000000000) :=
  log_next 9 (by norm_num) 40 (549306144333821/250000000000000) (2197224577337111/1000000000000000) (230258509299311/100000000000000) (1151292546497469/500000000000000) logb9.1 logb9.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb11 : (1198947636398717/500000000000000) ≤ Real.log (((11:ℕ)):ℝ) ∧ Real.log (((11:ℕ)):ℝ) ≤ (2397895272799263/1000000000000000) :=
  log_next 10 (by norm_num) 40 (230258509299311/100000000000000) (1151292546497469/500000000000000) (1198947636398717/500000000000000) (2397895272799263/1000000000000000) logb10.1 logb10.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb12 : (2484906649787063/1000000000000000) ≤ Real.log (((12:ℕ)):ℝ) ∧ Real.log (((12:ℕ)):ℝ) ≤ (2484906649788893/1000000000000000) :=
  log_next 11 (by norm_num) 40 (1198947636398717/500000000000000) (2397895272799263/1000000000000000) (2484906649787063/1000000000000000) (2484906649788893/1000000000000000) logb11.1 logb11.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb13 : (2564949357460599/1000000000000000) ≤ Real.log (((13:ℕ)):ℝ) ∧ Real.log (((13:ℕ)):ℝ) ≤ (256494935746243/100000000000000) :=
  log_next 12 (by norm_num) 40 (2484906649787063/1000000000000000) (2484906649788893/1000000000000000) (2564949357460599/1000000000000000) (256494935746243/100000000000000) logb12.1 logb12.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb14 : (32988216620179/12500000000000) ≤ Real.log (((14:ℕ)):ℝ) ∧ Real.log (((14:ℕ)):ℝ) ≤ (329882166202019/125000000000000) :=
  log_next 13 (by norm_num) 40 (2564949357460599/1000000000000000) (256494935746243/100000000000000) (32988216620179/12500000000000) (329882166202019/125000000000000) logb13.1 logb13.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb15 : (2708050201101271/1000000000000000) ≤ Real.log (((15:ℕ)):ℝ) ∧ Real.log (((15:ℕ)):ℝ) ≤ (10578321098059/3906250000000) :=
  log_next 14 (by norm_num) 40 (32988216620179/12500000000000) (329882166202019/125000000000000) (2708050201101271/1000000000000000) (10578321098059/3906250000000) logb14.1 logb14.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb16 : (1386294361119421/500000000000000) ≤ Real.log (((16:ℕ)):ℝ) ∧ Real.log (((16:ℕ)):ℝ) ≤ (693147180560169/250000000000000) :=
  log_next 15 (by norm_num) 40 (2708050201101271/1000000000000000) (10578321098059/3906250000000) (1386294361119421/500000000000000) (693147180560169/250000000000000) logb15.1 logb15.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb17 : (708303336013819/250000000000000) ≤ Real.log (((17:ℕ)):ℝ) ∧ Real.log (((17:ℕ)):ℝ) ≤ (2833213344057111/1000000000000000) :=
  log_next 16 (by norm_num) 40 (1386294361119421/500000000000000) (693147180560169/250000000000000) (708303336013819/250000000000000) (2833213344057111/1000000000000000) logb16.1 logb16.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb18 : (361296469736903/125000000000000) ≤ Real.log (((18:ℕ)):ℝ) ∧ Real.log (((18:ℕ)):ℝ) ≤ (144518587894853/50000000000000) :=
  log_next 17 (by norm_num) 40 (708303336013819/250000000000000) (2833213344057111/1000000000000000) (361296469736903/125000000000000) (144518587894853/50000000000000) logb17.1 logb17.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb19 : (2944438979165499/1000000000000000) ≤ Real.log (((19:ℕ)):ℝ) ∧ Real.log (((19:ℕ)):ℝ) ≤ (368054872395917/125000000000000) :=
  log_next 18 (by norm_num) 40 (361296469736903/125000000000000) (144518587894853/50000000000000) (2944438979165499/1000000000000000) (368054872395917/125000000000000) logb18.1 logb18.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb20 : (2995732273553049/1000000000000000) ≤ Real.log (((20:ℕ)):ℝ) ∧ Real.log (((20:ℕ)):ℝ) ≤ (2995732273554887/1000000000000000) :=
  log_next 19 (by norm_num) 40 (2944438979165499/1000000000000000) (368054872395917/125000000000000) (2995732273553049/1000000000000000) (2995732273554887/1000000000000000) logb19.1 logb19.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb21 : (3044522437722481/1000000000000000) ≤ Real.log (((21:ℕ)):ℝ) ∧ Real.log (((21:ℕ)):ℝ) ≤ (19028265235777/6250000000000) :=
  log_next 20 (by norm_num) 40 (2995732273553049/1000000000000000) (2995732273554887/1000000000000000) (3044522437722481/1000000000000000) (19028265235777/6250000000000) logb20.1 logb20.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb22 : (3091042453357373/1000000000000000) ≤ Real.log (((22:ℕ)):ℝ) ∧ Real.log (((22:ℕ)):ℝ) ≤ (3091042453359213/1000000000000000) :=
  log_next 21 (by norm_num) 40 (3044522437722481/1000000000000000) (19028265235777/6250000000000) (3091042453357373/1000000000000000) (3091042453359213/1000000000000000) logb21.1 logb21.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb23 : (1567747107964103/500000000000000) ≤ Real.log (((23:ℕ)):ℝ) ∧ Real.log (((23:ℕ)):ℝ) ≤ (3135494215930047/1000000000000000) :=
  log_next 22 (by norm_num) 40 (3091042453357373/1000000000000000) (3091042453359213/1000000000000000) (1567747107964103/500000000000000) (3135494215930047/1000000000000000) logb22.1 logb22.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb24 : (3178053830347001/1000000000000000) ≤ Real.log (((24:ℕ)):ℝ) ∧ Real.log (((24:ℕ)):ℝ) ≤ (3178053830348843/1000000000000000) :=
  log_next 23 (by norm_num) 40 (1567747107964103/500000000000000) (3135494215930047/1000000000000000) (3178053830347001/1000000000000000) (3178053830348843/1000000000000000) logb23.1 logb23.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb25 : (402359478108407/125000000000000) ≤ Real.log (((25:ℕ)):ℝ) ∧ Real.log (((25:ℕ)):ℝ) ≤ (3218875824869099/1000000000000000) :=
  log_next 24 (by norm_num) 40 (3178053830347001/1000000000000000) (3178053830348843/1000000000000000) (402359478108407/125000000000000) (3218875824869099/1000000000000000) logb24.1 logb24.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb26 : (3258096538020537/1000000000000000) ≤ Real.log (((26:ℕ)):ℝ) ∧ Real.log (((26:ℕ)):ℝ) ≤ (3258096538022381/1000000000000000) :=
  log_next 25 (by norm_num) 40 (402359478108407/125000000000000) (3218875824869099/1000000000000000) (3258096538020537/1000000000000000) (3258096538022381/1000000000000000) logb25.1 logb25.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb27 : (411979608250423/125000000000000) ≤ Real.log (((27:ℕ)):ℝ) ∧ Real.log (((27:ℕ)):ℝ) ≤ (3295836866005229/1000000000000000) :=
  log_next 26 (by norm_num) 40 (3258096538020537/1000000000000000) (3258096538022381/1000000000000000) (411979608250423/125000000000000) (3295836866005229/1000000000000000) logb26.1 logb26.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb28 : (1666102255087129/500000000000000) ≤ Real.log (((28:ℕ)):ℝ) ∧ Real.log (((28:ℕ)):ℝ) ≤ (416525563772013/125000000000000) :=
  log_next 27 (by norm_num) 40 (411979608250423/125000000000000) (3295836866005229/1000000000000000) (1666102255087129/500000000000000) (416525563772013/125000000000000) logb27.1 logb27.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb29 : (420911978748191/125000000000000) ≤ Real.log (((29:ℕ)):ℝ) ∧ Real.log (((29:ℕ)):ℝ) ≤ (26938366639899/8000000000000) :=
  log_next 28 (by norm_num) 40 (1666102255087129/500000000000000) (416525563772013/125000000000000) (420911978748191/125000000000000) (26938366639899/8000000000000) logb28.1 logb28.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb30 : (3401197381661209/1000000000000000) ≤ Real.log (((30:ℕ)):ℝ) ∧ Real.log (((30:ℕ)):ℝ) ≤ (3401197381663057/1000000000000000) :=
  log_next 29 (by norm_num) 40 (420911978748191/125000000000000) (26938366639899/8000000000000) (3401197381661209/1000000000000000) (3401197381663057/1000000000000000) logb29.1 logb29.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb31 : (3433987204484199/1000000000000000) ≤ Real.log (((31:ℕ)):ℝ) ∧ Real.log (((31:ℕ)):ℝ) ≤ (107312100140189/31250000000000) :=
  log_next 30 (by norm_num) 40 (3401197381661209/1000000000000000) (3401197381663057/1000000000000000) (3433987204484199/1000000000000000) (107312100140189/31250000000000) logb30.1 logb30.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb32 : (3465735902798779/1000000000000000) ≤ Real.log (((32:ℕ)):ℝ) ∧ Real.log (((32:ℕ)):ℝ) ≤ (3465735902800629/1000000000000000) :=
  log_next 31 (by norm_num) 40 (3433987204484199/1000000000000000) (107312100140189/31250000000000) (3465735902798779/1000000000000000) (3465735902800629/1000000000000000) logb31.1 logb31.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb33 : (874126890366383/250000000000000) ≤ Real.log (((33:ℕ)):ℝ) ∧ Real.log (((33:ℕ)):ℝ) ≤ (3496507561467383/1000000000000000) :=
  log_next 32 (by norm_num) 40 (3465735902798779/1000000000000000) (3465735902800629/1000000000000000) (874126890366383/250000000000000) (3496507561467383/1000000000000000) logb32.1 logb32.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((-1210986619/1250000000) ≤ Real.cos (6947/2048) ∧ Real.cos (6947/2048) ≤ (-9687892951/10000000000)) ∧ ((-154928539/625000000) ≤ Real.sin (6947/2048) ∧ Real.sin (6947/2048) ≤ (-2478856623/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (129/256) 129 256 (11831203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 128 256 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-2328505777/2500000000) ≤ Real.cos (5671/2048) ∧ Real.cos (5671/2048) ≤ (-9314023107/10000000000)) ∧ ((909978487/2500000000) ≤ Real.sin (5671/2048) ∧ Real.sin (5671/2048) ≤ (3639913949/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (129/256) 129 256 (602803/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 128 256 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((876879337/1000000000) ≤ Real.cos (1027/2048) ∧ Real.cos (1027/2048) ≤ (8768793371/10000000000)) ∧ ((4807105451/10000000000) ≤ Real.sin (1027/2048) ∧ Real.sin (1027/2048) ≤ (1201776363/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (129/256) 129 256 (4171651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 128 256 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-8894672303/10000000000) ≤ Real.cos (3703/1024) ∧ Real.cos (3703/1024) ≤ (-4447336151/5000000000)) ∧ ((-2284994783/5000000000) ≤ Real.sin (3703/1024) ∧ Real.sin (3703/1024) ≤ (-913997913/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (129/256) 129 256 (3727987/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 128 256 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9925608361/10000000000) ≤ Real.cos (6309/1024) ∧ Real.cos (6309/1024) ≤ (4962804181/5000000000)) ∧ ((-608748441/5000000000) ≤ Real.sin (6309/1024) ∧ Real.sin (6309/1024) ≤ (-1217496881/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (129/256) 129 256 (850187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 128 256 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-4430418183/10000000000) ≤ Real.cos (4157/2048) ∧ Real.cos (4157/2048) ≤ (-2215209091/5000000000)) ∧ ((4482504733/5000000000) ≤ Real.sin (4157/2048) ∧ Real.sin (4157/2048) ≤ (8965009467/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (129/256) 129 256 (6293171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 128 256 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-7303500631/10000000000) ≤ Real.cos (3987/1024) ∧ Real.cos (3987/1024) ≤ (-730350063/1000000000)) ∧ ((-1366146091/2000000000) ≤ Real.sin (3987/1024) ∧ Real.sin (3987/1024) ≤ (-3415365227/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (129/256) 129 256 (5883653/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 128 256 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((7350205289/10000000000) ≤ Real.cos (5671/1024) ∧ Real.cos (5671/1024) ≤ (735020529/1000000000)) ∧ ((-3390224263/5000000000) ≤ Real.sin (5671/1024) ∧ Real.sin (5671/1024) ≤ (-271217941/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (129/256) 129 256 (5544609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 128 256 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((59848859/80000000) ≤ Real.cos (743/1024) ∧ Real.cos (743/1024) ≤ (467569211/625000000)) ∧ ((3317869513/5000000000) ≤ Real.sin (743/1024) ∧ Real.sin (743/1024) ≤ (6635739027/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (129/256) 129 256 (2628957/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 128 256 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-932182689/2000000000) ≤ Real.cos (2105/1024) ∧ Real.cos (2105/1024) ≤ (-1165228361/2500000000)) ∧ ((221184151/250000000) ≤ Real.sin (2105/1024) ∧ Real.sin (2105/1024) ≤ (8847366041/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (129/256) 129 256 (2505679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 128 256 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9917019427/10000000000) ≤ Real.cos (3349/1024) ∧ Real.cos (3349/1024) ≤ (-4958509713/5000000000)) ∧ ((-257116759/2000000000) ≤ Real.sin (3349/1024) ∧ Real.sin (3349/1024) ≤ (-642791897/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (129/256) 129 256 (4796379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 128 256 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-3190184751/10000000000) ≤ Real.cos (4493/1024) ∧ Real.cos (4493/1024) ≤ (-12760739/40000000)) ∧ ((-1895496993/2000000000) ≤ Real.sin (4493/1024) ∧ Real.sin (4493/1024) ≤ (-2369371241/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (129/256) 129 256 (4606771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 128 256 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((1303628563/2000000000) ≤ Real.cos (11105/2048) ∧ Real.cos (11105/2048) ≤ (203691963/312500000)) ∧ ((-3791893137/5000000000) ≤ Real.sin (11105/2048) ∧ Real.sin (11105/2048) ≤ (-7583786273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (129/256) 129 256 (4437911/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 128 256 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((1989594673/2000000000) ≤ Real.cos (209/2048) ∧ Real.cos (209/2048) ≤ (4973986683/5000000000)) ∧ ((1018737411/10000000000) ≤ Real.sin (209/2048) ∧ Real.sin (209/2048) ≤ (254684353/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (129/256) 129 256 (2143137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 128 256 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((1344586859/2500000000) ≤ Real.cos (1027/1024) ∧ Real.cos (1027/1024) ≤ (5378347437/10000000000)) ∧ ((4215251441/5000000000) ≤ Real.sin (1027/1024) ∧ Real.sin (1027/1024) ≤ (8430502883/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (129/256) 129 256 (4149121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 128 256 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-1373726349/5000000000) ≤ Real.cos (3787/2048) ∧ Real.cos (3787/2048) ≤ (-2747452697/10000000000)) ∧ ((150237039/156250000) ≤ Real.sin (3787/2048) ∧ Real.sin (3787/2048) ≤ (9615170497/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (129/256) 129 256 (4024285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 128 256 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-2200372899/2500000000) ≤ Real.cos (5421/2048) ∧ Real.cos (5421/2048) ≤ (-1760298319/2000000000)) ∧ ((949394453/2000000000) ≤ Real.sin (5421/2048) ∧ Real.sin (5421/2048) ≤ (2373486133/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (129/256) 129 256 (3910029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 128 256 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9663223801/10000000000) ≤ Real.cos (6967/2048) ∧ Real.cos (6967/2048) ≤ (-48316119/50000000)) ∧ ((-10293381/40000000) ≤ Real.sin (6967/2048) ∧ Real.sin (6967/2048) ≤ (-2573345249/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (129/256) 129 256 (3804939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (15035/65536) :=
  rpow_hi 19 (by norm_num) (1/2) 128 256 (15035/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-2801356089/5000000000) ≤ Real.cos (8433/2048) ∧ Real.cos (8433/2048) ≤ (-5602712177/10000000000)) ∧ ((-258846631/312500000) ≤ Real.sin (8433/2048) ∧ Real.sin (8433/2048) ≤ (-8283092191/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (129/256) 129 256 (3707853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1875751/8388608) :=
  rpow_hi 20 (by norm_num) (1/2) 128 256 (1875751/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((107914429/1250000000) ≤ Real.cos (2457/512) ∧ Real.cos (2457/512) ≤ (863315433/10000000000)) ∧ ((-9962664627/10000000000) ≤ Real.sin (2457/512) ∧ Real.sin (2457/512) ≤ (-4981332313/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (129/256) 129 256 (904451/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3661091/16777216) :=
  rpow_hi 21 (by norm_num) (1/2) 128 256 (3661091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((6712198467/10000000000) ≤ Real.cos (5579/1024) ∧ Real.cos (5579/1024) ≤ (1678049617/2500000000)) ∧ ((-3706291669/5000000000) ≤ Real.sin (5579/1024) ∧ Real.sin (5579/1024) ≤ (-7412583337/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (129/256) 129 256 (3533983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3576917/16777216) :=
  rpow_hi 22 (by norm_num) (1/2) 128 256 (3576917/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((9771174903/10000000000) ≤ Real.cos (12429/2048) ∧ Real.cos (12429/2048) ≤ (1221396863/1250000000)) ∧ ((-1063501411/5000000000) ≤ Real.sin (12429/2048) ∧ Real.sin (12429/2048) ≤ (-2127002821/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (129/256) 129 256 (3455703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1749147/8388608) :=
  rpow_hi 23 (by norm_num) (1/2) 128 256 (1749147/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((464444523/500000000) ≤ Real.cos (777/2048) ∧ Real.cos (777/2048) ≤ (9288890461/10000000000)) ∧ ((92589531/250000000) ≤ Real.sin (777/2048) ∧ Real.sin (777/2048) ≤ (3703581241/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (129/256) 129 256 (3382381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3424637/16777216) :=
  rpow_hi 24 (by norm_num) (1/2) 128 256 (3424637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((5823183927/10000000000) ≤ Real.cos (243/256) ∧ Real.cos (243/256) ≤ (727897991/1250000000)) ∧ ((4064804083/5000000000) ≤ Real.sin (243/256) ∧ Real.sin (243/256) ≤ (8129608167/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (129/256) 129 256 (1656757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1677723/8388608) :=
  rpow_hi 25 (by norm_num) (1/2) 128 256 (1677723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-2423178997/2500000000) ≤ Real.cos (6943/2048) ∧ Real.cos (6943/2048) ≤ (-9692715987/10000000000)) ∧ ((-1229965121/5000000000) ≤ Real.sin (6943/2048) ∧ Real.sin (6943/2048) ≤ (-2459930241/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 130 256 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((2:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1478901/2097152) :=
  rpow_hi 2 (by norm_num) (129/256) 129 256 (1478901/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-929973367/1000000000) ≤ Real.cos (5663/2048) ∧ Real.cos (5663/2048) ≤ (-9299733669/10000000000)) ∧ ((919067247/2500000000) ≤ Real.sin (5663/2048) ∧ Real.sin (5663/2048) ≤ (3676268989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 130 256 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((3:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (9644853/16777216) :=
  rpow_hi 3 (by norm_num) (129/256) 129 256 (9644853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((8789833607/10000000000) ≤ Real.cos (509/1024) ∧ Real.cos (509/1024) ≤ (1098729201/1250000000)) ∧ ((4768524421/10000000000) ≤ Real.sin (509/1024) ∧ Real.sin (509/1024) ≤ (2384262211/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 130 256 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((4:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (8343307/16777216) :=
  rpow_hi 4 (by norm_num) (129/256) 129 256 (8343307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-139360777/156250000) ≤ Real.cos (7395/2048) ∧ Real.cos (7395/2048) ≤ (-8919089727/10000000000)) ∧ ((-2261074879/5000000000) ≤ Real.sin (7395/2048) ∧ Real.sin (7395/2048) ≤ (-4522149757/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 130 256 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((5:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (7455979/16777216) :=
  rpow_hi 5 (by norm_num) (129/256) 129 256 (7455979/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((9918304247/10000000000) ≤ Real.cos (6303/1024) ∧ Real.cos (6303/1024) ≤ (1239788031/1250000000)) ∧ ((-1275633511/10000000000) ≤ Real.sin (6303/1024) ∧ Real.sin (6303/1024) ≤ (-127563351/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 130 256 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((6:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (6801501/16777216) :=
  rpow_hi 6 (by norm_num) (129/256) 129 256 (6801501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-437342251/1000000000) ≤ Real.cos (259/128) ∧ Real.cos (259/128) ≤ (-4373422509/10000000000)) ∧ ((8992951437/10000000000) ≤ Real.sin (259/128) ∧ Real.sin (259/128) ≤ (4496475719/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 130 256 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((7:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (786647/2097152) :=
  rpow_hi 7 (by norm_num) (129/256) 129 256 (786647/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-1837506017/2500000000) ≤ Real.cos (995/256) ∧ Real.cos (995/256) ≤ (-7350024067/10000000000)) ∧ ((-6780644971/10000000000) ≤ Real.sin (995/256) ∧ Real.sin (995/256) ≤ (-678064497/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 130 256 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((8:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2941829/8388608) :=
  rpow_hi 8 (by norm_num) (129/256) 129 256 (2941829/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((7300347097/10000000000) ≤ Real.cos (11327/2048) ∧ Real.cos (11327/2048) ≤ (3650173549/5000000000)) ∧ ((-6834100691/10000000000) ≤ Real.sin (11327/2048) ∧ Real.sin (11327/2048) ≤ (-683410069/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 130 256 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((9:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2772307/8388608) :=
  rpow_hi 9 (by norm_num) (129/256) 129 256 (2772307/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((1506544051/2000000000) ≤ Real.cos (735/1024) ∧ Real.cos (735/1024) ≤ (58849377/78125000)) ∧ ((1644272741/2500000000) ≤ Real.sin (735/1024) ∧ Real.sin (735/1024) ≤ (1315418193/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 130 256 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((10:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5257919/16777216) :=
  rpow_hi 10 (by norm_num) (129/256) 129 256 (5257919/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-2295825931/5000000000) ≤ Real.cos (2097/1024) ∧ Real.cos (2097/1024) ≤ (-4591651861/10000000000)) ∧ ((8883509057/10000000000) ≤ Real.sin (2097/1024) ∧ Real.sin (2097/1024) ≤ (4441754529/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 130 256 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((11:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5011363/16777216) :=
  rpow_hi 11 (by norm_num) (129/256) 129 256 (5011363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-9927349/10000000) ≤ Real.cos (6681/2048) ∧ Real.cos (6681/2048) ≤ (-9927348999/10000000000)) ∧ ((-601610721/5000000000) ≤ Real.sin (6681/2048) ∧ Real.sin (6681/2048) ≤ (-1203221441/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 130 256 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((12:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (149887/524288) :=
  rpow_hi 12 (by norm_num) (129/256) 129 256 (149887/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-3268744471/10000000000) ≤ Real.cos (8969/2048) ∧ Real.cos (8969/2048) ≤ (-326874447/1000000000)) ∧ ((-2362669433/2500000000) ≤ Real.sin (8969/2048) ∧ Real.sin (8969/2048) ≤ (-9450677731/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 130 256 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((13:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (575847/2097152) :=
  rpow_hi 13 (by norm_num) (129/256) 129 256 (575847/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((1612809387/2500000000) ≤ Real.cos (11087/2048) ∧ Real.cos (11087/2048) ≤ (6451237549/10000000000)) ∧ ((-1910195247/2500000000) ≤ Real.sin (11087/2048) ∧ Real.sin (11087/2048) ≤ (-7640780987/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 130 256 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((14:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1109479/4194304) :=
  rpow_hi 14 (by norm_num) (129/256) 129 256 (1109479/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((9956542771/10000000000) ≤ Real.cos (191/2048) ∧ Real.cos (191/2048) ≤ (2489135693/2500000000)) ∧ ((93126583/1000000000) ≤ Real.sin (191/2048) ∧ Real.sin (191/2048) ≤ (931265831/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 130 256 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((15:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (4286279/16777216) :=
  rpow_hi 15 (by norm_num) (129/256) 129 256 (4286279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((2728163767/5000000000) ≤ Real.cos (2035/2048) ∧ Real.cos (2035/2048) ≤ (1091265507/2000000000)) ∧ ((419012201/500000000) ≤ Real.sin (2035/2048) ∧ Real.sin (2035/2048) ≤ (8380244021/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 130 256 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((16:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2074563/8388608) :=
  rpow_hi 16 (by norm_num) (129/256) 129 256 (2074563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((-2658132501/10000000000) ≤ Real.cos (471/256) ∧ Real.cos (471/256) ≤ (-1063253/4000000)) ∧ ((2410061353/2500000000) ≤ Real.sin (471/256) ∧ Real.sin (471/256) ≤ (9640245413/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (65/128) 130 256 (3979993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((17:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2012145/8388608) :=
  rpow_hi 17 (by norm_num) (129/256) 129 256 (2012145/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-8757074169/10000000000) ≤ Real.cos (2701/1024) ∧ Real.cos (2701/1024) ≤ (-1094634271/1250000000)) ∧ ((2414210637/5000000000) ≤ Real.sin (2701/1024) ∧ Real.sin (2701/1024) ≤ (193136851/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (65/128) 130 256 (3866131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((18:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1955017/8388608) :=
  rpow_hi 18 (by norm_num) (129/256) 129 256 (1955017/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (65/128) 130 256 (1880713/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((19:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (237809/1048576) :=
  rpow_hi 19 (by norm_num) (129/256) 129 256 (237809/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt125 : ((-1420833327/2500000000) ≤ Real.cos (8413/2048) ∧ Real.cos (8413/2048) ≤ (-5683333307/10000000000)) ∧ ((-822798411/1000000000) ≤ Real.sin (8413/2048) ∧ Real.sin (8413/2048) ≤ (-8227984109/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp126 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (65/128) 130 256 (916179/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((20:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1853929/8388608) :=
  rpow_hi 20 (by norm_num) (129/256) 129 256 (1853929/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt128 : ((95139451/1250000000) ≤ Real.cos (9807/2048) ∧ Real.cos (9807/2048) ≤ (761115609/10000000000)) ∧ ((-4985496541/5000000000) ≤ Real.sin (9807/2048) ∧ Real.sin (9807/2048) ≤ (-9970993081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp129 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (65/128) 130 256 (3575033/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((21:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3617809/16777216) :=
  rpow_hi 21 (by norm_num) (129/256) 129 256 (3617809/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt131 : ((6635838999/10000000000) ≤ Real.cos (11137/2048) ∧ Real.cos (11137/2048) ≤ (6635839/10000000)) ∧ ((-74810187/100000000) ≤ Real.sin (11137/2048) ∧ Real.sin (11137/2048) ≤ (-7481018699/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp132 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (65/128) 130 256 (3491569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((22:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (883497/4194304) :=
  rpow_hi 22 (by norm_num) (129/256) 129 256 (883497/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt134 : ((1949552583/2000000000) ≤ Real.cos (12407/2048) ∧ Real.cos (12407/2048) ≤ (2436940729/2500000000)) ∧ ((-3570947/16000000) ≤ Real.sin (12407/2048) ∧ Real.sin (12407/2048) ≤ (-1115920937/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp135 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (65/128) 130 256 (853409/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((23:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (863927/4194304) :=
  rpow_hi 23 (by norm_num) (129/256) 129 256 (863927/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt137 : ((1865275529/2000000000) ≤ Real.cos (189/512) ∧ Real.cos (189/512) ≤ (4663188823/5000000000)) ∧ ((3608140797/10000000000) ≤ Real.sin (189/512) ∧ Real.sin (189/512) ≤ (1804070399/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp138 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (65/128) 130 256 (3340651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((24:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1691193/8388608) :=
  rpow_hi 24 (by norm_num) (129/256) 129 256 (1691193/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (65/128) 130 256 (204507/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((25:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3313519/16777216) :=
  rpow_hi 25 (by norm_num) (129/256) 129 256 (3313519/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt142 : ((-4850533659/5000000000) ≤ Real.cos (867/256) ∧ Real.cos (867/256) ≤ (-9701067317/10000000000)) ∧ ((-2426786537/10000000000) ≤ Real.sin (867/256) ∧ Real.sin (867/256) ≤ (-303348317/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp143 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (131/256) 131 256 (2941827/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 130 256 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt145 : ((-9279854037/10000000000) ≤ Real.cos (1413/512) ∧ Real.cos (1413/512) ≤ (-2319963509/2500000000)) ∧ ((1863082731/5000000000) ≤ Real.sin (1413/512) ∧ Real.sin (1413/512) ≤ (3726165463/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp146 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (131/256) 131 256 (4781211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 130 256 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt148 : ((4411112657/5000000000) ≤ Real.cos (251/512) ∧ Real.cos (251/512) ≤ (1764445063/2000000000)) ∧ ((14713521/31250000) ≤ Real.sin (251/512) ∧ Real.sin (251/512) ≤ (4708326721/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp149 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (131/256) 131 256 (2063357/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 130 256 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt151 : ((-2238536619/2500000000) ≤ Real.cos (7379/2048) ∧ Real.cos (7379/2048) ≤ (-358165859/400000000)) ∧ ((-2226166037/5000000000) ≤ Real.sin (7379/2048) ∧ Real.sin (7379/2048) ≤ (-4452332073/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp152 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (131/256) 131 256 (1840703/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 130 256 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt154 : ((9906709689/10000000000) ≤ Real.cos (3147/512) ∧ Real.cos (3147/512) ≤ (990670969/1000000000)) ∧ ((-272551143/2000000000) ≤ Real.sin (3147/512) ∧ Real.sin (3147/512) ≤ (-681377857/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp155 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (131/256) 131 256 (6706951/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 130 256 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt157 : ((-535674197/1250000000) ≤ Real.cos (1031/512) ∧ Real.cos (1031/512) ≤ (-171415743/400000000)) ∧ ((2258807787/2500000000) ≤ Real.sin (1031/512) ∧ Real.sin (1031/512) ≤ (9035231149/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp158 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (131/256) 131 256 (6198223/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 130 256 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt160 : ((-148383291/200000000) ≤ Real.cos (7939/2048) ∧ Real.cos (7939/2048) ≤ (-7419164549/10000000000)) ∧ ((-6704923369/10000000000) ≤ Real.sin (7939/2048) ∧ Real.sin (7939/2048) ≤ (-838115421/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp161 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (131/256) 131 256 (5788841/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 130 256 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt163 : ((112914283/156250000) ≤ Real.cos (11305/2048) ∧ Real.cos (11305/2048) ≤ (7226514113/10000000000)) ∧ ((-276485063/400000000) ≤ Real.sin (11305/2048) ∧ Real.sin (11305/2048) ≤ (-3456063287/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp164 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (131/256) 131 256 (1362561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 130 256 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt166 : ((950763437/1250000000) ≤ Real.cos (1447/2048) ∧ Real.cos (1447/2048) ≤ (7606107497/10000000000)) ∧ ((1623020501/2500000000) ≤ Real.sin (1447/2048) ∧ Real.sin (1447/2048) ≤ (1298416401/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp167 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (131/256) 131 256 (5164175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 130 256 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt169 : ((-4487235343/10000000000) ≤ Real.cos (2085/1024) ∧ Real.cos (2085/1024) ≤ (-2243617671/5000000000)) ∧ ((8936706271/10000000000) ≤ Real.sin (2085/1024) ∧ Real.sin (2085/1024) ≤ (279272071/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp170 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (131/256) 131 256 (4918351/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 130 256 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt172 : ((-9941296761/10000000000) ≤ Real.cos (13/4) ∧ Real.cos (13/4) ≤ (-248532419/250000000)) ∧ ((-540975673/5000000000) ≤ Real.sin (13/4) ∧ Real.sin (13/4) ≤ (-216390269/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp173 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (131/256) 131 256 (4704163/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 130 256 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt175 : ((-677691429/2000000000) ≤ Real.cos (8943/2048) ∧ Real.cos (8943/2048) ≤ (-423557143/1250000000)) ∧ ((-9408419537/10000000000) ≤ Real.sin (8943/2048) ∧ Real.sin (8943/2048) ≤ (-588026221/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp176 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (131/256) 131 256 (282211/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 130 256 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt178 : ((3174973443/5000000000) ≤ Real.cos (2765/512) ∧ Real.cos (2765/512) ≤ (6349946887/10000000000)) ∧ ((-3862582509/5000000000) ≤ Real.sin (2765/512) ∧ Real.sin (2765/512) ≤ (-7725165017/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp179 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (131/256) 131 256 (1086837/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 130 256 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt181 : ((9968343999/10000000000) ≤ Real.cos (163/2048) ∧ Real.cos (163/2048) ≤ (1246043/1250000)) ∧ ((198764607/2500000000) ≤ Real.sin (163/2048) ∧ Real.sin (163/2048) ≤ (795058429/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp182 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (131/256) 131 256 (4196543/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 130 256 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt184 : ((5570387673/10000000000) ≤ Real.cos (2007/2048) ∧ Real.cos (2007/2048) ≤ (2785193837/5000000000)) ∧ ((8304864909/10000000000) ≤ Real.sin (2007/2048) ∧ Real.sin (2007/2048) ≤ (830486491/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp185 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (131/256) 131 256 (4060213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 130 256 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt187 : ((-504272639/2000000000) ≤ Real.cos (3739/2048) ∧ Real.cos (3739/2048) ≤ (-1260681597/5000000000)) ∧ ((9676917259/10000000000) ≤ Real.sin (3739/2048) ∧ Real.sin (3739/2048) ≤ (483845863/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp188 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (131/256) 131 256 (984047/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (((17:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1989999/8388608) :=
  rpow_hi 17 (by norm_num) (65/128) 130 256 (1989999/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt190 : ((-2171352089/2500000000) ≤ Real.cos (1343/512) ∧ Real.cos (1343/512) ≤ (-1737081671/2000000000)) ∧ ((1239044029/2500000000) ≤ Real.sin (1343/512) ∧ Real.sin (1343/512) ≤ (4956176117/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp191 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (131/256) 131 256 (1911363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((18:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (483267/2097152) :=
  rpow_hi 18 (by norm_num) (65/128) 130 256 (483267/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt193 : ((-194463273/200000000) ≤ Real.cos (6917/2048) ∧ Real.cos (6917/2048) ≤ (-9723163649/10000000000)) ∧ ((-2336683257/10000000000) ≤ Real.sin (6917/2048) ∧ Real.sin (6917/2048) ≤ (-292085407/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp194 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (131/256) 131 256 (3718411/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (((19:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3761431/16777216) :=
  rpow_hi 19 (by norm_num) (65/128) 130 256 (3761431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt196 : ((-1450811591/2500000000) ≤ Real.cos (8383/2048) ∧ Real.cos (8383/2048) ≤ (-5803246363/10000000000)) ∧ ((-254495387/312500000) ≤ Real.sin (8383/2048) ∧ Real.sin (8383/2048) ≤ (-8143852383/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp197 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (131/256) 131 256 (3622081/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (((20:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3664721/16777216) :=
  rpow_hi 20 (by norm_num) (65/128) 130 256 (3664721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt199 : ((122995941/2000000000) ≤ Real.cos (9777/2048) ∧ Real.cos (9777/2048) ≤ (307489853/5000000000)) ∧ ((-1996214417/2000000000) ≤ Real.sin (9777/2048) ∧ Real.sin (9777/2048) ≤ (-2495268021/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp200 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (131/256) 131 256 (3532769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (((21:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1787519/8388608) :=
  rpow_hi 21 (by norm_num) (65/128) 130 256 (1787519/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt202 : ((6521845059/10000000000) ≤ Real.cos (5553/1024) ∧ Real.cos (5553/1024) ≤ (326092253/500000000)) ∧ ((-7580602683/10000000000) ≤ Real.sin (5553/1024) ∧ Real.sin (5553/1024) ≤ (-3790301341/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp203 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (131/256) 131 256 (3449663/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (((22:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1745787/8388608) :=
  rpow_hi 22 (by norm_num) (65/128) 130 256 (1745787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt205 : ((4856432379/5000000000) ≤ Real.cos (1547/256) ∧ Real.cos (1547/256) ≤ (9712864759/10000000000)) ∧ ((-2379129711/10000000000) ≤ Real.sin (1547/256) ∧ Real.sin (1547/256) ≤ (-237912971/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp206 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (131/256) 131 256 (210755/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (((23:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3413641/16777216) :=
  rpow_hi 23 (by norm_num) (65/128) 130 256 (3413641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt208 : ((93816141/100000000) ≤ Real.cos (181/512) ∧ Real.cos (181/512) ≤ (9381614101/10000000000)) ∧ ((1730990819/5000000000) ≤ Real.sin (181/512) ∧ Real.sin (181/512) ≤ (3461981639/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp209 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (131/256) 131 256 (3299435/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (((24:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (208791/1048576) :=
  rpow_hi 24 (by norm_num) (65/128) 130 256 (208791/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt211 : ((188609059/312500000) ≤ Real.cos (945/1024) ∧ Real.cos (945/1024) ≤ (6035489889/10000000000)) ∧ ((797325917/1000000000) ≤ Real.sin (945/1024) ∧ Real.sin (945/1024) ≤ (7973259171/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp212 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (131/256) 131 256 (3231227/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (((25:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3272117/16777216) :=
  rpow_hi 25 (by norm_num) (65/128) 130 256 (3272117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt214 : ((1004119777/10000000000) ≤ Real.cos (3011/2048) ∧ Real.cos (3011/2048) ≤ (502059889/5000000000)) ∧ ((9716269/9765625) ≤ Real.sin (3011/2048) ∧ Real.sin (3011/2048) ≤ (9949459457/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp215 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (131/256) 131 256 (3167023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (((26:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (400949/2097152) :=
  rpow_hi 26 (by norm_num) (65/128) 130 256 (400949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt217 : ((-516295577/1250000000) ≤ Real.cos (4089/2048) ∧ Real.cos (4089/2048) ≤ (-826072923/2000000000)) ∧ ((1821428979/2000000000) ≤ Real.sin (4089/2048) ∧ Real.sin (4089/2048) ≤ (142299139/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp218 : (1553223/8388608) ≤ (((27:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (131/256) 131 256 (1553223/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (((27:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (196669/1048576) :=
  rpow_hi 27 (by norm_num) (65/128) 130 256 (196669/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt220 : ((-1004344099/1250000000) ≤ Real.cos (641/256) ∧ Real.cos (641/256) ≤ (-8034752791/10000000000)) ∧ ((1488345297/2500000000) ≤ Real.sin (641/256) ∧ Real.sin (641/256) ≤ (5953381189/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp221 : (1524585/8388608) ≤ (((28:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (131/256) 131 256 (1524585/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (((28:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (772281/4194304) :=
  rpow_hi 28 (by norm_num) (65/128) 130 256 (772281/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt223 : ((-1978009371/2000000000) ≤ Real.cos (3065/1024) ∧ Real.cos (3065/1024) ≤ (-4945023427/5000000000)) ∧ ((1478841849/10000000000) ≤ Real.sin (3065/1024) ∧ Real.sin (3065/1024) ≤ (29576837/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp224 : (2994905/16777216) ≤ (((29:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (131/256) 131 256 (2994905/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (((29:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (758641/4194304) :=
  rpow_hi 29 (by norm_num) (65/128) 130 256 (758641/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt226 : ((-947741391/1000000000) ≤ Real.cos (7099/2048) ∧ Real.cos (7099/2048) ≤ (-9477413909/10000000000)) ∧ ((-638079167/2000000000) ≤ Real.sin (7099/2048) ∧ Real.sin (7099/2048) ≤ (-1595197917/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp227 : (2943397/16777216) ≤ (((30:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (131/256) 131 256 (2943397/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (((30:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2982769/16777216) :=
  rpow_hi 30 (by norm_num) (65/128) 130 256 (2982769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt229 : ((-354669801/500000000) ≤ Real.cos (2009/512) ∧ Real.cos (2009/512) ≤ (-7093396019/10000000000)) ∧ ((-1762167219/2500000000) ≤ Real.sin (2009/512) ∧ Real.sin (2009/512) ≤ (-56389351/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp230 : (1447211/8388608) ≤ (((31:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (131/256) 131 256 (1447211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (((31:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1466757/8388608) :=
  rpow_hi 31 (by norm_num) (65/128) 130 256 (1466757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp232 : (2847777/16777216) ≤ (((32:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 32 (by norm_num) (131/256) 131 256 (2847777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp233 : (((32:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1443299/8388608) :=
  rpow_hi 32 (by norm_num) (65/128) 130 256 (1443299/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt234 : ((33364971/400000000) ≤ Real.cos (4911/1024) ∧ Real.cos (4911/1024) ≤ (208531069/2500000000)) ∧ ((-9965151113/10000000000) ≤ Real.sin (4911/1024) ∧ Real.sin (4911/1024) ≤ (-1245643889/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp235 : (1401643/8388608) ≤ (((33:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 33 (by norm_num) (131/256) 131 256 (1401643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp236 : (((33:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1420921/8388608) :=
  rpow_hi 33 (by norm_num) (65/128) 130 256 (1420921/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp237 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 132 256 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp238 : (((2:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (11767313/16777216) :=
  rpow_hi 2 (by norm_num) (131/256) 131 256 (11767313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp239 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 132 256 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp240 : (((3:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (9562427/16777216) :=
  rpow_hi 3 (by norm_num) (131/256) 131 256 (9562427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp241 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 132 256 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp242 : (((4:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (8253433/16777216) :=
  rpow_hi 4 (by norm_num) (131/256) 131 256 (8253433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp243 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 132 256 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp244 : (((5:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (7362817/16777216) :=
  rpow_hi 5 (by norm_num) (131/256) 131 256 (7362817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp245 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 132 256 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp246 : (((6:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1676739/4194304) :=
  rpow_hi 6 (by norm_num) (131/256) 131 256 (1676739/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp247 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 132 256 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp248 : (((7:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1549557/4194304) :=
  rpow_hi 7 (by norm_num) (131/256) 131 256 (1549557/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp249 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 132 256 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp250 : (((8:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2894423/8388608) :=
  rpow_hi 8 (by norm_num) (131/256) 131 256 (2894423/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp251 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 132 256 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp252 : (((9:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (5450249/16777216) :=
  rpow_hi 9 (by norm_num) (131/256) 131 256 (5450249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp253 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 132 256 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp254 : (((10:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1291045/4194304) :=
  rpow_hi 10 (by norm_num) (131/256) 131 256 (1291045/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp255 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 132 256 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp256 : (((11:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1229589/4194304) :=
  rpow_hi 11 (by norm_num) (131/256) 131 256 (1229589/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp257 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 132 256 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp258 : (((12:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (588021/2097152) :=
  rpow_hi 12 (by norm_num) (131/256) 131 256 (588021/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp259 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 132 256 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp260 : (((13:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4515381/16777216) :=
  rpow_hi 13 (by norm_num) (131/256) 131 256 (4515381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp261 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 132 256 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp262 : (((14:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4347353/16777216) :=
  rpow_hi 14 (by norm_num) (131/256) 131 256 (4347353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp263 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 132 256 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp264 : (((15:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1049137/4194304) :=
  rpow_hi 15 (by norm_num) (131/256) 131 256 (1049137/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp265 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 132 256 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp266 : (((16:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2030109/8388608) :=
  rpow_hi 16 (by norm_num) (131/256) 131 256 (2030109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp267 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 132 256 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp268 : (((17:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3936193/16777216) :=
  rpow_hi 17 (by norm_num) (131/256) 131 256 (3936193/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp269 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (33/64) 132 256 (118119/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp270 : (((18:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3822731/16777216) :=
  rpow_hi 18 (by norm_num) (131/256) 131 256 (3822731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp271 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (33/64) 132 256 (229743/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp272 : (((19:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (232401/1048576) :=
  rpow_hi 19 (by norm_num) (131/256) 131 256 (232401/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp273 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (33/64) 132 256 (1789971/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp274 : (((20:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1811043/8388608) :=
  rpow_hi 20 (by norm_num) (131/256) 131 256 (1811043/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp275 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (33/64) 132 256 (3491003/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp276 : (((21:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1766387/8388608) :=
  rpow_hi 21 (by norm_num) (131/256) 131 256 (1766387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp277 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (33/64) 132 256 (3408261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp278 : (((22:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (862417/4194304) :=
  rpow_hi 22 (by norm_num) (131/256) 131 256 (862417/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp279 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 23 (by norm_num) (33/64) 132 256 (3331031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp280 : (((23:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3372085/16777216) :=
  rpow_hi 23 (by norm_num) (131/256) 131 256 (3372085/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp281 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 24 (by norm_num) (33/64) 132 256 (407341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp282 : (((24:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (206215/1048576) :=
  rpow_hi 24 (by norm_num) (131/256) 131 256 (206215/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp283 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 25 (by norm_num) (33/64) 132 256 (3190853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp284 : (((25:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (6311/32768) :=
  rpow_hi 25 (by norm_num) (131/256) 131 256 (6311/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp285 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 26 (by norm_num) (33/64) 132 256 (3126971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp286 : (((26:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (791757/4194304) :=
  rpow_hi 26 (by norm_num) (131/256) 131 256 (791757/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp287 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 27 (by norm_num) (33/64) 132 256 (3066709/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp288 : (((27:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3106451/16777216) :=
  rpow_hi 27 (by norm_num) (131/256) 131 256 (3106451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp289 : (1504869/8388608) ≤ (((28:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 28 (by norm_num) (33/64) 132 256 (1504869/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp290 : (((28:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3049175/16777216) :=
  rpow_hi 28 (by norm_num) (131/256) 131 256 (3049175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp291 : (2955769/16777216) ≤ (((29:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 29 (by norm_num) (33/64) 132 256 (2955769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp292 : (((29:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1497455/8388608) :=
  rpow_hi 29 (by norm_num) (131/256) 131 256 (1497455/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp293 : (1452275/8388608) ≤ (((30:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 30 (by norm_num) (33/64) 132 256 (1452275/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp294 : (((30:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1471701/8388608) :=
  rpow_hi 30 (by norm_num) (131/256) 131 256 (1471701/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp295 : (2855855/16777216) ≤ (((31:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 31 (by norm_num) (33/64) 132 256 (2855855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp296 : (((31:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2894427/16777216) :=
  rpow_hi 31 (by norm_num) (131/256) 131 256 (2894427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp297 : (702371/4194304) ≤ (((32:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 32 (by norm_num) (33/64) 132 256 (702371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp298 : (((32:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1423891/8388608) :=
  rpow_hi 32 (by norm_num) (131/256) 131 256 (1423891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp299 : (2765259/16777216) ≤ (((33:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 33 (by norm_num) (33/64) 132 256 (2765259/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp300 : (((33:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2803291/16777216) :=
  rpow_hi 33 (by norm_num) (131/256) 131 256 (2803291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt301 : ((-968181219/1000000000) ≤ Real.cos (869/256) ∧ Real.cos (869/256) ≤ (-9681812189/10000000000)) ∧ ((-156406331/625000000) ≤ Real.sin (869/256) ∧ Real.sin (869/256) ≤ (-500500259/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt302 : ((-932640979/1000000000) ≤ Real.cos (2839/1024) ∧ Real.cos (2839/1024) ≤ (-9326409789/10000000000)) ∧ ((3608057709/10000000000) ≤ Real.sin (2839/1024) ∧ Real.sin (2839/1024) ≤ (360805771/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt303 : ((546723987/625000000) ≤ Real.cos (259/512) ∧ Real.cos (259/512) ≤ (8747583793/10000000000)) ∧ ((2422796823/5000000000) ≤ Real.sin (259/512) ∧ Real.sin (259/512) ≤ (4845593647/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt304 : ((-221749957/250000000) ≤ Real.cos (7417/2048) ∧ Real.cos (7417/2048) ≤ (-8869998279/10000000000)) ∧ ((-18037881/39062500) ≤ Real.sin (7417/2048) ∧ Real.sin (7417/2048) ≤ (-923539507/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt305 : ((9932571707/10000000000) ≤ Real.cos (6315/1024) ∧ Real.cos (6315/1024) ≤ (2483142927/2500000000)) ∧ ((-579659227/5000000000) ≤ Real.sin (6315/1024) ∧ Real.sin (6315/1024) ≤ (-1159318453/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt306 : ((-3628317951/5000000000) ≤ Real.cos (1997/512) ∧ Real.cos (1997/512) ≤ (-7256635901/10000000000)) ∧ ((-6880496741/10000000000) ≤ Real.sin (1997/512) ∧ Real.sin (1997/512) ≤ (-344024837/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt307 : ((7396383913/10000000000) ≤ Real.cos (2839/512) ∧ Real.cos (2839/512) ≤ (3698191957/5000000000)) ∧ ((-6730044949/10000000000) ≤ Real.sin (2839/512) ∧ Real.sin (2839/512) ≤ (-1682511237/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt308 : ((1858076387/2500000000) ≤ Real.cos (1501/2048) ∧ Real.cos (1501/2048) ≤ (7432305549/10000000000)) ∧ ((334517691/500000000) ≤ Real.sin (1501/2048) ∧ Real.sin (1501/2048) ≤ (6690353821/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt309 : ((-4734192077/10000000000) ≤ Real.cos (4227/2048) ∧ Real.cos (4227/2048) ≤ (-1183548019/2500000000)) ∧ ((8808372459/10000000000) ≤ Real.sin (4227/2048) ∧ Real.sin (4227/2048) ≤ (440418623/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt310 : ((-4953003273/5000000000) ≤ Real.cos (6715/2048) ∧ Real.cos (6715/2048) ≤ (-1981201309/2000000000)) ∧ ((-1367857569/10000000000) ≤ Real.sin (6715/2048) ∧ Real.sin (6715/2048) ≤ (-42745549/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt311 : ((-3111405219/10000000000) ≤ Real.cos (9003/2048) ∧ Real.cos (9003/2048) ≤ (-1555702609/5000000000)) ∧ ((-380145567/400000000) ≤ Real.sin (9003/2048) ∧ Real.sin (9003/2048) ≤ (-4751819587/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt312 : ((1316173777/2000000000) ≤ Real.cos (5561/1024) ∧ Real.cos (5561/1024) ≤ (3290434443/5000000000)) ∧ ((-3764709973/5000000000) ≤ Real.sin (5561/1024) ∧ Real.sin (5561/1024) ≤ (-1505883989/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt313 : ((2484658877/2500000000) ≤ Real.cos (227/2048) ∧ Real.cos (227/2048) ≤ (9938635509/10000000000)) ∧ ((553065149/5000000000) ≤ Real.sin (227/2048) ∧ Real.sin (227/2048) ≤ (1106130299/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt314 : ((331244027/625000000) ≤ Real.cos (2073/2048) ∧ Real.cos (2073/2048) ≤ (5299904433/10000000000)) ∧ ((530002259/625000000) ≤ Real.sin (2073/2048) ∧ Real.sin (2073/2048) ≤ (1696007229/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt315 : ((-113461457/400000000) ≤ Real.cos (1903/1024) ∧ Real.cos (1903/1024) ≤ (-354567053/1250000000)) ∧ ((9589268017/10000000000) ≤ Real.sin (1903/1024) ∧ Real.sin (1903/1024) ≤ (4794634009/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt316 : ((-4423714163/5000000000) ≤ Real.cos (5441/2048) ∧ Real.cos (5441/2048) ≤ (-353897133/400000000)) ∧ ((4660795213/10000000000) ≤ Real.sin (5441/2048) ∧ Real.sin (5441/2048) ≤ (2330397607/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt317 : ((-9637633101/10000000000) ≤ Real.cos (6987/2048) ∧ Real.cos (6987/2048) ≤ (-96376331/100000000)) ∧ ((-166724279/625000000) ≤ Real.sin (6987/2048) ∧ Real.sin (6987/2048) ≤ (-2667588463/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt318 : ((-1104311347/2000000000) ≤ Real.cos (8453/2048) ∧ Real.cos (8453/2048) ≤ (-2760778367/5000000000)) ∧ ((-8337410343/10000000000) ≤ Real.sin (8453/2048) ∧ Real.sin (8453/2048) ≤ (-4168705171/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt319 : ((480282183/5000000000) ≤ Real.cos (1231/256) ∧ Real.cos (1231/256) ≤ (960564367/10000000000)) ∧ ((-9953758893/10000000000) ≤ Real.sin (1231/256) ∧ Real.sin (1231/256) ≤ (-2488439723/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt320 : ((1696963051/2500000000) ≤ Real.cos (11179/2048) ∧ Real.cos (11179/2048) ≤ (1357570441/2000000000)) ∧ ((-1835842151/2500000000) ≤ Real.sin (11179/2048) ∧ Real.sin (11179/2048) ≤ (-7343368603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt321 : ((979247093/1000000000) ≤ Real.cos (6225/1024) ∧ Real.cos (6225/1024) ≤ (9792470931/10000000000)) ∧ ((-126668753/625000000) ≤ Real.sin (6225/1024) ∧ Real.sin (6225/1024) ≤ (-2026700047/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt322 : ((9248570723/10000000000) ≤ Real.cos (799/2048) ∧ Real.cos (799/2048) ≤ (2312142681/2500000000)) ∧ ((3803148639/10000000000) ≤ Real.sin (799/2048) ∧ Real.sin (799/2048) ≤ (23769679/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt323 : ((5735519853/10000000000) ≤ Real.cos (983/1024) ∧ Real.cos (983/1024) ≤ (2867759927/5000000000)) ∧ ((1638338329/2000000000) ≤ Real.sin (983/1024) ∧ Real.sin (983/1024) ≤ (4095845823/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt324 : ((634294981/10000000000) ≤ Real.cos (3087/2048) ∧ Real.cos (3087/2048) ≤ (317147491/5000000000)) ∧ ((9979863219/10000000000) ≤ Real.sin (3087/2048) ∧ Real.sin (3087/2048) ≤ (498993161/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp325 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (129/256) 129 256 (1624335/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp326 : (((26:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3290285/16777216) :=
  rpow_hi 26 (by norm_num) (1/2) 128 256 (3290285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (114337/8192) ≤ t) (h4 : t ≤ (28591/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114337/8192) ≤ t ∧ t ≤ (28591/2048) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (39626184591787991859/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9908885519707402447/1024000000000000000) := imul_nn (39626184591787991859/4096000000000000000) (9908885519707402447/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3555425/1048576) (3558303/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6947/2048) (1439/1048576) (by norm_num) hx2
  have hc2r : (-484564739/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4842241/5000000) := cos_encl2 _ (6947/2048) (isub (-484564739/500000000) (-4842241/5000000) (imul_py (-1210986619/1250000000) (-2421970957/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-850457/2500000000) (850457/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1246075841/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-246555923/1000000000) := sin_encl2 _ (6947/2048) (iadd (-1246075841/5000000000) (-246555923/1000000000) (imul_py (-154928539/625000000) (-154928393/625000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-6647529/5000000000) (6647529/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-484564739/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4842241/5000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1246075841/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-246555923/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3426390937/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3414722457/5000000000) := imul_px (-3426390937/5000000000) (-3414722457/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-176221777/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1738699183/10000000000) := imul_px (-176221777/1000000000) (-1738699183/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1573609063/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1585277543/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-176221777/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1738699183/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (62806016624669565493/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31410423945335350409/2048000000000000000) := imul_nn (62806016624669565493/4096000000000000000) (31410423945335350409/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (362693/131072) (363195/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5671/2048) (251/131072) (by norm_num) hx3
  have hc3r : (-1165124183/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9307035673/10000000000) := cos_encl2 _ (5671/2048) (isub (-1165124183/1250000000) (-9307035673/10000000000) (imul_py (-2328505777/2500000000) (-9314006029/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-1742589/2500000000) (1742589/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3622071123/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3657750099/10000000000) := sin_encl2 _ (5671/2048) (iadd (3622071123/10000000000) (3657750099/10000000000) (imul_nn (3639907273/10000000000) (3639913949/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-356723/200000000) (356723/200000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1165124183/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9307035673/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3622071123/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3657750099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-672684957/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-668800953/1250000000) := imul_px (-672684957/1250000000) (-668800953/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (2082248057/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2111803621/10000000000) := imul_nn (2082248057/10000000000) (2111803621/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-223426153/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1089926269/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (320030287/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (186552219/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (79252369183629150423/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1981777103940211049/102400000000000000) := imul_nn (79252369183629150423/4096000000000000000) (1981777103940211049/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (130853/262144) (132059/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (1027/2048) (603/262144) (by norm_num) hx4
  have hc4r : (4378856283/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (274370343/312500000) := cos_encl2 _ (1027/2048) (isub (4378856283/5000000000) (274370343/312500000) (imul_nn (8768770171/10000000000) (8768793371/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-2211521/2000000000) (2211521/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2393461103/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4827275979/10000000000) := sin_encl2 _ (1027/2048) (iadd (2393461103/5000000000) (4827275979/10000000000) (imul_nn (4807092733/10000000000) (1201776363/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-20170527/10000000000) (20170527/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4378856283/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (274370343/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2393461103/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4827275979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (871041307/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (877985307/2000000000) := imul_nn (871041307/2000000000) (877985307/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (595133567/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (482727713/2000000000) := imul_nn (595133567/2500000000) (482727713/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (424189001/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2210073997/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (540112911/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2786743003/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (184018302593871015279/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4601543935442879909/204800000000000000) := imul_nn (184018302593871015279/8192000000000000000) (4601543935442879909/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1894513/524288) (1897359/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3703/1024) (1423/524288) (by norm_num) hx5
  have hc5r : (-8907075973/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-888223587/1000000000) := cos_encl2 _ (3703/1024) (isub (-8907075973/10000000000) (-888223587/1000000000) (imul_py (-8894672303/10000000000) (-444731977/500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-1240367/1000000000) (1240367/1000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-918826221/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4545831193/10000000000) := sin_encl2 _ (3703/1024) (iadd (-918826221/2000000000) (-4545831193/10000000000) (imul_py (-2284994783/5000000000) (-1142493183/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-24141539/10000000000) (24141539/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8907075973/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-888223587/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-918826221/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4545831193/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3983367017/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1973680249/5000000000) := imul_px (-3983367017/10000000000) (-1973680249/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2054558687/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2020215939/10000000000) := imul_px (-2054558687/10000000000) (-2020215939/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-465605503/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1737286501/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (161501467/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (95815883/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (204864402433021333777/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10245638996944953299/409600000000000000) := imul_nn (204864402433021333777/8192000000000000000) (10245638996944953299/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (201787/32768) (201989/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (6309/1024) (101/32768) (by norm_num) hx6
  have hc6r : (9921808551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9929361023/10000000000) := cos_encl2 _ (6309/1024) (isub (9921808551/10000000000) (9929361023/10000000000) (imul_nn (2481390303/2500000000) (4962804181/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-3752661/10000000000) (3752661/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1248090341/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-593448819/5000000000) := sin_encl2 _ (6309/1024) (iadd (-1248090341/10000000000) (-593448819/5000000000) (imul_py (-608748441/5000000000) (-1217491097/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-30593459/10000000000) (30593459/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9921808551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9929361023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1248090341/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-593448819/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (4022308657/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (810729199/2000000000) := imul_nn (4022308657/10000000000) (810729199/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-127382729/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-120292299/2500000000) := imul_px (-127382729/2500000000) (-120292299/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (431977329/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1158179747/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (17059369/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (71339467/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (222489528712430531723/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13908879267916482141/512000000000000000) := imul_nn (222489528712430531723/8192000000000000000) (13908879267916482141/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2124967/1048576) (2131801/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4157/2048) (3417/1048576) (by norm_num) hx7
  have hc7r : (-2229816253/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-880236067/2000000000) := cos_encl2 _ (4157/2048) (isub (-2229816253/5000000000) (-880236067/2000000000) (imul_py (-4430418183/10000000000) (-2215197329/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29214323/10000000000) (29214323/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4475262219/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4489723447/5000000000) := sin_encl2 _ (4157/2048) (iadd (4475262219/5000000000) (4489723447/5000000000) (imul_nn (1792992373/2000000000) (8965009467/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-14437427/10000000000) (14437427/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2229816253/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-880236067/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4475262219/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4489723447/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1685583287/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-825446261/5000000000) := imul_px (-1685583287/10000000000) (-825446261/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (839340401/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (848478299/2500000000) := imul_nn (839340401/2500000000) (848478299/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (237151679/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (166366743/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (873459139/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (459908883/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (237757107550940503637/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59453313118193665657/2048000000000000000) := imul_nn (237757107550940503637/8192000000000000000) (59453313118193665657/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4078863/1048576) (4086513/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3987/1024) (3825/1048576) (by norm_num) hx8
  have hc8r : (-7328417799/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-727853487/1000000000) := cos_encl2 _ (3987/1024) (isub (-7328417799/10000000000) (-727853487/1000000000) (imul_py (-7303500631/10000000000) (-3651726019/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-1557323/625000000) (1557323/625000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1714343049/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3402021633/5000000000) := sin_encl2 _ (3987/1024) (iadd (-1714343049/2500000000) (-3402021633/5000000000) (imul_py (-1366146091/2000000000) (-6830685007/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-26641741/10000000000) (26641741/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7328417799/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-727853487/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1714343049/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3402021633/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2590988009/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2552531571/10000000000) := imul_px (-2590988009/10000000000) (-2552531571/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2424448171/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-477226133/2000000000) := imul_px (-2424448171/10000000000) (-477226133/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-2116684651/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1887064599/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (213877677/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1293140399/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (62806016624696091677/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62820847890645340601/2048000000000000000) := imul_nn (62806016624696091677/2048000000000000000) (62820847890645340601/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (362693/65536) (363195/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (5671/1024) (251/65536) (by norm_num) hx9
  have hc9r : (45776141/62500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (737617411/1000000000) := cos_encl2 _ (5671/1024) (isub (45776141/62500000) (737617411/1000000000) (imul_nn (367507569/500000000) (735020529/1000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-1298441/500000000) (1298441/500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-680859949/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6752247831/10000000000) := sin_encl2 _ (5671/1024) (iadd (-680859949/1000000000) (-6752247831/10000000000) (imul_py (-3390224263/5000000000) (-1356079759/2000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-7037741/2500000000) (7037741/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (45776141/62500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (737617411/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-680859949/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6752247831/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (605132111/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (614681469/2500000000) := imul_nn (605132111/2500000000) (614681469/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-1134767123/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2231512909/10000000000) := imul_px (-1134767123/5000000000) (-2231512909/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (303843793/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (571661277/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1200145861/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-93837251/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (26327067177755321807/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32916605196909136179/1024000000000000000) := imul_nn (26327067177755321807/819200000000000000) (32916605196909136179/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (756655/1048576) (765009/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (743/1024) (4177/1048576) (by norm_num) hx10
  have hc10r : (7454614567/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7507540827/10000000000) := cos_encl2 _ (743/1024) (isub (7454614567/10000000000) (7507540827/10000000000) (imul_nn (3740524009/5000000000) (467569211/625000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-26433451/10000000000) (26433451/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6605885403/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6665540001/10000000000) := sin_encl2 _ (743/1024) (iadd (6605885403/10000000000) (6665540001/10000000000) (imul_nn (6635686377/10000000000) (6635739027/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-14900487/5000000000) (14900487/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7454614567/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7507540827/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6605885403/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6665540001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (36503861/156250000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2374093967/10000000000) := imul_nn (36503861/156250000) (2374093967/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (2070258697/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2107829803/10000000000) := imul_nn (2070258697/10000000000) (2107829803/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2640090897/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (736438811/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (217528209/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1169457293/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (137084075902920105629/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68558223744603728433/2048000000000000000) := imul_nn (137084075902920105629/4096000000000000000) (68558223744603728433/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2151209/1048576) (2159831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2105/1024) (4311/1048576) (by norm_num) hx11
  have hc11r : (-4697287533/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1156124991/2500000000) := cos_encl2 _ (2105/1024) (isub (-4697287533/10000000000) (-1156124991/2500000000) (imul_py (-932182689/2000000000) (-1165218513/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-4546761/1250000000) (4546761/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (88281289/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1108316051/1250000000) := sin_encl2 _ (2105/1024) (iadd (88281289/100000000) (1108316051/1250000000) (imul_nn (8847291267/10000000000) (8847366041/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-19162367/10000000000) (19162367/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4697287533/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1156124991/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (88281289/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1108316051/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1416286053/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-690669563/5000000000) := imul_px (-1416286053/10000000000) (-690669563/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1318481993/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (167084999/625000000) := imul_nn (1318481993/5000000000) (167084999/625000000) hp11 hs11 (by norm_num)
  have hS11 : (305951211/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (782208059/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1753538411/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3842817277/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (284116771616703422231/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (71045966024114239763/2048000000000000000) := imul_nn (284116771616703422231/8192000000000000000) (71045966024114239763/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (856239/262144) (858449/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (3349/1024) (1105/262144) (by norm_num) hx12
  have hc12r : (-1240304809/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2477878069/2500000000) := cos_encl2 _ (3349/1024) (isub (-1240304809/1250000000) (-2477878069/2500000000) (imul_py (-9917019427/10000000000) (-9916931321/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-1083809/2000000000) (1083809/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1327386417/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4975079/40000000) := sin_encl2 _ (3349/1024) (iadd (-1327386417/10000000000) (-4975079/40000000) (imul_py (-257116759/2000000000) (-321393093/2500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-20901311/5000000000) (20901311/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1240304809/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2477878069/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1327386417/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4975079/40000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-572872597/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1416783611/5000000000) := imul_px (-572872597/2000000000) (-1416783611/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-95795921/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-177788469/5000000000) := imul_px (-95795921/2500000000) (-177788469/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1640558141/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-9915243/78125000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1561946569/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3487240339/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (293268614683972507863/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7333446707920833613/204800000000000000) := imul_nn (293268614683972507863/8192000000000000000) (7333446707920833613/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (574549/131072) (575659/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (4493/1024) (555/131072) (by norm_num) hx13
  have hc13r : (-1615157699/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3150025503/10000000000) := cos_encl2 _ (4493/1024) (isub (-1615157699/5000000000) (-3150025503/10000000000) (imul_py (-3190184751/10000000000) (-63803123/200000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-40130647/10000000000) (40130647/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9490993209/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9463891757/10000000000) := sin_encl2 _ (4493/1024) (iadd (-9490993209/10000000000) (-9463891757/10000000000) (imul_py (-1895496993/2000000000) (-9477400001/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-3377061/2500000000) (3377061/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1615157699/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3150025503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9490993209/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9463891757/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-447964387/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-108118699/1250000000) := imul_px (-447964387/5000000000) (-108118699/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-263232931/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-519728447/2000000000) := imul_px (-263232931/1000000000) (-519728447/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-507297383/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-266762587/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (122890957/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (111074763/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (3771773723701406323/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9431661013881925229/256000000000000000) := imul_nn (3771773723701406323/102400000000000000) (9431661013881925229/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1420243/262144) (1422637/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11105/2048) (1197/262144) (by norm_num) hx14
  have hc14r : (6483445833/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1310554369/2000000000) := cos_encl2 _ (11105/2048) (isub (6483445833/10000000000) (1310554369/2000000000) (imul_nn (3259037431/5000000000) (203691963/312500000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-34629029/10000000000) (34629029/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-761354937/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1510788823/2000000000) := sin_encl2 _ (11105/2048) (iadd (-761354937/1000000000) (-1510788823/2000000000) (imul_py (-3791893137/5000000000) (-7583707211/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-3720387/1250000000) (3720387/1250000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6483445833/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1310554369/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-761354937/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1510788823/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (428750449/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (350260577/2000000000) := imul_nn (428750449/2500000000) (350260577/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2034807757/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-999085059/5000000000) := imul_px (-2034807757/10000000000) (-999085059/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-821485119/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-382797811/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1543243929/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-554786007/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (309630335843316022327/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (302444778514604869/8000000000000000) := imul_nn (309630335843316022327/8192000000000000000) (302444778514604869/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (51147/524288) (55861/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (209/2048) (2357/524288) (by norm_num) hx15
  have hc15r : (9943292979/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1244069153/1250000000) := cos_encl2 _ (209/2048) (isub (9943292979/10000000000) (1244069153/1250000000) (imul_nn (9947872837/10000000000) (4973986683/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-2289929/5000000000) (2289929/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (608753/6250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (66466233/625000000) := sin_encl2 _ (209/2048) (iadd (608753/6250000) (66466233/625000000) (imul_nn (254681779/2500000000) (254684353/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-11180579/2500000000) (11180579/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9943292979/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1244069153/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (608753/6250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (66466233/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2540330777/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (51394793/200000000) := imul_nn (2540330777/10000000000) (51394793/200000000) hp15 hc15 (by norm_num)
  have hi15 : (248840537/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (274584277/10000000000) := imul_nn (248840537/10000000000) (274584277/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (859422829/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2186941839/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-20225053/156250000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-834987737/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (158504738367311238877/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19817771039395791879/512000000000000000) := imul_nn (158504738367311238877/4096000000000000000) (19817771039395791879/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (130853/131072) (132059/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1027/1024) (603/131072) (by norm_num) hx16
  have hc16r : (5339505781/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (338570761/625000000) := cos_encl2 _ (1027/1024) (isub (5339505781/10000000000) (338570761/625000000) (imul_nn (134457263/250000000) (5378347437/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-38784739/10000000000) (38784739/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2101417611/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1691049221/2000000000) := sin_encl2 _ (1027/1024) (iadd (2101417611/2500000000) (1691049221/2000000000) (imul_nn (4215206833/5000000000) (8430502883/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-12371611/5000000000) (12371611/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5339505781/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (338570761/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2101417611/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1691049221/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1320496533/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (135428369/1000000000) := imul_nn (1320496533/10000000000) (135428369/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (2078780159/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (422762507/2000000000) := imul_nn (2078780159/10000000000) (422762507/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (3039342191/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3541225529/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (784376767/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (639412399/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (80985278529812023003/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (81004402719936860601/2048000000000000000) := imul_nn (80985278529812023003/2048000000000000000) (81004402719936860601/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1934009/1048576) (1943879/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3787/2048) (4935/1048576) (by norm_num) hx17
  have hc17r : (-2792705371/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-540433919/2000000000) := cos_encl2 _ (3787/2048) (isub (-2792705371/10000000000) (-540433919/2000000000) (imul_py (-1373726349/5000000000) (-686855567/2500000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-45252673/10000000000) (45252673/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9602133443/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9628101061/10000000000) := sin_encl2 _ (3787/2048) (iadd (9602133443/10000000000) (9628101061/10000000000) (imul_nn (9615064007/10000000000) (9615170497/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-3232641/2500000000) (3232641/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2792705371/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-540433919/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9602133443/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9628101061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-169332737/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-324079411/5000000000) := imul_px (-169332737/2500000000) (-324079411/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (287903261/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (291894863/1250000000) := imul_nn (287903261/1250000000) (291894863/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (2362011243/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2893066707/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (617520571/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1806991851/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (41309554460308278311/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4131930946501742123/102400000000000000) := imul_nn (41309554460308278311/1024000000000000000) (4131930946501742123/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1385253/524288) (1390299/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5421/2048) (2523/524288) (by norm_num) hx18
  have hc18r : (-8824335169/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8778546111/10000000000) := cos_encl2 _ (5421/2048) (isub (-8824335169/10000000000) (-8778546111/10000000000) (imul_py (-2200372899/2500000000) (-2200347421/2500000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-22843573/10000000000) (22843573/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1176140601/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2394663581/5000000000) := sin_encl2 _ (5421/2048) (iadd (1176140601/2500000000) (2394663581/5000000000) (imul_nn (47469173/100000000) (2373486133/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-2647181/625000000) (2647181/625000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8824335169/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8778546111/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1176140601/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2394663581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1039958469/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2045891873/10000000000) := imul_px (-1039958469/5000000000) (-2045891873/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (137053247/1250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (225771177/2000000000) := imul_nn (137053247/1250000000) (225771177/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (56418861/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (423587417/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4184028831/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4742839587/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (336658319560845659163/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10523056856671662947/256000000000000000) := imul_nn (336658319560845659163/8192000000000000000) (10523056856671662947/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (890469/262144) (893083/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6967/2048) (1307/262144) (by norm_num) hx19
  have hc19r : (-967605401/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1930054697/2000000000) := cos_encl2 _ (6967/2048) (isub (-967605401/1000000000) (-1930054697/2000000000) (imul_py (-9663223801/10000000000) (-4831551847/5000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-12830209/10000000000) (12830209/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1310762121/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-39455223/156250000) := sin_encl2 _ (6967/2048) (iadd (-1310762121/5000000000) (-39455223/156250000) (imul_py (-10293381/40000000) (-160832079/625000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-3011187/625000000) (3011187/625000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-967605401/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1930054697/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1310762121/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-39455223/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2219840577/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-437721037/2000000000) := imul_px (-2219840577/10000000000) (-437721037/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-601419327/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-286340173/5000000000) := imul_px (-601419327/10000000000) (-286340173/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-60554571/312500000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1341430351/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (111956547/312500000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4170159241/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (342523040961234963513/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85650981433207774217/2048000000000000000) := imul_nn (342523040961234963513/8192000000000000000) (85650981433207774217/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4312465/1048576) (4322927/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8433/2048) (5231/1048576) (by norm_num) hx20
  have hc20r : (-1128806759/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5561320843/10000000000) := cos_encl2 _ (8433/2048) (isub (-1128806759/2000000000) (-5561320843/10000000000) (imul_py (-2801356089/5000000000) (-280132123/500000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-41321617/10000000000) (41321617/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8311042277/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2063759759/2500000000) := sin_encl2 _ (8433/2048) (iadd (-8311042277/10000000000) (-2063759759/2500000000) (imul_py (-258846631/312500000) (-8282989121/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-5590017/2000000000) (5590017/2000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1128806759/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5561320843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8311042277/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2063759759/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-25240903/200000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-307270291/2500000000) := imul_px (-25240903/200000000) (-307270291/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-929203383/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-114025441/625000000) := imul_px (-929203383/5000000000) (-114025441/625000000) hp20 hs20 (by norm_num)
  have hS20 : (-1599895711/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-514102303/2000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (862101369/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (469150437/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (348101561961875310097/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (544037131356100207/12800000000000000) := imul_nn (348101561961875310097/8192000000000000000) (544037131356100207/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5026611/1048576) (5037261/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (2457/512) (5325/1048576) (by norm_num) hx21
  have hc21r : (406355371/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (91390899/1000000000) := cos_encl2 _ (2457/512) (isub (406355371/5000000000) (91390899/1000000000) (imul_nn (863304299/10000000000) (863315433/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-50593557/10000000000) (50593557/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-622940551/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9958151971/10000000000) := sin_encl2 _ (2457/512) (iadd (-622940551/625000000) (-9958151971/10000000000) (imul_py (-9962664627/10000000000) (-62265851/62500000) pt57.2 hd21.1 (by norm_num)) (imul_px (-4384189/10000000000) (4384189/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (406355371/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (91390899/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-622940551/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9958151971/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (35050251/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (199431419/10000000000) := imul_nn (35050251/2000000000) (199431419/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-135936859/625000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1342097/6250000) := imul_px (-135936859/625000000) (-1342097/6250000) hp21 hs21 (by norm_num)
  have hS21 : (-3024540167/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-74096253/312500000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-225393503/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (39679397/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (353420520989521956701/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (88375994783993258883/2048000000000000000) := imul_nn (353420520989521956701/8192000000000000000) (88375994783993258883/2048000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2853719/524288) (2859177/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5579/1024) (2729/524288) (by norm_num) hx22
  have hc22r : (6673523897/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6750782109/10000000000) := cos_encl2 _ (5579/1024) (isub (6673523897/10000000000) (6750782109/10000000000) (imul_nn (3356053769/5000000000) (1678049617/2500000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-38583641/10000000000) (38583641/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-930940171/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-737754489/1000000000) := sin_encl2 _ (5579/1024) (iadd (-930940171/1250000000) (-737754489/1000000000) (imul_py (-3706291669/5000000000) (-185312073/250000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-3493803/1000000000) (3493803/1000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6673523897/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6750782109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-930940171/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-737754489/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (281144619/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (7196363/50000000) := imul_nn (281144619/2000000000) (7196363/50000000) hp22 hc22 (by norm_num)
  have hi22 : (-793909007/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-310803869/2000000000) := imul_px (-793909007/5000000000) (-310803869/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-101176067/625000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-116475937/1250000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-101930251/500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-33890559/250000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (179251501083291644711/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (89646915127655973777/2048000000000000000) := imul_nn (179251501083291644711/4096000000000000000) (89646915127655973777/2048000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1589499/262144) (1592325/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12429/2048) (1413/262144) (by norm_num) hx23
  have hc23r : (1219946007/1250000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1956527961/2000000000) := cos_encl2 _ (12429/2048) (isub (1219946007/1250000000) (1956527961/2000000000) (imul_nn (9771032957/10000000000) (1221396863/1250000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-11464901/10000000000) (11464901/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2179671089/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-414860731/2000000000) := sin_encl2 _ (12429/2048) (iadd (-2179671089/10000000000) (-414860731/2000000000) (imul_py (-1063501411/5000000000) (-1063485961/5000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-52668267/10000000000) (52668267/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (1219946007/1250000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (1956527961/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2179671089/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-414860731/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (2010236299/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (407964589/2000000000) := imul_nn (2010236299/10000000000) (407964589/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-454493183/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-85451333/2000000000) := imul_px (-454493183/10000000000) (-85451333/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (391419227/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1108015449/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2493098203/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-71315161/400000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (363369140800385053337/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (90863737063503770213/2048000000000000000) := imul_nn (363369140800385053337/8192000000000000000) (90863737063503770213/2048000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (196093/524288) (201731/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (777/2048) (2819/524288) (by norm_num) hx24
  have hc24r : (9268842713/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (290900123/312500000) := cos_encl2 _ (777/2048) (isub (9268842713/10000000000) (290900123/312500000) (imul_nn (2322189047/2500000000) (9288890461/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-796539/400000000) (796539/400000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (3653583051/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1876762947/5000000000) := sin_encl2 _ (777/2048) (iadd (3653583051/10000000000) (1876762947/5000000000) (imul_nn (462940963/1250000000) (3703581241/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-49944653/10000000000) (49944653/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9268842713/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (290900123/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (3653583051/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1876762947/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1868650763/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (950076413/5000000000) := imul_nn (1868650763/10000000000) (950076413/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (184145717/2500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (766185741/10000000000) := imul_nn (184145717/2500000000) (766185741/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (226006999/1000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (120326731/400000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-351303067/2000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-254173321/2500000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (46004575648480931159/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (92030878708832409509/2048000000000000000) := imul_nn (46004575648480931159/1024000000000000000) (92030878708832409509/2048000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (989617/1048576) (1001039/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (243/256) (5711/1048576) (by norm_num) hx25
  have hc25r : (5778820183/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5867461303/10000000000) := cos_encl2 _ (243/256) (isub (5778820183/10000000000) (5867461303/10000000000) (imul_nn (2911548779/5000000000) (727897991/1250000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-354219/80000000) (354219/80000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8097772001/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1632264751/2000000000) := sin_encl2 _ (243/256) (iadd (8097772001/10000000000) (1632264751/2000000000) (imul_nn (8129487589/10000000000) (8129608167/10000000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-7928897/2500000000) (7928897/2500000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (5778820183/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5867461303/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8097772001/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (1632264751/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (1141321753/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (29337331/250000000) := imul_nn (1141321753/10000000000) (29337331/250000000) hp25 hc25 (by norm_num)
  have hi25 : (31986333/200000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (816133057/5000000000) := imul_nn (31986333/200000000) (816133057/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (3401391743/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (836332303/2000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-31439737/2000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (61557283/1000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have e1 := imul_py (-1045415379/5000000000) (-337481837/2000000000) hM hS25 (by norm_num)
  have e2 := imul_px (-109728213/500000000) (4296836617/5000000000) hT hI25 (by norm_num)
  have e3 := icmul (1141321753/400000000) (29337331/10000000) (((25:ℕ)):ℝ) (by positivity) hr25 (by norm_num)
  have hPR : (24247648807/10000000000) ≤ PRe 25 σ t ∧ PRe 25 σ t ≤ (36243595049/10000000000) := iadd (24247648807/10000000000) (36243595049/10000000000) (iadd (-2142697509/5000000000) (6906264049/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (47473746059/10000000000) (58377873231/10000000000) hT hS25 (by norm_num)
  have f2 := imul_nx (-61557283/2000000000) (78599343/10000000000) hM hI25 (by norm_num)
  have f3 := icmul (31986333/8000000) (816133057/200000000) (((25:ℕ)):ℝ) (by positivity) hi25 (by norm_num)
  have hPI : (3294246933/5000000000) ≤ PIm 25 σ t ∧ PIm 25 σ t ≤ (4675685849/2500000000) := isub (3294246933/5000000000) (4675685849/2500000000) (isub (11848786679/2500000000) (29342829823/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (129/256) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-29337331/500000000) (-141550647/2500000000) hM hr25 (by norm_num)
  have u2 := imul_nn (22321907691/10000000000) (5696792049/2500000000) hT hi25 (by norm_num)
  have hY := iadd (21735161071/10000000000) (2777620701/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (7964801347/5000000000) (8191246393/5000000000) hT hr25 (by norm_num)
  have v2 := imul_py (-816133057/10000000000) (-396705497/5000000000) hM hi25 (by norm_num)
  have hYI := isub (2090376711/1250000000) (17198625843/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-129/512) (-127/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1951460955143/10000000000) (-1950501756817/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (4260391/39062500) hT h2s (by norm_num)
  have g1 := imul_py (-229002623899/10000000000) (-222615008431/10000000000) hw hr25 (by norm_num)
  have g2 := imul_nn (0) (11126547/625000000) hwi hi25 (by norm_num)
  have hZ := iadd (-229002623899/10000000000) (-222436983679/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (5119529/400000000) hwi hr25 (by norm_num)
  have g4 := imul_py (-79632589747/2500000000) (-311946993553/10000000000) hw hi25 (by norm_num)
  have hZI := isub (311946993553/10000000000) (318658347213/10000000000) g3 g4 (by norm_num)
  have hPR2 : (12373823923/10000000000) ≤ PRe2 25 σ t ∧ PRe2 25 σ t ≤ (12317278951/5000000000) := PRe2_encl 25 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-194199149/2000000000) ≤ PIm2 25 σ t ∧ PIm2 25 σ t ≤ (11403431043/10000000000) := PIm2_encl 25 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (12373823923/10000000000)^2 ≤ PRe2 25 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 25 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 25 σ t (1/2) (129/256) (28591/2048) (1677723/8388608) (12373823923/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp25.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (57155/4096) ≤ t) (h4 : t ≤ (114337/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57155/4096) ≤ t ∧ t ≤ (114337/8192) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp73 rp74 h1 h2
  have hx2r : (3961682710485044517/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39626184591892038529/4096000000000000000) := imul_nn (3961682710485044517/409600000000000000) (39626184591892038529/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3553509/1048576) (3556123/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6943/2048) (1307/1048576) (by norm_num) hx2
  have hc2r : (-4847891087/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9689642271/10000000000) := cos_encl2 _ (6943/2048) (isub (-4847891087/5000000000) (-9689642271/10000000000) (imul_py (-2423178997/2500000000) (-9692708457/10000000000) pt72.1 hd2.1 (by norm_num)) (imul_nx (-1533093/5000000000) (1533093/5000000000) pt72.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2472011751/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2447846821/10000000000) := sin_encl2 _ (6943/2048) (iadd (-2472011751/10000000000) (-2447846821/10000000000) (imul_py (-1229965121/5000000000) (-245992833/1000000000) pt72.2 hd2.1 (by norm_num)) (imul_nx (-12081509/10000000000) (12081509/10000000000) pt72.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4847891087/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9689642271/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2472011751/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2447846821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6837416627/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3407303791/5000000000) := imul_px (-6837416627/10000000000) (-3407303791/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-435812551/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1721540903/10000000000) := imul_px (-435812551/2500000000) (-1721540903/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3162583373/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1592696209/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-435812551/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1721540903/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp76 rp77 h1 h2
  have hx3r : (6279118535877255859/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125612033249547338663/8192000000000000000) := imul_nn (6279118535877255859/409600000000000000) (125612033249547338663/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2897363/1048576) (2901549/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5663/2048) (2093/1048576) (by norm_num) hx3
  have hc3r : (-2326767913/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9292377161/10000000000) := cos_encl2 _ (5663/2048) (isub (-2326767913/2500000000) (-9292377161/10000000000) (imul_py (-929973367/1000000000) (-9299715143/10000000000) pt75.1 hd3.1 (by norm_num)) (imul_px (-3668991/5000000000) (3668991/5000000000) pt75.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (182884951/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3694831633/10000000000) := sin_encl2 _ (5663/2048) (iadd (182884951/500000000) (3694831633/10000000000) (imul_nn (114883177/312500000) (3676268989/10000000000) pt75.2 hd3.1 (by norm_num)) (imul_nx (-4640661/2500000000) (4640661/2500000000) pt75.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2326767913/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9292377161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (182884951/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3694831633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2675215541/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2659552717/5000000000) := imul_px (-2675215541/5000000000) (-2659552717/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2093725469/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2124077557/10000000000) := imul_nn (2093725469/10000000000) (2124077557/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2187847709/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-266714127/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (70095053/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (201268327/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp79 rp80 h1 h2
  have hx4r : (7923365420975404449/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7925236918373331143/409600000000000000) := imul_nn (7923365420975404449/409600000000000000) (7925236918373331143/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (518621/1048576) (523811/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (509/1024) (2595/1048576) (by norm_num) hx4
  have hc4r : (8778005617/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8801634681/10000000000) := cos_encl2 _ (509/1024) (isub (8778005617/10000000000) (8801634681/10000000000) (imul_nn (878980669/1000000000) (1098729201/1250000000) pt78.1 hd4.1 (by norm_num)) (imul_px (-11801073/10000000000) (11801073/10000000000) pt78.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (474675687/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (479027737/1000000000) := sin_encl2 _ (509/1024) (iadd (474675687/1000000000) (479027737/1000000000) (imul_nn (2384254909/5000000000) (2384262211/5000000000) pt78.2 hd4.1 (by norm_num)) (imul_px (-5438237/2500000000) (5438237/2500000000) pt78.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8778005617/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8801634681/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (474675687/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (479027737/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1085430867/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4377051607/10000000000) := imul_nn (1085430867/2500000000) (4377051607/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (117390593/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1191102109/5000000000) := imul_nn (117390593/500000000) (1191102109/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2153875759/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2243338591/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (21586297/80000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (348092609/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp82 rp83 h1 h2
  have hx5r : (18397484777023531977/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18401830259407945163/819200000000000000) := imul_nn (18397484777023531977/819200000000000000) (18401830259407945163/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3783325/1048576) (3789155/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7395/2048) (2915/1048576) (by norm_num) hx5
  have hc5r : (-8931661127/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8906483863/10000000000) := cos_encl2 _ (7395/2048) (isub (-8931661127/10000000000) (-8906483863/10000000000) (imul_py (-139360777/156250000) (-4459527631/5000000000) pt81.1 hd5.1 (by norm_num)) (imul_nx (-12571399/10000000000) (12571399/10000000000) pt81.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4546944477/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1124334391/2500000000) := sin_encl2 _ (7395/2048) (iadd (-4546944477/10000000000) (-1124334391/2500000000) (imul_py (-2261074879/5000000000) (-4522132283/10000000000) pt81.2 hd5.1 (by norm_num)) (imul_nx (-24794719/10000000000) (24794719/10000000000) pt81.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8931661127/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8906483863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4546944477/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1124334391/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3969328273/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-786666141/2000000000) := imul_px (-3969328273/10000000000) (-786666141/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-40414241/200000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1986139109/10000000000) := imul_px (-40414241/200000000) (-1986139109/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-907726257/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-844996057/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (27103003/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (798601763/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp85 rp86 h1 h2
  have hx6r : (20481602492735220151/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (40972880486645976893/1638400000000000000) := imul_nn (20481602492735220151/819200000000000000) (40972880486645976893/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (403193/65536) (403591/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (6303/1024) (199/65536) (by norm_num) hx6
  have hc6r : (9914385061/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2480544427/2500000000) := cos_encl2 _ (6303/1024) (isub (9914385061/10000000000) (2480544427/2500000000) (imul_nn (9918258521/10000000000) (1239788031/1250000000) pt84.1 hd6.1 (by norm_num)) (imul_nx (-193673/500000000) (193673/500000000) pt84.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1305750433/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1245510707/10000000000) := sin_encl2 _ (6303/1024) (iadd (-1305750433/10000000000) (-1245510707/10000000000) (imul_py (-1275633511/10000000000) (-1275627629/10000000000) pt84.2 hd6.1 (by norm_num)) (imul_px (-15058461/5000000000) (15058461/5000000000) pt84.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9914385061/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2480544427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1305750433/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1245510707/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (997816499/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (502807659/1250000000) := imul_nn (997816499/2500000000) (502807659/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-264676299/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-100281853/2000000000) := imul_px (-264676299/5000000000) (-100281853/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (1087906741/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1166234579/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (148222477/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (148596249/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp88 rp89 h1 h2
  have hx7r : (22243698913840606349/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55622382178159799187/2048000000000000000) := imul_nn (22243698913840606349/819200000000000000) (55622382178159799187/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1059171/524288) (1062557/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (259/128) (1693/524288) (by norm_num) hx7
  have hc7r : (-4402462021/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1086090049/2500000000) := cos_encl2 _ (259/128) (isub (-4402462021/10000000000) (-1086090049/2500000000) (imul_py (-437342251/1000000000) (-4373399707/10000000000) pt87.1 hd7.1 (by norm_num)) (imul_px (-29039511/10000000000) (29039511/10000000000) pt87.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8978782151/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9007073837/10000000000) := sin_encl2 _ (259/128) (iadd (8978782151/10000000000) (9007073837/10000000000) (imul_nn (179858091/200000000) (4496475719/5000000000) pt87.2 hd7.1 (by norm_num)) (imul_nx (-14122399/10000000000) (14122399/10000000000) pt87.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4402462021/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1086090049/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8978782151/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9007073837/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1651374599/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-808619721/5000000000) := imul_px (-1651374599/10000000000) (-808619721/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (835614451/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1689288047/5000000000) := imul_nn (835614451/2500000000) (1689288047/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (524438883/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (178807429/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3490680281/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (229735537/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp91 rp92 h1 h2
  have hx8r : (23770096262931517331/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (237757107551149282999/8192000000000000000) := imul_nn (23770096262931517331/819200000000000000) (237757107551149282999/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2035857/524288) (2039663/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (995/256) (1903/524288) (by norm_num) hx8
  have hc8r : (-737463567/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-457835253/625000000) := cos_encl2 _ (995/256) (isub (-737463567/1000000000) (-457835253/625000000) (imul_py (-1837506017/2500000000) (-146999513/200000000) pt90.1 hd8.1 (by norm_num)) (imul_nx (-12305801/5000000000) (12305801/5000000000) pt90.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-170183081/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3376961017/5000000000) := sin_encl2 _ (995/256) (iadd (-170183081/250000000) (-3376961017/5000000000) (imul_py (-6780644971/10000000000) (-6780600303/10000000000) pt90.2 hd8.1 (by norm_num)) (imul_nx (-26678269/10000000000) (26678269/10000000000) pt90.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-737463567/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-457835253/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-170183081/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3376961017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-646558913/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-254817129/1000000000) := imul_px (-646558913/2500000000) (-254817129/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2387282959/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-11746959/50000000) := imul_px (-2387282959/10000000000) (-11746959/50000000) hp8 hs8 (by norm_num)
  have hS8 : (-2061796769/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-916470787/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (551698661/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (165797099/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp94 rp95 h1 h2
  have hx9r : (6279118535879907851/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251224066498993260407/8192000000000000000) := imul_nn (6279118535879907851/204800000000000000) (251224066498993260407/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2897747/524288) (2901677/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11327/2048) (1965/524288) (by norm_num) hx9
  have hc9r : (3637341011/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3662980449/5000000000) := cos_encl2 _ (11327/2048) (isub (3637341011/5000000000) (3662980449/5000000000) (imul_nn (3650147911/5000000000) (3650173549/5000000000) pt93.1 hd9.1 (by norm_num)) (imul_nx (-128069/50000000) (128069/50000000) pt93.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1372292391/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3403345713/5000000000) := sin_encl2 _ (11327/2048) (iadd (-1372292391/2000000000) (-3403345713/5000000000) (imul_py (-6834100691/10000000000) (-683405269/1000000000) pt93.2 hd9.1 (by norm_num)) (imul_px (-1710079/625000000) (1710079/625000000) pt93.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3637341011/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3662980449/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1372292391/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3403345713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (59590573/250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2421118341/10000000000) := imul_nn (59590573/250000000) (2421118341/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-90704341/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1115140541/5000000000) := imul_px (-90704341/400000000) (-1115140541/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (321826151/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (588176767/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1164211203/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-90390429/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp97 rp98 h1 h2
  have hx10r : (2632085019800424041/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131635335888881113053/4096000000000000000) := imul_nn (2632085019800424041/81920000000000000) (131635335888881113053/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (748613/1048576) (756667/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (735/1024) (4027/1048576) (by norm_num) hx10
  have hc10r : (3753702869/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3778989611/5000000000) := cos_encl2 _ (735/1024) (isub (3753702869/5000000000) (3778989611/5000000000) (imul_nn (58848943/78125000) (58849377/78125000) pt96.1 hd10.1 (by norm_num)) (imul_px (-12629483/5000000000) (12629483/5000000000) pt96.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1637028363/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3303009987/5000000000) := sin_encl2 _ (735/1024) (iadd (1637028363/2500000000) (3303009987/5000000000) (imul_nn (6577042461/10000000000) (1315418193/2000000000) pt96.2 hd10.1 (by norm_num)) (imul_px (-28929009/10000000000) (28929009/10000000000) pt96.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3753702869/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3778989611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1637028363/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3303009987/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2331724021/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2368643437/10000000000) := imul_nn (2331724021/10000000000) (2368643437/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1016888787/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2070302841/10000000000) := imul_nn (1016888787/5000000000) (2070302841/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (663387543/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (739205051/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (869566371/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1166398551/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp100 rp101 h1 h2
  have hx11r : (13705170431673734027/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274168151806049333631/8192000000000000000) := imul_nn (13705170431673734027/409600000000000000) (274168151806049333631/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (267889/131072) (268943/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (2097/1024) (527/131072) (by norm_num) hx11
  have hc11r : (-4627369707/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4555896901/10000000000) := cos_encl2 _ (2097/1024) (isub (-4627369707/10000000000) (-4555896901/10000000000) (imul_py (-2295825931/5000000000) (-2295807373/5000000000) pt99.1 hd11.1 (by norm_num)) (imul_px (-7143569/2000000000) (7143569/2000000000) pt99.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4432487819/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8901970671/10000000000) := sin_encl2 _ (2097/1024) (iadd (4432487819/5000000000) (8901970671/10000000000) (imul_nn (8883437251/10000000000) (4441754529/5000000000) pt99.2 hd11.1 (by norm_num)) (imul_nx (-18461613/10000000000) (18461613/10000000000) pt99.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4627369707/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4555896901/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4432487819/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8901970671/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1382197699/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-269631979/2000000000) := imul_px (-1382197699/10000000000) (-269631979/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (2623282503/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2659023193/10000000000) := imul_nn (2623282503/10000000000) (2659023193/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1271352473/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1608660309/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1746424437/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (239088859/625000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp103 rp104 h1 h2
  have hx12r : (28404967913715917153/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284116771616912658941/8192000000000000000) := imul_nn (28404967913715917153/819200000000000000) (284116771616912658941/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (213523/65536) (214061/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (6681/2048) (269/65536) (by norm_num) hx12
  have hc12r : (-124153597/125000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9922326611/10000000000) := cos_encl2 _ (6681/2048) (isub (-124153597/125000000) (-9922326611/10000000000) (imul_py (-9927349/10000000) (-9927265371/10000000000) pt102.1 hd12.1 (by norm_num)) (imul_nx (-123469/250000000) (123469/250000000) pt102.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1243969381/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-581231683/5000000000) := sin_encl2 _ (6681/2048) (iadd (-1243969381/10000000000) (-581231683/5000000000) (imul_py (-601610721/5000000000) (-240642261/2000000000) pt102.2 hd12.1 (by norm_num)) (imul_nx (-40747939/10000000000) (40747939/10000000000) pt102.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-124153597/125000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9922326611/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1243969381/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-581231683/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2839509613/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2809257373/10000000000) := imul_px (-2839509613/10000000000) (-2809257373/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-177817191/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-164561141/5000000000) := imul_px (-177817191/5000000000) (-164561141/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-78407857/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-150074633/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (784303623/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1748149731/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp106 rp107 h1 h2
  have hx13r : (29319936105132107169/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29326861468418185891/819200000000000000) := imul_nn (29319936105132107169/819200000000000000) (29326861468418185891/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4587527/1048576) (4596729/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8969/2048) (4601/1048576) (by norm_num) hx13
  have hc13r : (-82755317/250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3227244793/10000000000) := cos_encl2 _ (8969/2048) (isub (-82755317/250000000) (-3227244793/10000000000) (imul_py (-3268744471/10000000000) (-1634356501/5000000000) pt105.1 hd13.1 (by norm_num)) (imul_nx (-41468209/10000000000) (41468209/10000000000) pt105.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9465020511/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9436243973/10000000000) := sin_encl2 _ (8969/2048) (iadd (-9465020511/10000000000) (-9436243973/10000000000) (imul_py (-2362669433/2500000000) (-73832709/78125000) pt105.2 hd13.1 (by norm_num)) (imul_nx (-14342779/10000000000) (14342779/10000000000) pt105.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-82755317/250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3227244793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9465020511/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9436243973/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-908935567/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-877318577/10000000000) := imul_px (-908935567/10000000000) (-877318577/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-649738749/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-320652471/1250000000) := imul_px (-649738749/2500000000) (-320652471/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-2477092707/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2077915641/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (67282437/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (465539847/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp109 rp110 h1 h2
  have hx14r : (377088304185266149/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37717737237040246403/1024000000000000000) := imul_nn (377088304185266149/10240000000000000) (37717737237040246403/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1417963/262144) (1420309/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11087/2048) (1173/262144) (by norm_num) hx14
  have hc14r : (6416983219/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6485427293/10000000000) := cos_encl2 _ (11087/2048) (isub (6416983219/10000000000) (6485427293/10000000000) (imul_nn (6451172963/10000000000) (6451237549/10000000000) pt108.1 hd14.1 (by norm_num)) (imul_nx (-2136859/625000000) (2136859/625000000) pt108.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7669647953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-951479691/1250000000) := sin_encl2 _ (11087/2048) (iadd (-7669647953/10000000000) (-951479691/1250000000) (imul_py (-1910195247/2500000000) (-7640704493/10000000000) pt108.2 hd14.1 (by norm_num)) (imul_px (-5773393/2000000000) (5773393/2000000000) pt108.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6416983219/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6485427293/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7669647953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-951479691/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (168001243/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (857763933/5000000000) := imul_nn (168001243/1000000000) (857763933/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-507194599/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-398566779/2000000000) := imul_px (-507194599/2500000000) (-398566779/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-797080277/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-14495511/400000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-14905189/100000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1061754201/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp112 rp113 h1 h2
  have hx15r : (30955721848788628801/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1209493499388771883/32000000000000000) := imul_nn (30955721848788628801/819200000000000000) (1209493499388771883/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (92935/1048576) (102649/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (191/2048) (4857/1048576) (by norm_num) hx15
  have hc15r : (497606117/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1245107049/1250000000) := cos_encl2 _ (191/2048) (isub (497606117/500000000) (1245107049/1250000000) (imul_nn (248910899/250000000) (2489135693/2500000000) pt111.1 hd15.1 (by norm_num)) (imul_px (-215681/500000000) (215681/500000000) pt111.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (885137171/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (977384499/10000000000) := sin_encl2 _ (191/2048) (iadd (885137171/10000000000) (977384499/10000000000) (imul_nn (931255839/10000000000) (931265831/10000000000) pt111.2 hd15.1 (by norm_num)) (imul_px (-11529667/2500000000) (11529667/2500000000) pt111.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (497606117/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1245107049/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (885137171/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (977384499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (628957937/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (31810261/125000000) := imul_nn (628957937/2500000000) (31810261/125000000) hp15 hc15 (by norm_num)
  have hi15 : (44751383/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (249704281/10000000000) := imul_nn (44751383/2000000000) (249704281/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1718751471/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (436486621/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-253352397/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-317207/3906250) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp115 rp116 h1 h2
  have hx16r : (15846730841956101451/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79252369183708042953/2048000000000000000) := imul_nn (15846730841956101451/409600000000000000) (79252369183708042953/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (518501/524288) (523419/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2035/2048) (2459/524288) (by norm_num) hx16
  have hc16r : (1354240687/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5495632307/10000000000) := cos_encl2 _ (2035/2048) (isub (1354240687/2500000000) (5495632307/10000000000) (imul_nn (4262709/7812500) (1091265507/2000000000) pt114.1 hd16.1 (by norm_num)) (imul_px (-9826193/2500000000) (9826193/2500000000) pt114.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (417728037/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8405835127/10000000000) := sin_encl2 _ (2035/2048) (iadd (417728037/500000000) (8405835127/10000000000) (imul_nn (4190075923/5000000000) (8380244021/10000000000) pt114.2 hd16.1 (by norm_num)) (imul_px (-12795553/5000000000) (12795553/5000000000) pt114.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1354240687/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5495632307/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (417728037/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8405835127/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (53008849/400000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (169888667/1250000000) := imul_nn (53008849/400000000) (169888667/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (2043883581/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2078823393/10000000000) := imul_nn (2043883581/10000000000) (2078823393/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (380496587/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3541542441/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (194280399/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1266773473/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp118 rp119 h1 h2
  have hx17r : (8096615433973964989/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (323941114119457900407/8192000000000000000) := imul_nn (8096615433973964989/204800000000000000) (323941114119457900407/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (962141/524288) (967075/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (471/256) (2467/524288) (by norm_num) hx17
  have hc17r : (-2703493993/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2612741581/10000000000) := cos_encl2 _ (471/256) (isub (-2703493993/10000000000) (-2612741581/10000000000) (imul_py (-2658132501/10000000000) (-2658103073/10000000000) pt117.1 hd17.1 (by norm_num)) (imul_px (-11340373/2500000000) (11340373/2500000000) pt117.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1925526207/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9652753067/10000000000) := sin_encl2 _ (471/256) (iadd (1925526207/2000000000) (9652753067/10000000000) (imul_nn (9640138689/10000000000) (9640245413/10000000000) pt117.2 hd17.1 (by norm_num)) (imul_nx (-6253827/5000000000) (6253827/5000000000) pt117.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2703493993/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2612741581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1925526207/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9652753067/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-648477307/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-309905207/5000000000) := imul_px (-648477307/10000000000) (-309905207/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (2283925063/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (144710681/625000000) := imul_nn (2283925063/10000000000) (144710681/625000000) hp17 hs17 (by norm_num)
  have hS17 : (2395495389/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2921732027/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (3061046659/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3582144369/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp121 rp122 h1 h2
  have hx18r : (4129979945562538193/102400000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16523821784133807461/409600000000000000) := imul_nn (4129979945562538193/102400000000000000) (16523821784133807461/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1380303/524288) (1385521/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (2701/1024) (2609/524288) (by norm_num) hx18
  have hc18r : (-878110171/1000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-43664691/50000000) := cos_encl2 _ (2701/1024) (isub (-878110171/1000000000) (-43664691/50000000) (imul_py (-8757074169/10000000000) (-8756965741/10000000000) pt120.1 hd18.1 (by norm_num)) (imul_px (-24027541/10000000000) (24027541/10000000000) pt120.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4784783901/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (304499929/625000000) := sin_encl2 _ (2701/1024) (iadd (4784783901/10000000000) (304499929/625000000) (imul_nn (482836149/1000000000) (193136851/400000000) pt120.2 hd18.1 (by norm_num)) (imul_nx (-43577589/10000000000) (43577589/10000000000) pt120.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-878110171/1000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-43664691/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4784783901/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (304499929/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-255811261/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-503103183/2500000000) := imul_px (-255811261/1250000000) (-503103183/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (1102602563/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (567724741/5000000000) := imul_nn (1102602563/10000000000) (567724741/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (349005301/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (181863859/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2081824611/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4717593851/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp123 rp124 h1 h2
  have hx19r : (33657881970840819069/819200000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42082289945131962029/1024000000000000000) := imul_nn (33657881970840819069/819200000000000000) (42082289945131962029/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (887925/262144) (890507/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6947/2048) (1291/262144) (by norm_num) hx19
  have hc19r : (-4850050381/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4837783829/5000000000) := cos_encl2 _ (6947/2048) (isub (-4850050381/5000000000) (-4837783829/5000000000) (imul_py (-1210986619/1250000000) (-2421943867/2500000000) pt0.1 hd19.1 (by norm_num)) (imul_nx (-1220781/1000000000) (1220781/1000000000) pt0.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2526567309/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2431115877/10000000000) := sin_encl2 _ (6947/2048) (iadd (-2526567309/10000000000) (-2431115877/10000000000) (imul_py (-154928539/625000000) (-1239413281/5000000000) pt0.2 hd19.1 (by norm_num)) (imul_nx (-9542137/2000000000) (9542137/2000000000) pt0.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4850050381/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4837783829/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2526567309/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2431115877/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2199908507/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1084623687/5000000000) := imul_px (-2199908507/10000000000) (-1084623687/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-573006101/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-545052437/10000000000) := imul_px (-573006101/10000000000) (-545052437/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-925451603/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1259928079/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3590643121/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2086270707/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp126 rp127 h1 h2
  have hx20r : (34244215618984903119/819200000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (342523040961445114919/8192000000000000000) := imul_nn (34244215618984903119/819200000000000000) (342523040961445114919/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4302207/1048576) (4312705/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8413/2048) (5249/1048576) (by norm_num) hx20
  have hc20r : (-1431130313/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1128414831/2000000000) := cos_encl2 _ (8413/2048) (isub (-1431130313/2500000000) (-1128414831/2000000000) (imul_py (-1420833327/2500000000) (-5683262099/10000000000) pt125.1 hd20.1 (by norm_num)) (imul_nx (-5148493/1250000000) (5148493/1250000000) pt125.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-2064108487/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-409971559/500000000) := sin_encl2 _ (8413/2048) (iadd (-2064108487/2500000000) (-409971559/500000000) (imul_py (-822798411/1000000000) (-4113940509/5000000000) pt125.2 hd20.1 (by norm_num)) (imul_nx (-14224919/5000000000) (14224919/5000000000) pt125.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1431130313/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1128414831/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-2064108487/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-409971559/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-63257551/500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-308105341/2500000000) := imul_px (-63257551/500000000) (-308105341/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-9123589/50000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-447758833/2500000000) := imul_px (-9123589/50000000) (-447758833/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-1558027113/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2492349443/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1765925321/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1190753041/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp129 rp130 h1 h2
  have hx21r : (34801935985605680311/819200000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2175634762263034849/51200000000000000) := imul_nn (34801935985605680311/819200000000000000) (2175634762263034849/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5015743/1048576) (5026625/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9807/2048) (5441/1048576) (by norm_num) hx21
  have hc21r : (88670807/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (406427257/5000000000) := cos_encl2 _ (9807/2048) (isub (88670807/1250000000) (406427257/5000000000) (imul_nn (761105361/10000000000) (761115609/10000000000) pt128.1 hd21.1 (by norm_num)) (imul_nx (-10347781/2000000000) (10347781/2000000000) pt128.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9974942467/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-498345473/500000000) := sin_encl2 _ (9807/2048) (iadd (-9974942467/10000000000) (-498345473/500000000) (imul_py (-4985496541/5000000000) (-1994171769/2000000000) pt128.2 hd21.1 (by norm_num)) (imul_px (-789877/2000000000) (789877/2000000000) pt128.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (88670807/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (406427257/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9974942467/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-498345473/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (30231577/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (175282501/10000000000) := imul_nn (30231577/2000000000) (175282501/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1075489421/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-265479313/1250000000) := imul_px (-1075489421/5000000000) (-265479313/1250000000) hp21 hs21 (by norm_num)
  have hS21 : (-2964896341/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1158533471/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-385053521/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (128835789/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp132 rp133 h1 h2
  have hx22r : (35333706284328130763/819200000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353420520989732336781/8192000000000000000) := imul_nn (35333706284328130763/819200000000000000) (353420520989732336781/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5696755/1048576) (5707533/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11137/2048) (5389/1048576) (by norm_num) hx22
  have hc22r : (3298651891/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6674286581/10000000000) := cos_encl2 _ (11137/2048) (isub (3298651891/5000000000) (6674286581/10000000000) (imul_nn (6635751363/10000000000) (6635839/10000000) pt131.1 hd22.1 (by norm_num)) (imul_nx (-38447581/10000000000) (38447581/10000000000) pt131.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3757561303/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1489363199/2000000000) := sin_encl2 _ (11137/2048) (iadd (-3757561303/5000000000) (-1489363199/2000000000) (imul_py (-74810187/100000000) (-7480919901/10000000000) pt131.2 hd22.1 (by norm_num)) (imul_px (-17051953/5000000000) (17051953/5000000000) pt131.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3298651891/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6674286581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3757561303/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1489363199/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1372989497/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (702942869/5000000000) := imul_nn (1372989497/10000000000) (702942869/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1583001203/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-387446163/2500000000) := imul_px (-1583001203/10000000000) (-387446163/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-397976711/2500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-227795301/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-492013681/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-646056537/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (863927/4194304) := rpow_mid 23 (by norm_num) rp135 rp136 h1 h2
  have hx23r : (17920917191137661393/409600000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (358503002166793783839/8192000000000000000) := imul_nn (17920917191137661393/409600000000000000) (358503002166793783839/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6346759/1048576) (6358009/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12407/2048) (5625/1048576) (by norm_num) hx23
  have hc23r : (4867825063/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9759735449/10000000000) := cos_encl2 _ (12407/2048) (isub (4867825063/5000000000) (9759735449/10000000000) (imul_nn (9747622659/10000000000) (2436940729/2500000000) pt134.1 hd23.1 (by norm_num)) (imul_nx (-11972533/10000000000) (11972533/10000000000) pt134.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2284132951/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-435903737/2000000000) := sin_encl2 _ (12407/2048) (iadd (-2284132951/10000000000) (-435903737/2000000000) (imul_py (-3570947/16000000) (-2231809761/10000000000) pt134.2 hd23.1 (by norm_num)) (imul_px (-13072769/2500000000) (13072769/2500000000) pt134.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4867825063/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9759735449/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2284132951/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-435903737/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1980898723/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (251284211/1250000000) := imul_nn (1980898723/10000000000) (251284211/1250000000) hp23 hc23 (by norm_num)
  have hi23 : (-94095427/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-44346353/1000000000) := imul_px (-94095427/2000000000) (-44346353/1000000000) hp23 hs23 (by norm_num)
  have hS23 : (388991879/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (274773121/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2438531859/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-433894151/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1691193/8388608) := rpow_mid 24 (by norm_num) rp138 rp139 h1 h2
  have hx24r : (36328333334696568431/819200000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (363369140800595662091/8192000000000000000) := imul_nn (36328333334696568431/819200000000000000) (363369140800595662091/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (47685/131072) (49083/131072) hx24r (by norm_num)
  have hd24 := dtrig _ (189/512) (699/131072) (by norm_num) hx24
  have hc24r : (9307002999/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9345619669/10000000000) := cos_encl2 _ (189/512) (isub (9307002999/10000000000) (9345619669/10000000000) (imul_nn (4663122511/5000000000) (4663188823/5000000000) pt137.1 hd24.1 (by norm_num)) (imul_px (-19242023/10000000000) (19242023/10000000000) pt137.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (889588103/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1828938937/5000000000) := sin_encl2 _ (189/512) (iadd (889588103/2500000000) (1828938937/5000000000) (imul_nn (225505593/625000000) (1804070399/5000000000) pt137.2 hd24.1 (by norm_num)) (imul_px (-12434269/2500000000) (12434269/2500000000) pt137.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9307002999/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9345619669/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (889588103/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1828938937/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (370638953/2000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (376826443/2000000000) := imul_nn (370638953/2000000000) (376826443/2000000000) hp24 hc24 (by norm_num)
  have hi24 : (35426657/500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (36872491/500000000) := imul_nn (35426657/500000000) (36872491/500000000) hp24 hs24 (by norm_num)
  have hS24 : (560546661/2500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (2983224699/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1729998719/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-15595731/156250000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-1479959129/10000000000) (-551788119/5000000000) hM hS24 (by norm_num)
  have e2 := imul_px (-12072928683/5000000000) (-870482427/625000000) hT hI24 (by norm_num)
  have e3 := icmul (1111916859/250000000) (1130479329/250000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (3770171573/2000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (3018787809/1000000000) := iadd (3770171573/2000000000) (3018787809/1000000000) (iadd (-5125163299/2000000000) (-1503129507/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (31287152743/10000000000) (41637324513/10000000000) hT hS24 (by norm_num)
  have f2 := imul_nx (245632763/5000000000) (858241553/10000000000) hM hI24 (by norm_num)
  have f3 := icmul (106279971/62500000) (110617473/62500000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (1273011551/1000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (24141263627/10000000000) := isub (1273011551/1000000000) (24141263627/10000000000) (isub (3042891119/1000000000) (41146058987/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (129/256) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (1/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-934706217/10000000000) (-456059649/5000000000) hM hr24 (by norm_num)
  have u2 := imul_nn (4943385207/5000000000) (2573175051/2500000000) hT hi24 (by norm_num)
  have hY := iadd (8952064197/10000000000) (4690290453/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1034368621/400000000) (26297122201/10000000000) hT hr24 (by norm_num)
  have v2 := imul_py (-365844247/10000000000) (-174365577/5000000000) hM hi24 (by norm_num)
  have hYI := isub (26207946679/10000000000) (1666435403/625000000) v1 v2 (by norm_num)
  have hm := imul_py (-100769043/400000000) (-1240081787/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1950540514143/10000000000) (-974790766537/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1090145111/10000000000) (2180805207/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-22969226371/625000000) (-361295429103/10000000000) hw hr24 (by norm_num)
  have g2 := imul_nn (77240393/10000000000) (160823441/10000000000) hwi hi24 (by norm_num)
  have hZ := iadd (-367430381543/10000000000) (-180567302831/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (202025121/10000000000) (82178507/2000000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-71921287553/5000000000) (-138134312531/10000000000) hw hi24 (by norm_num)
  have hZI := isub (34584084413/2500000000) (144253467641/10000000000) g3 g4 (by norm_num)
  have hPR2 : (3221191869/2500000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (2445790639/1000000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-121033209/10000000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (721135649/625000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3221191869/2500000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 24 σ t (129/256) (65/128) (114337/8192) (1691193/8388608) (3221191869/2500000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (114337/8192) ≤ t) (h4 : t ≤ (28591/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114337/8192) ≤ t ∧ t ≤ (28591/2048) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp73 rp74 h1 h2
  have hx2r : (39626184591787991859/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9908885519707402447/1024000000000000000) := imul_nn (39626184591787991859/4096000000000000000) (9908885519707402447/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3555425/1048576) (3558303/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6947/2048) (1439/1048576) (by norm_num) hx2
  have hc2r : (-484564739/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4842241/5000000) := cos_encl2 _ (6947/2048) (isub (-484564739/500000000) (-4842241/5000000) (imul_py (-1210986619/1250000000) (-2421970957/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-850457/2500000000) (850457/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1246075841/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-246555923/1000000000) := sin_encl2 _ (6947/2048) (iadd (-1246075841/5000000000) (-246555923/1000000000) (imul_py (-154928539/625000000) (-154928393/625000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-6647529/5000000000) (6647529/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-484564739/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4842241/5000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1246075841/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-246555923/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6834252139/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3405489213/5000000000) := imul_px (-6834252139/10000000000) (-3405489213/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-878726391/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-6773429/39062500) := imul_px (-878726391/5000000000) (-6773429/39062500) hp2 hs2 (by norm_num)
  have hS2 : (3165747861/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1594510787/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-878726391/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-6773429/39062500) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp76 rp77 h1 h2
  have hx3r : (62806016624669565493/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31410423945335350409/2048000000000000000) := imul_nn (62806016624669565493/4096000000000000000) (31410423945335350409/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (362693/131072) (363195/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5671/2048) (251/131072) (by norm_num) hx3
  have hc3r : (-1165124183/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9307035673/10000000000) := cos_encl2 _ (5671/2048) (isub (-1165124183/1250000000) (-9307035673/10000000000) (imul_py (-2328505777/2500000000) (-9314006029/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-1742589/2500000000) (1742589/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3622071123/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3657750099/10000000000) := sin_encl2 _ (5671/2048) (iadd (3622071123/10000000000) (3657750099/10000000000) (imul_nn (3639907273/10000000000) (3639913949/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-356723/200000000) (356723/200000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1165124183/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9307035673/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3622071123/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3657750099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2679217213/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5327496201/10000000000) := imul_px (-2679217213/5000000000) (-5327496201/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2073331491/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2102760197/10000000000) := imul_nn (2073331491/10000000000) (2102760197/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-438537313/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-2138474627/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (315878709/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (368762373/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp79 rp80 h1 h2
  have hx4r : (79252369183629150423/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1981777103940211049/102400000000000000) := imul_nn (79252369183629150423/4096000000000000000) (1981777103940211049/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (130853/262144) (132059/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (1027/2048) (603/262144) (by norm_num) hx4
  have hc4r : (4378856283/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (274370343/312500000) := cos_encl2 _ (1027/2048) (isub (4378856283/5000000000) (274370343/312500000) (imul_nn (8768770171/10000000000) (8768793371/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-2211521/2000000000) (2211521/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2393461103/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4827275979/10000000000) := sin_encl2 _ (1027/2048) (iadd (2393461103/5000000000) (4827275979/10000000000) (imul_nn (4807092733/10000000000) (1201776363/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-20170527/10000000000) (20170527/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4378856283/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (274370343/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2393461103/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4827275979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4331686243/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2183109287/5000000000) := imul_nn (4331686243/10000000000) (2183109287/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2367678193/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2400603621/10000000000) := imul_nn (2367678193/10000000000) (2400603621/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1069499839/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2227743947/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1341778451/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1384682997/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp82 rp83 h1 h2
  have hx5r : (184018302593871015279/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4601543935442879909/204800000000000000) := imul_nn (184018302593871015279/8192000000000000000) (4601543935442879909/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1894513/524288) (1897359/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3703/1024) (1423/524288) (by norm_num) hx5
  have hc5r : (-8907075973/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-888223587/1000000000) := cos_encl2 _ (3703/1024) (isub (-8907075973/10000000000) (-888223587/1000000000) (imul_py (-8894672303/10000000000) (-444731977/500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-1240367/1000000000) (1240367/1000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-918826221/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4545831193/10000000000) := sin_encl2 _ (3703/1024) (iadd (-918826221/2000000000) (-4545831193/10000000000) (imul_py (-2284994783/5000000000) (-1142493183/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-24141539/10000000000) (24141539/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8907075973/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-888223587/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-918826221/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4545831193/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-98960059/250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-980655543/2500000000) := imul_px (-98960059/250000000) (-980655543/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1020841153/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1003777567/5000000000) := imul_px (-1020841153/5000000000) (-1003777567/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-909701341/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-67795129/400000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (160468649/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (38090543/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp85 rp86 h1 h2
  have hx6r : (204864402433021333777/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10245638996944953299/409600000000000000) := imul_nn (204864402433021333777/8192000000000000000) (10245638996944953299/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (201787/32768) (201989/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (6309/1024) (101/32768) (by norm_num) hx6
  have hc6r : (9921808551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9929361023/10000000000) := cos_encl2 _ (6309/1024) (isub (9921808551/10000000000) (9929361023/10000000000) (imul_nn (2481390303/2500000000) (4962804181/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-3752661/10000000000) (3752661/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1248090341/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-593448819/5000000000) := sin_encl2 _ (6309/1024) (iadd (-1248090341/10000000000) (-593448819/5000000000) (imul_py (-608748441/5000000000) (-1217491097/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-30593459/10000000000) (30593459/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9921808551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9929361023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1248090341/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-593448819/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1997127247/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (805074679/2000000000) := imul_nn (1997127247/5000000000) (805074679/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-505977137/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-477813213/10000000000) := imul_px (-505977137/10000000000) (-477813213/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (543712953/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (233049517/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (135897459/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (283997647/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp88 rp89 h1 h2
  have hx7r : (222489528712430531723/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13908879267916482141/512000000000000000) := imul_nn (222489528712430531723/8192000000000000000) (13908879267916482141/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2124967/1048576) (2131801/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4157/2048) (3417/1048576) (by norm_num) hx7
  have hc7r : (-2229816253/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-880236067/2000000000) := cos_encl2 _ (4157/2048) (isub (-2229816253/5000000000) (-880236067/2000000000) (imul_py (-4430418183/10000000000) (-2215197329/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29214323/10000000000) (29214323/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4475262219/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4489723447/5000000000) := sin_encl2 _ (4157/2048) (iadd (4475262219/5000000000) (4489723447/5000000000) (imul_nn (1792992373/2000000000) (8965009467/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-14437427/10000000000) (14437427/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2229816253/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-880236067/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4475262219/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4489723447/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-26137803/156250000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1638391411/10000000000) := imul_px (-26137803/156250000) (-1638391411/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3331938537/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3368213159/10000000000) := imul_nn (3331938537/10000000000) (3368213159/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (25101621/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (692103759/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (866958999/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1826105403/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp91 rp92 h1 h2
  have hx8r : (237757107550940503637/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59453313118193665657/2048000000000000000) := imul_nn (237757107550940503637/8192000000000000000) (59453313118193665657/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4078863/1048576) (4086513/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3987/1024) (3825/1048576) (by norm_num) hx8
  have hc8r : (-7328417799/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-727853487/1000000000) := cos_encl2 _ (3987/1024) (isub (-7328417799/10000000000) (-727853487/1000000000) (imul_py (-7303500631/10000000000) (-3651726019/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-1557323/625000000) (1557323/625000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1714343049/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3402021633/5000000000) := sin_encl2 _ (3987/1024) (iadd (-1714343049/2500000000) (-3402021633/5000000000) (imul_py (-1366146091/2000000000) (-6830685007/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-26641741/10000000000) (26641741/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7328417799/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-727853487/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1714343049/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3402021633/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2570027353/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2531881483/10000000000) := imul_px (-2570027353/10000000000) (-2531881483/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1202417397/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2366826767/10000000000) := imul_px (-1202417397/5000000000) (-2366826767/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-2067994933/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-459944431/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (531500601/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1285384039/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp94 rp95 h1 h2
  have hx9r : (62806016624696091677/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62820847890645340601/2048000000000000000) := imul_nn (62806016624696091677/2048000000000000000) (62820847890645340601/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (362693/65536) (363195/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (5671/1024) (251/65536) (by norm_num) hx9
  have hc9r : (45776141/62500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (737617411/1000000000) := cos_encl2 _ (5671/1024) (isub (45776141/62500000) (737617411/1000000000) (imul_nn (367507569/500000000) (735020529/1000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-1298441/500000000) (1298441/500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-680859949/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6752247831/10000000000) := sin_encl2 _ (5671/1024) (iadd (-680859949/1000000000) (-6752247831/10000000000) (imul_py (-3390224263/5000000000) (-1356079759/2000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-7037741/2500000000) (7037741/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (45776141/62500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (737617411/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-680859949/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6752247831/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2399842271/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1218856521/5000000000) := imul_nn (2399842271/10000000000) (1218856521/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1125069143/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2212442089/10000000000) := imul_px (-1125069143/5000000000) (-2212442089/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (165923669/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (298967659/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-296784271/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-18541161/200000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp97 rp98 h1 h2
  have hx10r : (26327067177755321807/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32916605196909136179/1024000000000000000) := imul_nn (26327067177755321807/819200000000000000) (32916605196909136179/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (756655/1048576) (765009/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (743/1024) (4177/1048576) (by norm_num) hx10
  have hc10r : (7454614567/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7507540827/10000000000) := cos_encl2 _ (743/1024) (isub (7454614567/10000000000) (7507540827/10000000000) (imul_nn (3740524009/5000000000) (467569211/625000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-26433451/10000000000) (26433451/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6605885403/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6665540001/10000000000) := sin_encl2 _ (743/1024) (iadd (6605885403/10000000000) (6665540001/10000000000) (imul_nn (6635686377/10000000000) (6635739027/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-14900487/5000000000) (14900487/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7454614567/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7507540827/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6605885403/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6665540001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2315327619/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (94113449/400000000) := imul_nn (2315327619/10000000000) (94113449/400000000) hp10 hc10 (by norm_num)
  have hi10 : (512930239/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2088956203/10000000000) := imul_nn (512930239/2500000000) (2088956203/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2647174957/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2950771543/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (13509123/156250000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1161898153/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp100 rp101 h1 h2
  have hx11r : (137084075902920105629/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68558223744603728433/2048000000000000000) := imul_nn (137084075902920105629/4096000000000000000) (68558223744603728433/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2151209/1048576) (2159831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2105/1024) (4311/1048576) (by norm_num) hx11
  have hc11r : (-4697287533/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1156124991/2500000000) := cos_encl2 _ (2105/1024) (isub (-4697287533/10000000000) (-1156124991/2500000000) (imul_py (-932182689/2000000000) (-1165218513/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-4546761/1250000000) (4546761/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (88281289/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1108316051/1250000000) := sin_encl2 _ (2105/1024) (iadd (88281289/100000000) (1108316051/1250000000) (imul_nn (8847291267/10000000000) (8847366041/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-19162367/10000000000) (19162367/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4697287533/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1156124991/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (88281289/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1108316051/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1403082189/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-273692119/2000000000) := imul_px (-1403082189/10000000000) (-273692119/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (2612378987/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2648436571/10000000000) := imul_nn (2612378987/10000000000) (2648436571/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (38877899/312500000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (395577737/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3476962859/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (952583681/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp103 rp104 h1 h2
  have hx12r : (284116771616703422231/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (71045966024114239763/2048000000000000000) := imul_nn (284116771616703422231/8192000000000000000) (71045966024114239763/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (856239/262144) (858449/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (3349/1024) (1105/262144) (by norm_num) hx12
  have hc12r : (-1240304809/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2477878069/2500000000) := cos_encl2 _ (3349/1024) (isub (-1240304809/1250000000) (-2477878069/2500000000) (imul_py (-9917019427/10000000000) (-9916931321/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-1083809/2000000000) (1083809/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1327386417/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4975079/40000000) := sin_encl2 _ (3349/1024) (iadd (-1327386417/10000000000) (-4975079/40000000) (imul_py (-257116759/2000000000) (-321393093/2500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-20901311/5000000000) (20901311/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1240304809/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2477878069/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1327386417/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4975079/40000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2836693831/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1403097783/5000000000) := imul_px (-2836693831/10000000000) (-1403097783/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-379482209/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-352142141/10000000000) := imul_px (-379482209/10000000000) (-352142141/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1592601063/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-611942309/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (61949613/200000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3458192583/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp106 rp107 h1 h2
  have hx13r : (293268614683972507863/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7333446707920833613/204800000000000000) := imul_nn (293268614683972507863/8192000000000000000) (7333446707920833613/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (574549/131072) (575659/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (4493/1024) (555/131072) (by norm_num) hx13
  have hc13r : (-1615157699/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3150025503/10000000000) := cos_encl2 _ (4493/1024) (isub (-1615157699/5000000000) (-3150025503/10000000000) (imul_py (-3190184751/10000000000) (-63803123/200000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-40130647/10000000000) (40130647/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9490993209/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9463891757/10000000000) := sin_encl2 _ (4493/1024) (iadd (-9490993209/10000000000) (-9463891757/10000000000) (imul_py (-1895496993/2000000000) (-9477400001/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-3377061/2500000000) (3377061/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1615157699/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3150025503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9490993209/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9463891757/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-110874619/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-856326703/10000000000) := imul_px (-110874619/1250000000) (-856326703/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-521217343/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-10290943/40000000) := imul_px (-521217343/2000000000) (-10290943/40000000) hp13 hs13 (by norm_num)
  have hS13 : (-495919603/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2080211321/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (98278787/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (885456833/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp109 rp110 h1 h2
  have hx14r : (3771773723701406323/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9431661013881925229/256000000000000000) := imul_nn (3771773723701406323/102400000000000000) (9431661013881925229/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1420243/262144) (1422637/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11105/2048) (1197/262144) (by norm_num) hx14
  have hc14r : (6483445833/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1310554369/2000000000) := cos_encl2 _ (11105/2048) (isub (6483445833/10000000000) (1310554369/2000000000) (imul_nn (3259037431/5000000000) (203691963/312500000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-34629029/10000000000) (34629029/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-761354937/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1510788823/2000000000) := sin_encl2 _ (11105/2048) (iadd (-761354937/1000000000) (-1510788823/2000000000) (imul_py (-3791893137/5000000000) (-7583707211/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-3720387/1250000000) (3720387/1250000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6483445833/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1310554369/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-761354937/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1510788823/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1697412821/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (866670937/5000000000) := imul_nn (1697412821/10000000000) (866670937/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-251742397/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-988838491/5000000000) := imul_px (-251742397/1250000000) (-988838491/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-391092597/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-346869447/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1522545241/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1092220149/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp112 rp113 h1 h2
  have hx15r : (309630335843316022327/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (302444778514604869/8000000000000000) := imul_nn (309630335843316022327/8192000000000000000) (302444778514604869/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (51147/524288) (55861/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (209/2048) (2357/524288) (by norm_num) hx15
  have hc15r : (9943292979/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1244069153/1250000000) := cos_encl2 _ (209/2048) (isub (9943292979/10000000000) (1244069153/1250000000) (imul_nn (9947872837/10000000000) (4973986683/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-2289929/5000000000) (2289929/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (608753/6250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (66466233/625000000) := sin_encl2 _ (209/2048) (iadd (608753/6250000) (66466233/625000000) (imul_nn (254681779/2500000000) (254684353/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-11180579/2500000000) (11180579/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9943292979/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1244069153/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (608753/6250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (66466233/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2513599743/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2542699569/10000000000) := imul_nn (2513599743/10000000000) (2542699569/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (246222073/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (54338993/2000000000) := imul_nn (246222073/10000000000) (54338993/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (1731414549/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1097915061/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-39885099/312500000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-6410353/78125000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp115 rp116 h1 h2
  have hx16r : (158504738367311238877/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19817771039395791879/512000000000000000) := imul_nn (158504738367311238877/4096000000000000000) (19817771039395791879/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (130853/131072) (132059/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1027/1024) (603/131072) (by norm_num) hx16
  have hc16r : (5339505781/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (338570761/625000000) := cos_encl2 _ (1027/1024) (isub (5339505781/10000000000) (338570761/625000000) (imul_nn (134457263/250000000) (5378347437/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-38784739/10000000000) (38784739/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2101417611/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1691049221/2000000000) := sin_encl2 _ (1027/1024) (iadd (2101417611/2500000000) (1691049221/2000000000) (imul_nn (4215206833/5000000000) (8430502883/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-12371611/5000000000) (12371611/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5339505781/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (338570761/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2101417611/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1691049221/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1306271931/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (133969569/1000000000) := imul_nn (1306271931/10000000000) (133969569/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (514096801/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1045521541/5000000000) := imul_nn (514096801/2500000000) (1045521541/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (37971081/125000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (883881453/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (195016009/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (635258949/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp118 rp119 h1 h2
  have hx17r : (80985278529812023003/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (81004402719936860601/2048000000000000000) := imul_nn (80985278529812023003/2048000000000000000) (81004402719936860601/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1934009/1048576) (1943879/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3787/2048) (4935/1048576) (by norm_num) hx17
  have hc17r : (-2792705371/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-540433919/2000000000) := cos_encl2 _ (3787/2048) (isub (-2792705371/10000000000) (-540433919/2000000000) (imul_py (-1373726349/5000000000) (-686855567/2500000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-45252673/10000000000) (45252673/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9602133443/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9628101061/10000000000) := sin_encl2 _ (3787/2048) (iadd (9602133443/10000000000) (9628101061/10000000000) (imul_nn (9615064007/10000000000) (9615170497/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-3232641/2500000000) (3232641/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2792705371/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-540433919/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9602133443/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9628101061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-669876117/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-64102507/1000000000) := imul_px (-669876117/10000000000) (-64102507/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (227787637/1000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2309457709/10000000000) := imul_nn (227787637/1000000000) (2309457709/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2367810363/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1447250371/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1528970203/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3579975607/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp121 rp122 h1 h2
  have hx18r : (41309554460308278311/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4131930946501742123/102400000000000000) := imul_nn (41309554460308278311/1024000000000000000) (4131930946501742123/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1385253/524288) (1390299/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5421/2048) (2523/524288) (by norm_num) hx18
  have hc18r : (-8824335169/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8778546111/10000000000) := cos_encl2 _ (5421/2048) (isub (-8824335169/10000000000) (-8778546111/10000000000) (imul_py (-2200372899/2500000000) (-2200347421/2500000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-22843573/10000000000) (22843573/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1176140601/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2394663581/5000000000) := sin_encl2 _ (5421/2048) (iadd (1176140601/2500000000) (2394663581/5000000000) (imul_nn (47469173/100000000) (2373486133/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-2647181/625000000) (2647181/625000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8824335169/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8778546111/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1176140601/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2394663581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-2056565913/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-202292259/1000000000) := imul_px (-2056565913/10000000000) (-202292259/1000000000) hp18 hc18 (by norm_num)
  have hi18 : (271029093/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (111618233/1000000000) := imul_nn (271029093/2500000000) (111618233/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (6224889/200000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (108947269/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2071028389/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4696157937/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp123 rp124 h1 h2
  have hx19r : (336658319560845659163/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10523056856671662947/256000000000000000) := imul_nn (336658319560845659163/8192000000000000000) (10523056856671662947/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (890469/262144) (893083/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6967/2048) (1307/262144) (by norm_num) hx19
  have hc19r : (-967605401/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1930054697/2000000000) := cos_encl2 _ (6967/2048) (isub (-967605401/1000000000) (-1930054697/2000000000) (imul_py (-9663223801/10000000000) (-4831551847/5000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-12830209/10000000000) (12830209/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1310762121/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-39455223/156250000) := sin_encl2 _ (6967/2048) (iadd (-1310762121/5000000000) (-39455223/156250000) (imul_py (-10293381/40000000) (-160832079/625000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-3011187/625000000) (3011187/625000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-967605401/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1930054697/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1310762121/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-39455223/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-274306861/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2163576459/10000000000) := imul_px (-274306861/1250000000) (-2163576459/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-297270803/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-35383201/625000000) := imul_px (-297270803/5000000000) (-35383201/625000000) hp19 hs19 (by norm_num)
  have hS19 : (-941605219/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1291998307/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (886878793/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4130026721/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp126 rp127 h1 h2
  have hx20r : (342523040961234963513/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85650981433207774217/2048000000000000000) := imul_nn (342523040961234963513/8192000000000000000) (85650981433207774217/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4312465/1048576) (4322927/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8433/2048) (5231/1048576) (by norm_num) hx20
  have hc20r : (-1128806759/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5561320843/10000000000) := cos_encl2 _ (8433/2048) (isub (-1128806759/2000000000) (-5561320843/10000000000) (imul_py (-2801356089/5000000000) (-280132123/500000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-41321617/10000000000) (41321617/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8311042277/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2063759759/2500000000) := sin_encl2 _ (8433/2048) (iadd (-8311042277/10000000000) (-2063759759/2500000000) (imul_py (-258846631/312500000) (-8282989121/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-5590017/2000000000) (5590017/2000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1128806759/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5561320843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8311042277/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2063759759/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-311840711/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1214782087/10000000000) := imul_px (-311840711/2500000000) (-1214782087/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-367357309/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-56349437/312500000) := imul_px (-367357309/2000000000) (-56349437/312500000) hp20 hs20 (by norm_num)
  have hS20 : (-1565286641/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1253390197/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1710728627/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2326844737/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp129 rp130 h1 h2
  have hx21r : (348101561961875310097/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (544037131356100207/12800000000000000) := imul_nn (348101561961875310097/8192000000000000000) (544037131356100207/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5026611/1048576) (5037261/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (2457/512) (5325/1048576) (by norm_num) hx21
  have hc21r : (406355371/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (91390899/1000000000) := cos_encl2 _ (2457/512) (isub (406355371/5000000000) (91390899/1000000000) (imul_nn (863304299/10000000000) (863315433/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-50593557/10000000000) (50593557/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-622940551/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9958151971/10000000000) := sin_encl2 _ (2457/512) (iadd (-622940551/625000000) (-9958151971/10000000000) (imul_py (-9962664627/10000000000) (-62265851/62500000) pt57.2 hd21.1 (by norm_num)) (imul_px (-4384189/10000000000) (4384189/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (406355371/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (91390899/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-622940551/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9958151971/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (173179371/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (197073709/10000000000) := imul_nn (173179371/10000000000) (197073709/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2149276669/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2121968383/10000000000) := imul_px (-2149276669/10000000000) (-2121968383/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2957393911/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-461941337/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-219274021/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (102438177/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp132 rp133 h1 h2
  have hx22r : (353420520989521956701/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (88375994783993258883/2048000000000000000) := imul_nn (353420520989521956701/8192000000000000000) (88375994783993258883/2048000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2853719/524288) (2859177/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5579/1024) (2729/524288) (by norm_num) hx22
  have hc22r : (6673523897/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6750782109/10000000000) := cos_encl2 _ (5579/1024) (isub (6673523897/10000000000) (6750782109/10000000000) (imul_nn (3356053769/5000000000) (1678049617/2500000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-38583641/10000000000) (38583641/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-930940171/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-737754489/1000000000) := sin_encl2 _ (5579/1024) (iadd (-930940171/1250000000) (-737754489/1000000000) (imul_py (-3706291669/5000000000) (-185312073/250000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-3493803/1000000000) (3493803/1000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6673523897/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6750782109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-930940171/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-737754489/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (27777039/200000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (355499729/2500000000) := imul_nn (27777039/200000000) (355499729/2500000000) hp22 hc22 (by norm_num)
  have hi22 : (-1568761537/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-23990131/156250000) := imul_px (-1568761537/10000000000) (-23990131/156250000) hp22 hs22 (by norm_num)
  have hS22 : (-1568541961/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-887707769/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2007309579/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-133049203/1000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (863927/4194304) := rpow_mid 23 (by norm_num) rp135 rp136 h1 h2
  have hx23r : (179251501083291644711/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (89646915127655973777/2048000000000000000) := imul_nn (179251501083291644711/4096000000000000000) (89646915127655973777/2048000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1589499/262144) (1592325/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12429/2048) (1413/262144) (by norm_num) hx23
  have hc23r : (1219946007/1250000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1956527961/2000000000) := cos_encl2 _ (12429/2048) (isub (1219946007/1250000000) (1956527961/2000000000) (imul_nn (9771032957/10000000000) (1221396863/1250000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-11464901/10000000000) (11464901/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2179671089/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-414860731/2000000000) := sin_encl2 _ (12429/2048) (iadd (-2179671089/10000000000) (-414860731/2000000000) (imul_py (-1063501411/5000000000) (-1063485961/5000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-52668267/10000000000) (52668267/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (1219946007/1250000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (1956527961/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2179671089/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-414860731/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (198576527/1000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (2014991441/10000000000) := imul_nn (198576527/1000000000) (2014991441/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-448960473/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-21102779/500000000) := imul_px (-448960473/10000000000) (-21102779/500000000) hp23 hs23 (by norm_num)
  have hS23 : (417223309/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (140910459/1250000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-614067513/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-175254761/1000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1691193/8388608) := rpow_mid 24 (by norm_num) rp138 rp139 h1 h2
  have hx24r : (363369140800385053337/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (90863737063503770213/2048000000000000000) := imul_nn (363369140800385053337/8192000000000000000) (90863737063503770213/2048000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (196093/524288) (201731/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (777/2048) (2819/524288) (by norm_num) hx24
  have hc24r : (9268842713/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (290900123/312500000) := cos_encl2 _ (777/2048) (isub (9268842713/10000000000) (290900123/312500000) (imul_nn (2322189047/2500000000) (9288890461/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-796539/400000000) (796539/400000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (3653583051/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1876762947/5000000000) := sin_encl2 _ (777/2048) (iadd (3653583051/10000000000) (1876762947/5000000000) (imul_nn (462940963/1250000000) (3703581241/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-49944653/10000000000) (49944653/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9268842713/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (290900123/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (3653583051/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1876762947/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1845596353/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (375341989/2000000000) := imul_nn (1845596353/10000000000) (375341989/2000000000) hp24 hc24 (by norm_num)
  have hi24 : (145499061/2000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (756733027/10000000000) := imul_nn (145499061/2000000000) (756733027/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (1131409831/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3003993617/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1728774747/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-995814583/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3313519/16777216) := rpow_mid 25 (by norm_num) rp140 rp141 h1 h2
  have hx25r : (46004575648480931159/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (92030878708832409509/2048000000000000000) := imul_nn (46004575648480931159/1024000000000000000) (92030878708832409509/2048000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (989617/1048576) (1001039/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (243/256) (5711/1048576) (by norm_num) hx25
  have hc25r : (5778820183/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5867461303/10000000000) := cos_encl2 _ (243/256) (isub (5778820183/10000000000) (5867461303/10000000000) (imul_nn (2911548779/5000000000) (727897991/1250000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-354219/80000000) (354219/80000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8097772001/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1632264751/2000000000) := sin_encl2 _ (243/256) (iadd (8097772001/10000000000) (1632264751/2000000000) (imul_nn (8129487589/10000000000) (8129608167/10000000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-7928897/2500000000) (7928897/2500000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (5778820183/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5867461303/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8097772001/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (1632264751/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (1127061061/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (1158830197/10000000000) := imul_nn (1127061061/10000000000) (1158830197/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (1579333361/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1611870607/10000000000) := imul_nn (1579333361/10000000000) (1611870607/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (3389880723/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (2081411907/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-74720693/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (77007003/1250000000) := SI_step 24 hI24 hi25 (by norm_num)
  have e1 := imul_py (-2065150877/10000000000) (-834228459/5000000000) hM hS25 (by norm_num)
  have e2 := imul_px (-2086268881/10000000000) (8600418839/10000000000) hT hI25 (by norm_num)
  have e3 := icmul (1127061061/400000000) (1158830197/400000000) (((25:ℕ)):ℝ) (by positivity) hr25 (by norm_num)
  have hPR : (24025106767/10000000000) ≤ PRe 25 σ t ∧ PRe 25 σ t ≤ (17951358423/5000000000) := iadd (24025106767/10000000000) (17951358423/5000000000) (iadd (-2075709879/5000000000) (6931961921/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (11828271247/2500000000) (29057445231/5000000000) hT hS25 (by norm_num)
  have f2 := imul_nx (-38202693/1250000000) (37068469/5000000000) hM hI25 (by norm_num)
  have f3 := icmul (1579333361/400000000) (1611870607/400000000) (((25:ℕ)):ℝ) (by positivity) hi25 (by norm_num)
  have hPI : (55537463/80000000) ≤ PIm 25 σ t ∧ PIm 25 σ t ≤ (18937177981/10000000000) := isub (55537463/80000000) (18937177981/10000000000) (isub (944778961/200000000) (29210256003/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (129/256) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (1/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-574888419/10000000000) (-110945073/2000000000) hM hr25 (by norm_num)
  have u2 := imul_nn (22042997863/10000000000) (22502437757/10000000000) hT hi25 (by norm_num)
  have hY := iadd (5367027361/2500000000) (2743464049/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (15730564029/10000000000) (16177790119/10000000000) hT hr25 (by norm_num)
  have v2 := imul_py (-399819467/5000000000) (-388664069/5000000000) hM hi25 (by norm_num)
  have hYI := isub (16507892167/10000000000) (16977429053/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-100769043/400000000) (-1240081787/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-121966290623/625000000) (-1950501451641/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1090402603/10000000000) (2181320191/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-45228230589/2000000000) (-54958355889/2500000000) hw hr25 (by norm_num)
  have g2 := imul_nn (4305273/250000000) (351600591/10000000000) hwi hi25 (by norm_num)
  have hZ := iadd (-9038757681/400000000) (-43896364593/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (122895031/10000000000) (252777971/10000000000) hwi hr25 (by norm_num)
  have g4 := imul_py (-314550206241/10000000000) (-12321968053/400000000) hw hi25 (by norm_num)
  have hZI := isub (77043024089/2500000000) (78700746053/2500000000) g3 g4 (by norm_num)
  have hPR2 : (3074505191/2500000000) ≤ PRe2 25 σ t ∧ PRe2 25 σ t ≤ (1527316003/625000000) := PRe2_encl 25 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-519291331/10000000000) ≤ PIm2 25 σ t ∧ PIm2 25 σ t ≤ (11732575179/10000000000) := PIm2_encl 25 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3074505191/2500000000)^2 ≤ PRe2 25 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 25 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 25 σ t (129/256) (65/128) (28591/2048) (3313519/16777216) (3074505191/2500000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp25.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (57155/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (57155/4096) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp143 rp144 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3961682710495446727/409600000000000000) := imul_nn (2474882008185959487/256000000000000000) (3961682710495446727/409600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1774359/524288) (1776873/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (867/256) (1257/524288) (by norm_num) hx2
  have hc2r : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9695221123/10000000000) := cos_encl2 _ (867/256) (isub (-970688563/1000000000) (-9695221123/10000000000) (imul_py (-4850533659/5000000000) (-1940207887/2000000000) pt142.1 hd2.1 (by norm_num)) (imul_nx (-727289/1250000000) (727289/1250000000) pt142.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240352089/1000000000) := sin_encl2 _ (867/256) (iadd (-306255651/1250000000) (-240352089/1000000000) (imul_py (-2426786537/10000000000) (-2426779561/10000000000) pt142.2 hd2.1 (by norm_num)) (imul_nx (-23258671/10000000000) (23258671/10000000000) pt142.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9695221123/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-240352089/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-85334219/125000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-680009443/1000000000) := imul_px (-85334219/125000000) (-680009443/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1723087733/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-337159283/2000000000) := imul_px (-1723087733/10000000000) (-337159283/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (39665781/125000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (319990557/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1723087733/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-337159283/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp146 rp147 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12558237071775327569/819200000000000000) := imul_nn (3922595176686159049/256000000000000000) (12558237071775327569/819200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (361237/131072) (362219/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (1413/512) (491/131072) (by norm_num) hx3
  have hc3r : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9265830587/10000000000) := cos_encl2 _ (1413/512) (isub (-74350499/80000000) (-9265830587/10000000000) (imul_py (-9279854037/10000000000) (-371191557/400000000) pt145.1 hd3.1 (by norm_num)) (imul_px (-6979169/5000000000) (6979169/5000000000) pt145.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (37609281/100000000) := sin_encl2 _ (1413/512) (iadd (92284417/250000000) (37609281/100000000) (imul_nn (3726139317/10000000000) (3726165463/10000000000) pt145.2 hd3.1 (by norm_num)) (imul_nx (-34762637/10000000000) (34762637/10000000000) pt145.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9265830587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (37609281/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1063985949/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2640598483/5000000000) := imul_px (-1063985949/2000000000) (-2640598483/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2103954647/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2152816569/10000000000) := imul_nn (2103954647/10000000000) (2152816569/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-429333453/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-520322849/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (190433457/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (233510077/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp149 rp150 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (792336542098581809/40960000000000000) := imul_nn (4949764016375239539/256000000000000000) (792336542098581809/40960000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (509039/1048576) (519057/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (251/512) (5009/1048576) (by norm_num) hx4
  have hc4r : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8844716779/10000000000) := cos_encl2 _ (251/512) (isub (8799633191/10000000000) (8844716779/10000000000) (imul_nn (1764424931/2000000000) (1764445063/2000000000) pt148.1 hd4.1 (by norm_num)) (imul_px (-2811433/1250000000) (2811433/1250000000) pt148.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1187617523/2500000000) := sin_encl2 _ (251/512) (iadd (1166532407/2500000000) (1187617523/2500000000) (imul_nn (4708272999/10000000000) (4708326721/10000000000) pt148.2 hd4.1 (by norm_num)) (imul_px (-42143371/10000000000) (42143371/10000000000) pt148.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8844716779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1187617523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4328914819/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1093680593/2500000000) := imul_nn (4328914819/10000000000) (1093680593/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (2295468147/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (73426559/312500000) := imul_nn (2295468147/10000000000) (73426559/312500000) hp4 hs4 (by norm_num)
  have hS4 : (1091123777/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (35834859/156250000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2676335061/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1408335021/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp152 rp153 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1839748477704437069/81920000000000000) := imul_nn (11492996132685245547/512000000000000000) (1839748477704437069/81920000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3772461/1048576) (3783635/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7379/2048) (5587/1048576) (by norm_num) hx5
  have hc5r : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8930296553/10000000000) := cos_encl2 _ (7379/2048) (isub (-561116831/625000000) (-8930296553/10000000000) (imul_py (-2238536619/2500000000) (-8954019373/10000000000) pt151.1 hd5.1 (by norm_num)) (imul_nx (-1186141/500000000) (1186141/500000000) pt151.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404559583/10000000000) := sin_encl2 _ (7379/2048) (iadd (-1125010341/2500000000) (-4404559583/10000000000) (imul_py (-2226166037/5000000000) (-4452268873/10000000000) pt151.2 hd5.1 (by norm_num)) (imul_nx (-4770929/1000000000) (4770929/1000000000) pt151.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8930296553/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4404559583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-991214753/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3919130243/10000000000) := imul_px (-991214753/2500000000) (-3919130243/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1987334519/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1932975301/10000000000) := imul_px (-1987334519/10000000000) (-1932975301/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-891305729/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1625699267/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (344500271/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (883694741/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp155 rp156 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4096320498551214059/163840000000000000) := imul_nn (12794954369750871061/512000000000000000) (4096320498551214059/163840000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (100607/16384) (100801/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (3147/512) (97/16384) (by norm_num) hx6
  have hc6r : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9914777763/10000000000) := cos_encl2 _ (3147/512) (isub (4949233997/5000000000) (9914777763/10000000000) (imul_nn (9906536067/10000000000) (990670969/1000000000) pt154.1 hd6.1 (by norm_num)) (imul_nx (-8068073/10000000000) (8068073/10000000000) pt154.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-260816009/2000000000) := sin_encl2 _ (3147/512) (iadd (-568563/4000000) (-260816009/2000000000) (imul_py (-272551143/2000000000) (-136273183/1000000000) pt154.2 hd6.1 (by norm_num)) (imul_px (-11730357/2000000000) (11730357/2000000000) pt154.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9914777763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-260816009/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (989266333/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3991427043/10000000000) := imul_nn (989266333/2500000000) (3991427043/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-57222103/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-260663061/5000000000) := imul_px (-57222103/1000000000) (-260663061/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1087226937/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (73928993/312500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (14597439/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (362368619/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp158 rp159 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (5560924728465366981/204800000000000000) := imul_nn (13895744374397320439/512000000000000000) (5560924728465366981/204800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2104625/1048576) (2118351/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1031/512) (6863/1048576) (by norm_num) hx7
  have hc7r : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2113082797/5000000000) := cos_encl2 _ (1031/512) (isub (-543066221/1250000000) (-2113082797/5000000000) (imul_py (-535674197/1250000000) (-2142650893/5000000000) pt157.1 hd7.1 (by norm_num)) (imul_px (-924003/156250000) (924003/156250000) pt157.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9063279337/10000000000) := sin_encl2 _ (1031/512) (iadd (4503494717/5000000000) (9063279337/10000000000) (imul_nn (4517518811/5000000000) (9035231149/10000000000) pt157.2 hd7.1 (by norm_num)) (imul_nx (-7012047/2500000000) (7012047/2500000000) pt157.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2113082797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9063279337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1617303863/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1561326789/10000000000) := imul_px (-1617303863/10000000000) (-1561326789/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1663784059/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3373915583/10000000000) := imul_nn (1663784059/5000000000) (3373915583/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (557150011/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (804400987/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (344434763/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1868142101/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp161 rp162 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (23770096262952390337/819200000000000000) := imul_nn (14849292049129032041/512000000000000000) (23770096262952390337/819200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1014349/262144) (1018035/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7939/2048) (1843/262144) (by norm_num) hx8
  have hc8r : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1474368463/2000000000) := cos_encl2 _ (7939/2048) (isub (-7466303427/10000000000) (-1474368463/2000000000) (imul_py (-148383291/200000000) (-927372649/1250000000) pt160.1 hd8.1 (by norm_num)) (imul_nx (-47138877/10000000000) (47138877/10000000000) pt160.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3326298661/5000000000) := sin_encl2 _ (7939/2048) (iadd (-675708371/1000000000) (-3326298661/5000000000) (imul_py (-6704923369/10000000000) (-6704757663/10000000000) pt160.2 hd8.1 (by norm_num)) (imul_nx (-52160341/10000000000) (52160341/10000000000) pt160.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1474368463/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3326298661/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-519440023/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1271796913/5000000000) := imul_px (-519440023/2000000000) (-1271796913/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1175246811/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-229542423/1000000000) := imul_px (-1175246811/5000000000) (-229542423/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-255006263/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1739192839/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (136731751/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (360214993/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp164 rp165 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (25116474143540515841/819200000000000000) := imul_nn (3922595176687815761/128000000000000000) (25116474143540515841/819200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5780307/1048576) (5796013/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11305/2048) (7853/1048576) (by norm_num) hx9
  have hc9r : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3639140221/5000000000) := cos_encl2 _ (11305/2048) (isub (7174545121/10000000000) (3639140221/5000000000) (imul_nn (144526229/200000000) (7226514113/10000000000) pt163.1 hd9.1 (by norm_num)) (imul_nx (-51766329/10000000000) (51766329/10000000000) pt163.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857811887/10000000000) := sin_encl2 _ (11305/2048) (iadd (-6966247417/10000000000) (-6857811887/10000000000) (imul_py (-276485063/400000000) (-6911932729/10000000000) pt163.2 hd9.1 (by norm_num)) (imul_px (-27060421/5000000000) (27060421/5000000000) pt163.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3639140221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6857811887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1165360853/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2384804149/10000000000) := imul_nn (1165360853/5000000000) (2384804149/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2282563289/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-139239237/625000000) := imul_px (-2282563289/10000000000) (-139239237/625000000) hp9 hs9 (by norm_num)
  have hS9 : (145335801/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (64561131/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1188709281/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-39348391/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp167 rp168 h1 h2
  have hx10r : (1644276014906379851/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13160425099012568139/409600000000000000) := imul_nn (1644276014906379851/51200000000000000) (13160425099012568139/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (366391/524288) (374473/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1447/2048) (4041/524288) (by norm_num) hx10
  have hc10r : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3828072921/5000000000) := cos_encl2 _ (1447/2048) (isub (3777921611/5000000000) (3828072921/5000000000) (imul_nn (7605881567/10000000000) (7606107497/10000000000) pt166.1 hd10.1 (by norm_num)) (imul_px (-10007669/2000000000) (10007669/2000000000) pt166.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (818838351/1250000000) := sin_encl2 _ (1447/2048) (iadd (6433264363/10000000000) (818838351/1250000000) (imul_nn (3245944583/5000000000) (1298416401/2000000000) pt166.2 hd10.1 (by norm_num)) (imul_px (-58624803/10000000000) (58624803/10000000000) pt166.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3828072921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (818838351/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2325755159/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (237792347/1000000000) := imul_nn (2325755159/10000000000) (237792347/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (1980215489/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2034584997/10000000000) := imul_nn (1980215489/10000000000) (2034584997/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2616426761/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (151176739/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (24734569/312500000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1247617177/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp170 rp171 h1 h2
  have hx11r : (8561685071523238097/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (27410340863368375353/819200000000000000) := imul_nn (8561685071523238097/256000000000000000) (27410340863368375353/819200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2126671/1048576) (2143409/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2085/1024) (8369/1048576) (by norm_num) hx11
  have hc11r : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4415765883/10000000000) := cos_encl2 _ (2085/1024) (isub (-113964047/250000000) (-4415765883/10000000000) (imul_py (-4487235343/10000000000) (-224354621/500000000) pt169.1 hd11.1 (by norm_num)) (imul_px (-71326537/10000000000) (71326537/10000000000) pt169.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4486260123/5000000000) := sin_encl2 _ (2085/1024) (iadd (8900607657/10000000000) (4486260123/5000000000) (imul_nn (8936421631/10000000000) (279272071/312500000) pt169.2 hd11.1 (by norm_num)) (imul_nx (-17906987/5000000000) (17906987/5000000000) pt169.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4415765883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4486260123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1348949863/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-647255377/5000000000) := imul_px (-1348949863/10000000000) (-647255377/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (65231789/250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (16594433/62500000) := imul_nn (65231789/250000000) (16594433/62500000) hp11 hs11 (by norm_num)
  have hS11 : (633738449/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (864512013/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (425097221/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3902726457/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp173 rp174 h1 h2
  have hx12r : (17744718386129416883/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (28404967913736835883/819200000000000000) := imul_nn (17744718386129416883/512000000000000000) (28404967913736835883/819200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3399193/1048576) (3416551/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (13/4) (8679/1048576) (by norm_num) hx12
  have hc12r : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4966000493/5000000000) := cos_encl2 _ (13/4) (isub (-9950252007/10000000000) (-4966000493/5000000000) (imul_py (-9941296761/10000000000) (-1242619529/1250000000) pt172.1 hd12.1 (by norm_num)) (imul_nx (-4477623/5000000000) (4477623/5000000000) pt172.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249907693/2500000000) := sin_encl2 _ (13/4) (iadd (-1164234857/10000000000) (-249907693/2500000000) (imul_py (-540975673/5000000000) (-1081914283/10000000000) pt172.2 hd12.1 (by norm_num)) (imul_nx (-82283511/10000000000) (82283511/10000000000) pt172.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4966000493/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-249907693/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2817166713/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-696208351/2500000000) := imul_px (-2817166713/10000000000) (-696208351/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-329624183/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-70071609/2500000000) := imul_px (-329624183/10000000000) (-70071609/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-309937963/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-527904689/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (614230717/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3622440021/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp176 rp177 h1 h2
  have hx13r : (18316303361626137459/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2931993610515303733/81920000000000000) := imul_nn (18316303361626137459/512000000000000000) (2931993610515303733/81920000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4569799/1048576) (4587833/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8943/2048) (9017/1048576) (by norm_num) hx13
  have hc13r : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-826856553/2500000000) := cos_encl2 _ (8943/2048) (isub (-433670349/1250000000) (-826856553/2500000000) (imul_py (-677691429/2000000000) (-3388331859/10000000000) pt175.1 hd13.1 (by norm_num)) (imul_nx (-80905647/10000000000) (80905647/10000000000) pt175.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9378933373/10000000000) := sin_encl2 _ (8943/2048) (iadd (-4718778917/5000000000) (-9378933373/10000000000) (imul_py (-9408419537/10000000000) (-940807167/1000000000) pt175.2 hd13.1 (by norm_num)) (imul_nx (-29138297/10000000000) (29138297/10000000000) pt175.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-826856553/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9378933373/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-235784699/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-890152033/10000000000) := imul_px (-235784699/2500000000) (-890152033/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2565579751/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1262110789/5000000000) := imul_px (-2565579751/10000000000) (-1262110789/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2492828611/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1945961411/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (252786917/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1098218443/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp179 rp180 h1 h2
  have hx14r : (235568854884698239/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3770883041855279189/102400000000000000) := imul_nn (235568854884698239/6400000000000000) (3770883041855279189/102400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5653577/1048576) (5671863/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2765/512) (9143/1048576) (by norm_num) hx14
  have hc14r : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6417306033/10000000000) := cos_encl2 _ (2765/512) (isub (125646927/200000000) (6417306033/10000000000) (imul_nn (793713187/1250000000) (6349946887/10000000000) pt178.1 hd14.1 (by norm_num)) (imul_nx (-33679573/5000000000) (33679573/5000000000) pt178.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383475167/500000000) := sin_encl2 _ (2765/512) (iadd (-7780533027/10000000000) (-383475167/500000000) (imul_py (-3862582509/5000000000) (-7724871349/10000000000) pt178.2 hd14.1 (by norm_num)) (imul_px (-55368009/10000000000) (55368009/10000000000) pt178.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6417306033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-383475167/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (406973747/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (840049429/5000000000) := imul_nn (406973747/2500000000) (840049429/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2037001911/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-993669033/5000000000) := imul_px (-2037001911/10000000000) (-993669033/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-864933623/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-265862553/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1531428077/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-889119623/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp182 rp183 h1 h2
  have hx15r : (19338186486064176211/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (120920788471912429/3200000000000000) := imul_nn (19338186486064176211/512000000000000000) (120920788471912429/3200000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (73963/1048576) (92949/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (163/2048) (9493/1048576) (by norm_num) hx15
  have hc15r : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246942731/1250000000) := cos_encl2 _ (163/2048) (isub (9960737643/10000000000) (1246942731/1250000000) (imul_nn (9967935491/10000000000) (1246043/1250000) pt181.1 hd15.1 (by norm_num)) (imul_px (-899731/1250000000) (899731/1250000000) pt181.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (885304143/10000000000) := sin_encl2 _ (163/2048) (iadd (176195033/2500000000) (885304143/10000000000) (imul_nn (397512923/5000000000) (795058429/10000000000) pt181.2 hd15.1 (by norm_num)) (imul_px (-45122857/5000000000) (45122857/5000000000) pt181.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1246942731/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (885304143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1245756859/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2521755021/10000000000) := imul_nn (1245756859/5000000000) (2521755021/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (176289089/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (223799389/10000000000) := imul_nn (176289089/10000000000) (223799389/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (325316019/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (563973117/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-338784747/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-332660117/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp185 rp186 h1 h2
  have hx16r : (9899528032753785361/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (7923365420983291839/204800000000000000) := imul_nn (9899528032753785361/256000000000000000) (7923365420983291839/204800000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (127239/131072) (129657/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (2007/2048) (1209/131072) (by norm_num) hx16
  have hc16r : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5646991233/10000000000) := cos_encl2 _ (2007/2048) (isub (2746773573/5000000000) (5646991233/10000000000) (imul_nn (1114030141/2000000000) (2785193837/5000000000) pt184.1 hd16.1 (by norm_num)) (imul_px (-76603559/10000000000) (76603559/10000000000) pt184.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8356245821/10000000000) := sin_encl2 _ (2007/2048) (iadd (515820669/625000000) (8356245821/10000000000) (imul_nn (1660902323/2000000000) (830486491/1000000000) pt184.2 hd16.1 (by norm_num)) (imul_px (-51380911/10000000000) (51380911/10000000000) pt184.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5646991233/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8356245821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (265895981/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (690748867/5000000000) := imul_nn (265895981/2000000000) (690748867/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1997319971/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (408859663/2000000000) := imul_nn (1997319971/10000000000) (408859663/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (147803/500000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1818695101/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (642180983/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1378978081/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp188 rp189 h1 h2
  have hx17r : (5057994122474681479/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (32386461735916835841/819200000000000000) := imul_nn (5057994122474681479/128000000000000000) (32386461735916835841/819200000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (238055/131072) (240537/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3739/2048) (1241/131072) (by norm_num) hx17
  have hc17r : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1214814183/5000000000) := cos_encl2 _ (3739/2048) (isub (-2612985009/10000000000) (-1214814183/5000000000) (imul_py (-504272639/2000000000) (-126062509/500000000) pt187.1 hd17.1 (by norm_num)) (imul_px (-45810907/5000000000) (45810907/5000000000) pt187.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (388031589/400000000) := sin_encl2 _ (3739/2048) (iadd (2413152763/2500000000) (388031589/400000000) (imul_nn (9676483517/10000000000) (483845863/500000000) pt187.2 hd17.1 (by norm_num)) (imul_nx (-4774493/2000000000) (4774493/2000000000) pt187.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1214814183/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (388031589/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-619868941/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-570027471/10000000000) := imul_px (-619868941/10000000000) (-570027471/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1132324093/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (71915097/312500000) := imul_nn (1132324093/5000000000) (71915097/312500000) hp17 hs17 (by norm_num)
  have hS17 : (2336191059/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3067362731/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2906829169/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (736052237/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp191 rp192 h1 h2
  have hx18r : (2580018090391224323/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1651991978226064643/40960000000000000) := imul_nn (2580018090391224323/64000000000000000) (1651991978226064643/40960000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2740309/1048576) (2760619/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1343/512) (10155/1048576) (by norm_num) hx18
  have hc18r : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-172740053/200000000) := cos_encl2 _ (1343/512) (isub (-1746681351/2000000000) (-172740053/200000000) (imul_py (-2171352089/2500000000) (-8685001049/10000000000) pt190.1 hd18.1 (by norm_num)) (imul_px (-47998399/10000000000) (47998399/10000000000) pt190.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5040290499/10000000000) := sin_encl2 _ (1343/512) (iadd (76122333/156250000) (5040290499/10000000000) (imul_nn (2477971847/5000000000) (4956176117/10000000000) pt190.2 hd18.1 (by norm_num)) (imul_nx (-42057191/5000000000) (42057191/5000000000) pt190.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-172740053/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (5040290499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-2012523309/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1967960273/10000000000) := imul_px (-2012523309/10000000000) (-1967960273/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (22201143/200000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (290370711/2500000000) := imul_nn (22201143/200000000) (290370711/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (1294671/40000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (549701229/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4016886319/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4841744029/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp194 rp195 h1 h2
  have hx19r : (21026238750220828359/512000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (4207235246357727227/102400000000000000) := imul_nn (21026238750220828359/512000000000000000) (4207235246357727227/102400000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1765647/524288) (1775857/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6917/2048) (5105/524288) (by norm_num) hx19
  have hc19r : (-974591597/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1939990081/2000000000) := cos_encl2 _ (6917/2048) (isub (-974591597/1000000000) (-1939990081/2000000000) (imul_py (-194463273/200000000) (-388908109/400000000) pt193.1 hd19.1 (by norm_num)) (imul_nx (-71101/31250000) (71101/31250000) pt193.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1215678923/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2241897897/10000000000) := sin_encl2 _ (6917/2048) (iadd (-1215678923/5000000000) (-2241897897/10000000000) (imul_py (-2336683257/10000000000) (-1168286243/5000000000) pt193.2 hd19.1 (by norm_num)) (imul_nx (-94674589/10000000000) (94674589/10000000000) pt193.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-974591597/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1939990081/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1215678923/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2241897897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1092511131/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-429968861/2000000000) := imul_px (-1092511131/5000000000) (-429968861/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-545107411/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-496882069/10000000000) := imul_px (-545107411/10000000000) (-496882069/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-116334657/625000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1050441847/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (867944727/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (108621549/250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp197 rp198 h1 h2
  have hx20r : (21392524165442322909/512000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (34244215619005913297/819200000000000000) := imul_nn (21392524165442322909/512000000000000000) (34244215619005913297/819200000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4281501/1048576) (4302691/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8383/2048) (10595/1048576) (by norm_num) hx20
  have hc20r : (-588553331/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5720663177/10000000000) := cos_encl2 _ (8383/2048) (isub (-588553331/1000000000) (-5720663177/10000000000) (imul_py (-1450811591/2500000000) (-5802950123/10000000000) pt196.1 hd20.1 (by norm_num)) (imul_nx (-41143473/5000000000) (41143473/5000000000) pt196.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8202489427/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4042399809/5000000000) := sin_encl2 _ (8383/2048) (iadd (-8202489427/10000000000) (-4042399809/5000000000) (imul_py (-254495387/312500000) (-8143436661/10000000000) pt196.2 hd20.1 (by norm_num)) (imul_nx (-58637043/10000000000) (58637043/10000000000) pt196.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-588553331/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5720663177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8202489427/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4042399809/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1285602899/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-308762571/2500000000) := imul_px (-1285602899/10000000000) (-308762571/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-1791705803/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-872725221/5000000000) := imul_px (-1791705803/10000000000) (-872725221/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-3146957411/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2285492131/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (336014621/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1299705759/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp200 rp201 h1 h2
  have hx21r : (21740934727776236821/512000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (217512099910166887/5120000000000000) := imul_nn (21740934727776236821/512000000000000000) (217512099910166887/5120000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2497523/524288) (2508301/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (9777/2048) (5389/524288) (by norm_num) hx21
  have hc21r : (256177377/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (71757217/1000000000) := cos_encl2 _ (9777/2048) (isub (256177377/5000000000) (71757217/1000000000) (imul_nn (307473609/5000000000) (307489853/5000000000) pt199.1 hd21.1 (by norm_num)) (imul_nx (-6412029/625000000) (6412029/625000000) pt199.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9987393279/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9974223631/10000000000) := sin_encl2 _ (9777/2048) (iadd (-9987393279/10000000000) (-9974223631/10000000000) (imul_py (-1996214417/2000000000) (-399221793/400000000) pt199.2 hd21.1 (by norm_num)) (imul_px (-3160597/5000000000) (3160597/5000000000) pt199.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (256177377/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (71757217/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9987393279/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9974223631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (53943127/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (152906643/10000000000) := imul_nn (53943127/5000000000) (152906643/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2128202349/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2100266697/10000000000) := imul_px (-2128202349/10000000000) (-2100266697/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-3039071157/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-133286593/625000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-112032311/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (499144821/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp203 rp204 h1 h2
  have hx22r : (22073134159425000593/512000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (35333706284349163803/819200000000000000) := imul_nn (22073134159425000593/512000000000000000) (35333706284349163803/819200000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2837695/524288) (2848577/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5553/1024) (5441/524288) (by norm_num) hx22
  have hc22r : (6442823241/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (264020627/400000000) := cos_encl2 _ (5553/1024) (isub (6442823241/10000000000) (264020627/400000000) (imul_nn (203796683/312500000) (326092253/500000000) pt202.1 hd22.1 (by norm_num)) (imul_nx (-15734123/2000000000) (15734123/2000000000) pt202.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3824142817/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7512511513/10000000000) := sin_encl2 _ (5553/1024) (iadd (-3824142817/5000000000) (-7512511513/10000000000) (imul_py (-7580602683/10000000000) (-236881077/312500000) pt202.2 hd22.1 (by norm_num)) (imul_px (-67682951/10000000000) (67682951/10000000000) pt202.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6442823241/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (264020627/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3824142817/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7512511513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (662373571/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (5365859/39062500) := imul_nn (662373571/5000000000) (5365859/39062500) hp22 hc22 (by norm_num)
  have hi22 : (-1591715531/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1544692099/10000000000) := imul_px (-1591715531/10000000000) (-1544692099/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-342864803/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-47432849/625000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-81593791/400000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-522773639/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3413641/16777216) := rpow_mid 23 (by norm_num) rp206 rp207 h1 h2
  have hx23r : (11195282097971659523/256000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (35841834382296367257/819200000000000000) := imul_nn (11195282097971659523/256000000000000000) (35841834382296367257/819200000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6325487/1048576) (6347537/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (1547/256) (11025/1048576) (by norm_num) hx23
  have hc23r : (4843656547/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4868939773/5000000000) := cos_encl2 _ (1547/256) (isub (4843656547/5000000000) (4868939773/5000000000) (imul_nn (9712327881/10000000000) (9712864759/10000000000) pt205.1 hd23.1 (by norm_num)) (imul_nx (-25014787/10000000000) (25014787/10000000000) pt205.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-248125329/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18214997/80000000) := sin_encl2 _ (1547/256) (iadd (-248125329/1000000000) (-18214997/80000000) (imul_py (-2379129711/10000000000) (-594749551/2500000000) pt205.2 hd23.1 (by norm_num)) (imul_px (-102123579/10000000000) (102123579/10000000000) pt205.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4843656547/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4868939773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-248125329/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-18214997/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (973534427/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1981355243/10000000000) := imul_nn (973534427/5000000000) (1981355243/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-504857777/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-457632743/10000000000) := imul_px (-504857777/10000000000) (-457632743/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (232744839/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1222429659/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-318087819/1250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1503180021/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (208791/1048576) := rpow_mid 24 (by norm_num) rp209 rp210 h1 h2
  have hx24r : (22694482402507934141/512000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (36328333334717624333/819200000000000000) := imul_nn (22694482402507934141/512000000000000000) (36328333334717624333/819200000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (359513/1048576) (381863/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (181/512) (11175/1048576) (by norm_num) hx24
  have hc24r : (1168023239/1250000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1883701903/2000000000) := cos_encl2 _ (181/512) (isub (1168023239/1250000000) (1883701903/2000000000) (imul_nn (4690540663/5000000000) (9381614101/10000000000) pt208.1 hd24.1 (by norm_num)) (imul_px (-18447707/5000000000) (18447707/5000000000) pt208.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (168090113/500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1780982207/5000000000) := sin_encl2 _ (181/512) (iadd (168090113/500000000) (1780982207/5000000000) (imul_nn (692357007/2000000000) (3461981639/10000000000) pt208.2 hd24.1 (by norm_num)) (imul_px (-3999311/400000000) (3999311/400000000) pt208.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1168023239/1250000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1883701903/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (168090113/500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1780982207/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1837643029/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1875400563/10000000000) := imul_nn (1837643029/10000000000) (1875400563/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (661137583/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (354626709/5000000000) := imul_nn (661137583/10000000000) (354626709/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (517596967/2500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1548915111/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1883564969/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-793926603/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3272117/16777216) := rpow_mid 25 (by norm_num) rp212 rp213 h1 h2
  have hx25r : (2873249033172134387/64000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (36794969554078670669/819200000000000000) := imul_nn (2873249033172134387/64000000000000000) (36794969554078670669/819200000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (956525/1048576) (978835/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (945/1024) (11155/1048576) (by norm_num) hx25
  have hc25r : (2975163471/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (612031131/1000000000) := cos_encl2 _ (945/1024) (isub (2975163471/5000000000) (612031131/1000000000) (imul_nn (6035148363/10000000000) (6035489889/10000000000) pt211.1 hd25.1 (by norm_num)) (imul_px (-84821421/10000000000) (84821421/10000000000) pt211.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (3954300511/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8037466143/10000000000) := sin_encl2 _ (945/1024) (iadd (3954300511/5000000000) (8037466143/10000000000) (imul_nn (3986403997/5000000000) (7973259171/10000000000) pt211.2 hd25.1 (by norm_num)) (imul_px (-16051743/2500000000) (16051743/2500000000) pt211.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (2975163471/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (612031131/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (3954300511/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8037466143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (573004993/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (23873299/200000000) := imul_nn (573004993/5000000000) (23873299/200000000) hp25 hc25 (by norm_num)
  have hi25 : (152316601/1000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (39189353/250000000) := imul_nn (152316601/1000000000) (39189353/250000000) hp25 hs25 (by norm_num)
  have hS25 : (1608198927/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (1072873793/2500000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-360398959/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (773647517/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (400949/2097152) := rpow_mid 26 (by norm_num) rp215 rp216 h1 h2
  have hx26r : (23266067378004654717/512000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (37243301526133837211/819200000000000000) := imul_nn (23266067378004654717/512000000000000000) (37243301526133837211/819200000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1530119/1048576) (1553145/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3011/2048) (11513/1048576) (by norm_num) hx26
  have hc26r : (178963529/2000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (222672277/2000000000) := cos_encl2 _ (3011/2048) (isub (178963529/2000000000) (222672277/2000000000) (imul_nn (251014813/2500000000) (502059889/5000000000) pt214.1 hd26.1 (by norm_num)) (imul_px (-109241607/10000000000) (109241607/10000000000) pt214.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9937834851/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1245060543/1250000000) := sin_encl2 _ (3011/2048) (iadd (9937834851/10000000000) (1245060543/1250000000) (imul_nn (4974429869/5000000000) (9949459457/10000000000) pt214.2 hd26.1 (by norm_num)) (imul_px (-11024887/10000000000) (11024887/10000000000) pt214.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (178963529/2000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (222672277/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9937834851/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (1245060543/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (168914083/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (212860649/10000000000) := imul_nn (168914083/10000000000) (212860649/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (937978969/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1904318923/10000000000) := imul_nn (937978969/5000000000) (1904318923/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (3385311937/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4504355821/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1515558979/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (66949161/250000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1553223/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (196669/1048576) := rpow_mid 27 (by norm_num) rp218 rp219 h1 h2
  have hx27r : (2941946382516270643/64000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (37674711215305772699/819200000000000000) := imul_nn (2941946382516270643/64000000000000000) (37674711215305772699/819200000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2082063/1048576) (2105073/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (4089/2048) (11505/1048576) (by norm_num) hx27
  have hc27r : (-211514421/500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4030192193/10000000000) := cos_encl2 _ (4089/2048) (isub (-211514421/500000000) (-4030192193/10000000000) (imul_py (-516295577/1250000000) (-4130115997/10000000000) pt217.1 hd27.1 (by norm_num)) (imul_px (-24980951/2500000000) (24980951/2500000000) pt217.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (1812255651/2000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1144057919/1250000000) := sin_encl2 _ (4089/2048) (iadd (1812255651/2000000000) (1144057919/1250000000) (imul_nn (9106596711/10000000000) (142299139/156250000) pt217.2 hd27.1 (by norm_num)) (imul_nx (-5664807/1250000000) (5664807/1250000000) pt217.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-211514421/500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-4030192193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (1812255651/2000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (1144057919/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-793425173/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-149244957/2000000000) := imul_px (-793425173/10000000000) (-149244957/2000000000) hp27 hc27 (by norm_num)
  have hi27 : (1677773689/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (429154829/2500000000) := imul_nn (1677773689/10000000000) (429154829/2500000000) hp27 hs27 (by norm_num)
  have hS27 : (647971691/2500000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (939532759/2500000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (798333167/2500000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (1098646439/2500000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1524585/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (772281/4194304) := rpow_mid 28 (by norm_num) rp221 rp222 h1 h2
  have hx28r : (11897636203577188189/256000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4761303719477880603/102400000000000000) := imul_nn (11897636203577188189/256000000000000000) (4761303719477880603/102400000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (2613931/1048576) (2637141/1048576) hx28r (by norm_num)
  have hd28 := dtrig _ (641/256) (11605/1048576) (by norm_num) hx28
  have hc28r : (-8100641187/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7968372319/10000000000) := cos_encl2 _ (641/256) (isub (-8100641187/10000000000) (-7968372319/10000000000) (imul_py (-1004344099/1250000000) (-4017130357/5000000000) pt220.1 hd28.1 (by norm_num)) (imul_px (-13177679/2000000000) (13177679/2000000000) pt220.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (2932046417/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (755288117/1250000000) := sin_encl2 _ (641/256) (iadd (2932046417/5000000000) (755288117/1250000000) (imul_nn (5953016581/10000000000) (5953381189/10000000000) pt220.2 hd28.1 (by norm_num)) (imul_nx (-88923747/10000000000) (88923747/10000000000) pt220.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-8100641187/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7968372319/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (2932046417/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (755288117/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-1491539783/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-724104697/5000000000) := imul_px (-1491539783/10000000000) (-724104697/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (1065767761/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (1112546277/10000000000) := imul_nn (1065767761/10000000000) (1112546277/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (1100346981/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (1154960821/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (4259100429/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (5507132033/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2994905/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (758641/4194304) := rpow_mid 29 (by norm_num) rp224 rp225 h1 h2
  have hx29r : (3005732440240831931/64000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (307932469060685469/6553600000000000) := imul_nn (3005732440240831931/64000000000000000) (307932469060685469/6553600000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (390837/131072) (393803/131072) hx29r (by norm_num)
  have hd29 := dtrig _ (3065/1024) (1483/131072) (by norm_num) hx29
  have hc29r : (-2476694763/2500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9872681617/10000000000) := cos_encl2 _ (3065/1024) (isub (-2476694763/2500000000) (-9872681617/10000000000) (imul_py (-1978009371/2000000000) (-4944706907/5000000000) pt223.1 hd29.1 (by norm_num)) (imul_px (-16732197/10000000000) (16732197/10000000000) pt223.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (1366847323/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (795370859/5000000000) := sin_encl2 _ (3065/1024) (iadd (1366847323/10000000000) (795370859/5000000000) (imul_nn (1478747191/10000000000) (29576837/200000000) pt223.2 hd29.1 (by norm_num)) (imul_nx (-27974967/2500000000) (27974967/2500000000) pt223.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-2476694763/2500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9872681617/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (1366847323/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (795370859/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-1791879837/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-35247497/200000000) := imul_px (-1791879837/10000000000) (-35247497/200000000) hp29 hc29 (by norm_num)
  have hi29 : (48799251/2000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (35965499/1250000000) := imul_nn (48799251/2000000000) (35965499/1250000000) hp29 hs29 (by norm_num)
  have hS29 : (-86441607/1250000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (68443349/1250000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (1125774171/2500000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (231794241/400000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2943397/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2982769/16777216) := rpow_mid 30 (by norm_num) rp227 rp228 h1 h2
  have hx30r : (24287950502442693469/512000000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (38879087269790404567/819200000000000000) := imul_nn (24287950502442693469/512000000000000000) (38879087269790404567/819200000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (3622915/1048576) (3646461/1048576) hx30r (by norm_num)
  have hd30 := dtrig _ (7099/2048) (11773/1048576) (by norm_num) hx30
  have hc30r : (-9513234423/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4720498019/5000000000) := cos_encl2 _ (7099/2048) (isub (-9513234423/10000000000) (-4720498019/5000000000) (imul_py (-947741391/1000000000) (-9476816551/10000000000) pt226.1 hd30.1 (by norm_num)) (imul_nx (-35820513/10000000000) (35820513/10000000000) pt226.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-3296804521/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1541893029/5000000000) := sin_encl2 _ (7099/2048) (iadd (-3296804521/10000000000) (-1541893029/5000000000) (imul_py (-638079167/2000000000) (-398774343/1250000000) pt226.2 hd30.1 (by norm_num)) (imul_nx (-53204343/5000000000) (53204343/5000000000) pt226.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-9513234423/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-4720498019/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-3296804521/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1541893029/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-1691328331/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-414082399/2500000000) := imul_px (-1691328331/10000000000) (-414082399/2500000000) hp30 hc30 (by norm_num)
  have hi30 : (-146532153/2500000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-270509917/5000000000) := imul_px (-146532153/2500000000) (-270509917/5000000000) hp30 hs30 (by norm_num)
  have hS30 : (-2382861187/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-277195701/2500000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (489621009/1250000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (5253836191/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1447211/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (1466757/8388608) := rpow_mid 31 (by norm_num) rp230 rp231 h1 h2
  have hx31r : (24522102627221665059/512000000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (1226684616702500459/25600000000000000) := imul_nn (24522102627221665059/512000000000000000) (1226684616702500459/25600000000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (4102479/1048576) (4126385/1048576) hx31r (by norm_num)
  have hd31 := dtrig _ (2009/512) (11953/1048576) (by norm_num) hx31
  have hc31r : (-3586872847/5000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-280503419/400000000) := cos_encl2 _ (2009/512) (isub (-3586872847/5000000000) (-280503419/400000000) (imul_py (-354669801/500000000) (-7092935149/10000000000) pt229.1 hd31.1 (by norm_num)) (imul_nx (-40174837/5000000000) (40174837/5000000000) pt229.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-7129528407/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-348367569/500000000) := sin_encl2 _ (2009/512) (iadd (-7129528407/10000000000) (-348367569/500000000) (imul_py (-1762167219/2500000000) (-7048210911/10000000000) pt229.2 hd31.1 (by norm_num)) (imul_nx (-80859531/10000000000) (80859531/10000000000) pt229.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-3586872847/5000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-280503419/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-7129528407/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-348367569/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-1254337039/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-75613639/625000000) := imul_px (-1254337039/10000000000) (-75613639/625000000) hp31 hc31 (by norm_num)
  have hi31 : (-1246605599/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1202014393/10000000000) := imul_px (-1246605599/10000000000) (-1202014393/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-1818599113/5000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-579650257/2500000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (2670362473/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (2025910899/5000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2847777/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1443299/8388608) := rpow_mid 32 (by norm_num) rp232 rp233 h1 h2
  have hx32r : (24748820081886080839/512000000000000000) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (39616827104913990099/819200000000000000) := imul_nn (24748820081886080839/512000000000000000) (39616827104913990099/819200000000000000) hT hL32 (by norm_num)
  have hx32 := ared 7 (4566797/1048576) (4590835/1048576) hx32r (by norm_num)
  have hd32 := dtrig _ (8943/2048) (12019/1048576) (by norm_num) hx32
  have hc32r : (-3496298441/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-410049157/1250000000) := cos_encl2 _ (8943/2048) (isub (-3496298441/10000000000) (-410049157/1250000000) (imul_py (-677691429/2000000000) (-423529319/1250000000) pt175.1 hd32.1 (by norm_num)) (imul_nx (-6740081/625000000) (6740081/625000000) pt175.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32r : (-7557807/8000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9368962273/10000000000) := sin_encl2 _ (8943/2048) (iadd (-7557807/8000000) (-9368962273/10000000000) (imul_py (-9408419537/10000000000) (-4703900743/5000000000) pt175.2 hd32.1 (by norm_num)) (imul_nx (-38839213/10000000000) (38839213/10000000000) pt175.1 hd32.2 (by norm_num)) (by norm_num))
  have hc32 : (-3496298441/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-410049157/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc32r; exact hc32r
  have hs32 : (-7557807/8000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-9368962273/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs32r; exact hs32r
  have hr32 : (-601554399/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-556816367/10000000000) := imul_px (-601554399/10000000000) (-556816367/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-1625444783/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-397573639/2500000000) := imul_px (-1625444783/10000000000) (-397573639/2500000000) hp32 hs32 (by norm_num)
  have hS32 : (-33910021/80000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-575083479/2000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (104491769/1000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (1230763621/5000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1401643/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (1420921/8388608) := rpow_mid 33 (by norm_num) rp235 rp236 h1 h2
  have hx33r : (6242140124106341003/128000000000000000) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (39968577935133655073/819200000000000000) := imul_nn (6242140124106341003/128000000000000000) (39968577935133655073/819200000000000000) hT hL33 (by norm_num)
  have hx33 := ared 7 (5016719/1048576) (5041009/1048576) hx33r (by norm_num)
  have hd33 := dtrig _ (4911/1024) (12145/1048576) (by norm_num) hx33
  have hc33r : (179662053/2500000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (949544389/10000000000) := cos_encl2 _ (4911/1024) (isub (179662053/2500000000) (949544389/10000000000) (imul_nn (33362733/400000000) (208531069/2500000000) pt234.1 hd33.1 (by norm_num)) (imul_nx (-115420113/10000000000) (115420113/10000000000) pt234.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33r : (-9974812253/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-622176347/625000000) := sin_encl2 _ (4911/1024) (iadd (-9974812253/10000000000) (-622176347/625000000) (imul_py (-9965151113/10000000000) (-2491120673/2500000000) pt234.2 hd33.1 (by norm_num)) (imul_px (-483057/500000000) (483057/500000000) pt234.1 hd33.2 (by norm_num)) (by norm_num))
  have hc33 : (179662053/2500000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (949544389/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc33r; exact hc33r
  have hs33 : (-9974812253/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-622176347/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs33r; exact hs33r
  have hr33 : (60039057/5000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (8042023/500000000) := imul_nn (60039057/5000000000) (8042023/500000000) hp33 hc33 (by norm_num)
  have hi33 : (-1689603353/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-831669923/5000000000) := imul_px (-1689603353/10000000000) (-831669923/5000000000) hp33 hs33 (by norm_num)
  have hS33 : (-4118674511/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-542915387/2000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (-644685663/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (199546849/2500000000) := SI_step 32 hI32 hi33 (by norm_num)
  have e1 := imul_nx (1325477019/10000000000) (2027160111/10000000000) hM hS33 (by norm_num)
  have e2 := imul_px (-562240739/625000000) (69611207/62500000) hT hI33 (by norm_num)
  have e3 := icmul (1981288881/5000000000) (265386759/500000000) (((33:ℕ)):ℝ) (by positivity) hr33 (by norm_num)
  have hPR : (-3707797043/10000000000) ≤ PRe 33 σ t ∧ PRe 33 σ t ≤ (18472688411/10000000000) := iadd (-3707797043/10000000000) (18472688411/10000000000) (iadd (-1534074961/2000000000) (13164953231/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-28735698447/5000000000) (-37860925571/10000000000) hT hS33 (by norm_num)
  have f2 := imul_nx (-392857859/10000000000) (12692249/400000000) hM hI33 (by norm_num)
  have f3 := icmul (-55756910649/10000000000) (-27445107459/5000000000) (((33:ℕ)):ℝ) (by positivity) hi33 (by norm_num)
  have hPI : (-2898488201/10000000000) ≤ PIm 33 σ t ∧ PIm 33 σ t ≤ (18288842937/10000000000) := isub (-2898488201/10000000000) (18288842937/10000000000) (isub (-57788703119/10000000000) (-292719279/78125000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (131/256) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-4947729/625000000) (-58631891/10000000000) hM hr33 (by norm_num)
  have u2 := imul_px (-368382567/156250000) (-724970083/312500000) hT hi33 (by norm_num)
  have hY := iadd (-1478477997/625000000) (-23257674547/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1674761351/10000000000) (2244344847/10000000000) hT hr33 (by norm_num)
  have v2 := imul_nx (812177659/10000000000) (831601651/10000000000) hM hi33 (by norm_num)
  have hYI := isub (8431597/100000000) (358041797/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-2518615723/10000000000) (-1239776611/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-243702498153/1250000000) (-389548347473/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2179260253/10000000000) (1635217667/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-1254311101/400000000) (-11694057719/5000000000) hw hr33 (by norm_num)
  have g2 := imul_px (-552573851/10000000000) (-362485041/10000000000) hwi hi33 (by norm_num)
  have hZ := iadd (-1994396961/625000000) (-23750600479/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (13084073/5000000000) (52601833/10000000000) hwi hr33 (by norm_num)
  have g4 := imul_nx (323975644147/10000000000) (82352111603/2500000000) hw hi33 (by norm_num)
  have hZI := isub (-164691139133/5000000000) (-161961521157/5000000000) g3 g4 (by norm_num)
  have hPR2 : (3920229267/5000000000) ≤ PRe2 33 σ t ∧ PRe2 33 σ t ≤ (7560134031/2500000000) := PRe2_encl 33 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-177853809/400000000) ≤ PIm2 33 σ t ∧ PIm2 33 σ t ≤ (17049275607/10000000000) := PIm2_encl 33 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3920229267/5000000000)^2 ≤ PRe2 33 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 33 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 33 σ t (65/128) (131/256) (57155/4096) (1420921/8388608) (3920229267/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp33.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (57155/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (57155/4096) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp237 rp238 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3961682710495446727/409600000000000000) := imul_nn (2474882008185959487/256000000000000000) (3961682710495446727/409600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1774359/524288) (1776873/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (867/256) (1257/524288) (by norm_num) hx2
  have hc2r : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9695221123/10000000000) := cos_encl2 _ (867/256) (isub (-970688563/1000000000) (-9695221123/10000000000) (imul_py (-4850533659/5000000000) (-1940207887/2000000000) pt142.1 hd2.1 (by norm_num)) (imul_nx (-727289/1250000000) (727289/1250000000) pt142.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240352089/1000000000) := sin_encl2 _ (867/256) (iadd (-306255651/1250000000) (-240352089/1000000000) (imul_py (-2426786537/10000000000) (-2426779561/10000000000) pt142.2 hd2.1 (by norm_num)) (imul_nx (-23258671/10000000000) (23258671/10000000000) pt142.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9695221123/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-240352089/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-851034831/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3390853719/5000000000) := imul_px (-851034831/1250000000) (-3390853719/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-859214331/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-210154767/1250000000) := imul_px (-859214331/5000000000) (-210154767/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (398965169/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1609146281/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-859214331/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-210154767/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp239 rp240 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12558237071775327569/819200000000000000) := imul_nn (3922595176686159049/256000000000000000) (12558237071775327569/819200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (361237/131072) (362219/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (1413/512) (491/131072) (by norm_num) hx3
  have hc3r : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9265830587/10000000000) := cos_encl2 _ (1413/512) (isub (-74350499/80000000) (-9265830587/10000000000) (imul_py (-9279854037/10000000000) (-371191557/400000000) pt145.1 hd3.1 (by norm_num)) (imul_px (-6979169/5000000000) (6979169/5000000000) pt145.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (37609281/100000000) := sin_encl2 _ (1413/512) (iadd (92284417/250000000) (37609281/100000000) (imul_nn (3726139317/10000000000) (3726165463/10000000000) pt145.2 hd3.1 (by norm_num)) (imul_nx (-34762637/10000000000) (34762637/10000000000) pt145.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9265830587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (37609281/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5297148371/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1051716277/2000000000) := imul_px (-5297148371/10000000000) (-1051716277/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2094944917/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (535899407/2500000000) := imul_nn (2094944917/10000000000) (535899407/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-2105427019/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-2040288823/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (75303251/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (115589873/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp241 rp242 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (792336542098581809/40960000000000000) := imul_nn (4949764016375239539/256000000000000000) (792336542098581809/40960000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (509039/1048576) (519057/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (251/512) (5009/1048576) (by norm_num) hx4
  have hc4r : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8844716779/10000000000) := cos_encl2 _ (251/512) (isub (8799633191/10000000000) (8844716779/10000000000) (imul_nn (1764424931/2000000000) (1764445063/2000000000) pt148.1 hd4.1 (by norm_num)) (imul_px (-2811433/1250000000) (2811433/1250000000) pt148.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1187617523/2500000000) := sin_encl2 _ (251/512) (iadd (1166532407/2500000000) (1187617523/2500000000) (imul_nn (4708272999/10000000000) (4708326721/10000000000) pt148.2 hd4.1 (by norm_num)) (imul_px (-42143371/10000000000) (42143371/10000000000) pt148.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8844716779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1187617523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1076384081/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (870219199/2000000000) := imul_nn (1076384081/2500000000) (870219199/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (228307137/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1168480117/5000000000) := imul_nn (228307137/1000000000) (1168480117/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (440021861/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (577701793/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (21276701/80000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1399659863/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp243 rp244 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1839748477704437069/81920000000000000) := imul_nn (11492996132685245547/512000000000000000) (1839748477704437069/81920000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3772461/1048576) (3783635/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7379/2048) (5587/1048576) (by norm_num) hx5
  have hc5r : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8930296553/10000000000) := cos_encl2 _ (7379/2048) (isub (-561116831/625000000) (-8930296553/10000000000) (imul_py (-2238536619/2500000000) (-8954019373/10000000000) pt151.1 hd5.1 (by norm_num)) (imul_nx (-1186141/500000000) (1186141/500000000) pt151.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404559583/10000000000) := sin_encl2 _ (7379/2048) (iadd (-1125010341/2500000000) (-4404559583/10000000000) (imul_py (-2226166037/5000000000) (-4452268873/10000000000) pt151.2 hd5.1 (by norm_num)) (imul_nx (-4770929/1000000000) (4770929/1000000000) pt151.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8930296553/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4404559583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-985002647/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-60852631/156250000) := imul_px (-985002647/2500000000) (-60852631/156250000) hp5 hc5 (by norm_num)
  have hi5 : (-1974879567/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-384172203/2000000000) := imul_px (-1974879567/10000000000) (-384172203/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1739901283/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-395940303/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (342354029/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (878458711/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp245 rp246 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4096320498551214059/163840000000000000) := imul_nn (12794954369750871061/512000000000000000) (4096320498551214059/163840000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (100607/16384) (100801/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (3147/512) (97/16384) (by norm_num) hx6
  have hc6r : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9914777763/10000000000) := cos_encl2 _ (3147/512) (isub (4949233997/5000000000) (9914777763/10000000000) (imul_nn (9906536067/10000000000) (990670969/1000000000) pt154.1 hd6.1 (by norm_num)) (imul_nx (-8068073/10000000000) (8068073/10000000000) pt154.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-260816009/2000000000) := sin_encl2 _ (3147/512) (iadd (-568563/4000000) (-260816009/2000000000) (imul_py (-272551143/2000000000) (-136273183/1000000000) pt154.2 hd6.1 (by norm_num)) (imul_px (-11730357/2000000000) (11730357/2000000000) pt154.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9914777763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-260816009/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3929466561/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (396358837/1000000000) := imul_nn (3929466561/10000000000) (396358837/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-568230007/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-64711263/1250000000) := imul_px (-568230007/10000000000) (-64711263/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (1094782639/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1189913579/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (116478051/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (360768607/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp247 rp248 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (5560924728465366981/204800000000000000) := imul_nn (13895744374397320439/512000000000000000) (5560924728465366981/204800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2104625/1048576) (2118351/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1031/512) (6863/1048576) (by norm_num) hx7
  have hc7r : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2113082797/5000000000) := cos_encl2 _ (1031/512) (isub (-543066221/1250000000) (-2113082797/5000000000) (imul_py (-535674197/1250000000) (-2142650893/5000000000) pt157.1 hd7.1 (by norm_num)) (imul_px (-924003/156250000) (924003/156250000) pt157.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9063279337/10000000000) := sin_encl2 _ (1031/512) (iadd (4503494717/5000000000) (9063279337/10000000000) (imul_nn (4517518811/5000000000) (9035231149/10000000000) pt157.2 hd7.1 (by norm_num)) (imul_nx (-7012047/2500000000) (7012047/2500000000) pt157.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2113082797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9063279337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-802528443/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-48421997/312500000) := imul_px (-802528443/5000000000) (-48421997/312500000) hp7 hc7 (by norm_num)
  have hi7 : (825592667/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3348366723/10000000000) := imul_nn (825592667/2500000000) (3348366723/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (73063549/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (415161627/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3418848719/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (370913533/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp249 rp250 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (23770096262952390337/819200000000000000) := imul_nn (14849292049129032041/512000000000000000) (23770096262952390337/819200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1014349/262144) (1018035/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7939/2048) (1843/262144) (by norm_num) hx8
  have hc8r : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1474368463/2000000000) := cos_encl2 _ (7939/2048) (isub (-7466303427/10000000000) (-1474368463/2000000000) (imul_py (-148383291/200000000) (-927372649/1250000000) pt160.1 hd8.1 (by norm_num)) (imul_nx (-47138877/10000000000) (47138877/10000000000) pt160.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3326298661/5000000000) := sin_encl2 _ (7939/2048) (iadd (-675708371/1000000000) (-3326298661/5000000000) (imul_py (-6704923369/10000000000) (-6704757663/10000000000) pt160.2 hd8.1 (by norm_num)) (imul_nx (-52160341/10000000000) (52160341/10000000000) pt160.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1474368463/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3326298661/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-515237817/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-252301647/1000000000) := imul_px (-515237817/2000000000) (-252301647/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1165739209/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-455370907/2000000000) := imul_px (-1165739209/5000000000) (-455370907/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1991680693/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-52896663/312500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1087370301/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (286456159/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp251 rp252 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (25116474143540515841/819200000000000000) := imul_nn (3922595176687815761/128000000000000000) (25116474143540515841/819200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5780307/1048576) (5796013/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11305/2048) (7853/1048576) (by norm_num) hx9
  have hc9r : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3639140221/5000000000) := cos_encl2 _ (11305/2048) (isub (7174545121/10000000000) (3639140221/5000000000) (imul_nn (144526229/200000000) (7226514113/10000000000) pt163.1 hd9.1 (by norm_num)) (imul_nx (-51766329/10000000000) (51766329/10000000000) pt163.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857811887/10000000000) := sin_encl2 _ (11305/2048) (iadd (-6966247417/10000000000) (-6857811887/10000000000) (imul_py (-276485063/400000000) (-6911932729/10000000000) pt163.2 hd9.1 (by norm_num)) (imul_px (-27060421/5000000000) (27060421/5000000000) pt163.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3639140221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6857811887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1155401419/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2364423317/10000000000) := imul_nn (1155401419/5000000000) (2364423317/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-113152811/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2208788279/10000000000) := imul_px (-113152811/500000000) (-2208788279/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (63824429/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (671730101/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1175685919/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-194126871/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp253 rp254 h1 h2
  have hx10r : (1644276014906379851/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13160425099012568139/409600000000000000) := imul_nn (1644276014906379851/51200000000000000) (13160425099012568139/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (366391/524288) (374473/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1447/2048) (4041/524288) (by norm_num) hx10
  have hc10r : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3828072921/5000000000) := cos_encl2 _ (1447/2048) (isub (3777921611/5000000000) (3828072921/5000000000) (imul_nn (7605881567/10000000000) (7606107497/10000000000) pt166.1 hd10.1 (by norm_num)) (imul_px (-10007669/2000000000) (10007669/2000000000) pt166.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (818838351/1250000000) := sin_encl2 _ (1447/2048) (iadd (6433264363/10000000000) (818838351/1250000000) (imul_nn (3245944583/5000000000) (1298416401/2000000000) pt166.2 hd10.1 (by norm_num)) (imul_px (-58624803/10000000000) (58624803/10000000000) pt166.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3828072921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (818838351/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2304929907/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (147289467/625000000) := imul_nn (2304929907/10000000000) (147289467/625000000) hp10 hc10 (by norm_num)
  have hi10 : (392496853/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1008183631/5000000000) := imul_nn (392496853/2000000000) (1008183631/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (656013013/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3028361573/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (393399173/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (619929889/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp255 rp256 h1 h2
  have hx11r : (8561685071523238097/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (27410340863368375353/819200000000000000) := imul_nn (8561685071523238097/256000000000000000) (27410340863368375353/819200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2126671/1048576) (2143409/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2085/1024) (8369/1048576) (by norm_num) hx11
  have hc11r : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4415765883/10000000000) := cos_encl2 _ (2085/1024) (isub (-113964047/250000000) (-4415765883/10000000000) (imul_py (-4487235343/10000000000) (-224354621/500000000) pt169.1 hd11.1 (by norm_num)) (imul_px (-71326537/10000000000) (71326537/10000000000) pt169.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4486260123/5000000000) := sin_encl2 _ (2085/1024) (iadd (8900607657/10000000000) (4486260123/5000000000) (imul_nn (8936421631/10000000000) (279272071/312500000) pt169.2 hd11.1 (by norm_num)) (imul_nx (-17906987/5000000000) (17906987/5000000000) pt169.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4415765883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4486260123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-668186849/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-641220987/5000000000) := imul_px (-668186849/5000000000) (-641220987/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (323118151/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1315177941/5000000000) := imul_nn (323118151/1250000000) (1315177941/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (643839177/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1745919599/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1685871777/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (193510783/500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp257 rp258 h1 h2
  have hx12r : (17744718386129416883/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (28404967913736835883/819200000000000000) := imul_nn (17744718386129416883/512000000000000000) (28404967913736835883/819200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3399193/1048576) (3416551/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (13/4) (8679/1048576) (by norm_num) hx12
  have hc12r : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4966000493/5000000000) := cos_encl2 _ (13/4) (isub (-9950252007/10000000000) (-4966000493/5000000000) (imul_py (-9941296761/10000000000) (-1242619529/1250000000) pt172.1 hd12.1 (by norm_num)) (imul_nx (-4477623/5000000000) (4477623/5000000000) pt172.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249907693/2500000000) := sin_encl2 _ (13/4) (iadd (-1164234857/10000000000) (-249907693/2500000000) (imul_py (-540975673/5000000000) (-1081914283/10000000000) pt172.2 hd12.1 (by norm_num)) (imul_nx (-82283511/10000000000) (82283511/10000000000) pt172.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4966000493/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-249907693/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1394976887/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2757932633/10000000000) := imul_px (-1394976887/5000000000) (-2757932633/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-163220059/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-138789471/5000000000) := imul_px (-163220059/5000000000) (-138789471/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-75113771/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-506006517/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (761325859/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1796318359/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp259 rp260 h1 h2
  have hx13r : (18316303361626137459/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2931993610515303733/81920000000000000) := imul_nn (18316303361626137459/512000000000000000) (2931993610515303733/81920000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4569799/1048576) (4587833/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8943/2048) (9017/1048576) (by norm_num) hx13
  have hc13r : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-826856553/2500000000) := cos_encl2 _ (8943/2048) (isub (-433670349/1250000000) (-826856553/2500000000) (imul_py (-677691429/2000000000) (-3388331859/10000000000) pt175.1 hd13.1 (by norm_num)) (imul_nx (-80905647/10000000000) (80905647/10000000000) pt175.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9378933373/10000000000) := sin_encl2 _ (8943/2048) (iadd (-4718778917/5000000000) (-9378933373/10000000000) (imul_py (-9408419537/10000000000) (-940807167/1000000000) pt175.2 hd13.1 (by norm_num)) (imul_nx (-29138297/10000000000) (29138297/10000000000) pt175.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-826856553/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9378933373/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-186747251/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-220319467/2500000000) := imul_px (-186747251/2000000000) (-220319467/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1270001213/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2499056933/10000000000) := imul_px (-1270001213/5000000000) (-2499056933/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-97440467/400000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-946645451/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (50530101/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (218715957/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp261 rp262 h1 h2
  have hx14r : (235568854884698239/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3770883041855279189/102400000000000000) := imul_nn (235568854884698239/6400000000000000) (3770883041855279189/102400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5653577/1048576) (5671863/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2765/512) (9143/1048576) (by norm_num) hx14
  have hc14r : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6417306033/10000000000) := cos_encl2 _ (2765/512) (isub (125646927/200000000) (6417306033/10000000000) (imul_nn (793713187/1250000000) (6349946887/10000000000) pt178.1 hd14.1 (by norm_num)) (imul_nx (-33679573/5000000000) (33679573/5000000000) pt178.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383475167/500000000) := sin_encl2 _ (2765/512) (iadd (-7780533027/10000000000) (-383475167/500000000) (imul_py (-3862582509/5000000000) (-7724871349/10000000000) pt178.2 hd14.1 (by norm_num)) (imul_px (-55368009/10000000000) (55368009/10000000000) pt178.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6417306033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-383475167/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1611199821/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (831433971/5000000000) := imul_nn (1611199821/10000000000) (831433971/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-403222127/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1966956567/10000000000) := imul_px (-403222127/2000000000) (-1966956567/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-412405927/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-2880287/125000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-12086477/80000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-436688391/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp263 rp264 h1 h2
  have hx15r : (19338186486064176211/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (120920788471912429/3200000000000000) := imul_nn (19338186486064176211/512000000000000000) (120920788471912429/3200000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (73963/1048576) (92949/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (163/2048) (9493/1048576) (by norm_num) hx15
  have hc15r : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246942731/1250000000) := cos_encl2 _ (163/2048) (isub (9960737643/10000000000) (1246942731/1250000000) (imul_nn (9967935491/10000000000) (1246043/1250000) pt181.1 hd15.1 (by norm_num)) (imul_px (-899731/1250000000) (899731/1250000000) pt181.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (885304143/10000000000) := sin_encl2 _ (163/2048) (iadd (176195033/2500000000) (885304143/10000000000) (imul_nn (397512923/5000000000) (795058429/10000000000) pt181.2 hd15.1 (by norm_num)) (imul_px (-45122857/5000000000) (45122857/5000000000) pt181.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1246942731/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (885304143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2465296839/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2495219719/10000000000) := imul_nn (2465296839/10000000000) (2495219719/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (43608523/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (6920139/312500000) := imul_nn (43608523/2500000000) (6920139/312500000) hp15 hs15 (by norm_num)
  have hS15 : (328096997/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2264796759/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1336375533/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-325966167/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp265 rp266 h1 h2
  have hx16r : (9899528032753785361/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (7923365420983291839/204800000000000000) := imul_nn (9899528032753785361/256000000000000000) (7923365420983291839/204800000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (127239/131072) (129657/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (2007/2048) (1209/131072) (by norm_num) hx16
  have hc16r : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5646991233/10000000000) := cos_encl2 _ (2007/2048) (isub (2746773573/5000000000) (5646991233/10000000000) (imul_nn (1114030141/2000000000) (2785193837/5000000000) pt184.1 hd16.1 (by norm_num)) (imul_px (-76603559/10000000000) (76603559/10000000000) pt184.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8356245821/10000000000) := sin_encl2 _ (2007/2048) (iadd (515820669/625000000) (8356245821/10000000000) (imul_nn (1660902323/2000000000) (830486491/1000000000) pt184.2 hd16.1 (by norm_num)) (imul_px (-51380911/10000000000) (51380911/10000000000) pt184.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5646991233/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8356245821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (328789737/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1366616217/10000000000) := imul_nn (328789737/2500000000) (1366616217/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (987902571/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2022277099/10000000000) := imul_nn (987902571/5000000000) (2022277099/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2955643933/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (226963311/625000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (639429609/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (274068953/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp267 rp268 h1 h2
  have hx17r : (5057994122474681479/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (32386461735916835841/819200000000000000) := imul_nn (5057994122474681479/128000000000000000) (32386461735916835841/819200000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (238055/131072) (240537/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3739/2048) (1241/131072) (by norm_num) hx17
  have hc17r : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1214814183/5000000000) := cos_encl2 _ (3739/2048) (isub (-2612985009/10000000000) (-1214814183/5000000000) (imul_py (-504272639/2000000000) (-126062509/500000000) pt187.1 hd17.1 (by norm_num)) (imul_px (-45810907/5000000000) (45810907/5000000000) pt187.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (388031589/400000000) := sin_encl2 _ (3739/2048) (iadd (2413152763/2500000000) (388031589/400000000) (imul_nn (9676483517/10000000000) (483845863/500000000) pt187.2 hd17.1 (by norm_num)) (imul_nx (-4774493/2000000000) (4774493/2000000000) pt187.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1214814183/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (388031589/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-306523243/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-281876779/5000000000) := imul_px (-306523243/5000000000) (-281876779/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (279965339/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1137977261/5000000000) := imul_nn (279965339/1250000000) (1137977261/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2342597447/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1533829709/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2879152321/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3646299287/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3822731/16777216) := rpow_mid 18 (by norm_num) rp269 rp270 h1 h2
  have hx18r : (2580018090391224323/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1651991978226064643/40960000000000000) := imul_nn (2580018090391224323/64000000000000000) (1651991978226064643/40960000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2740309/1048576) (2760619/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1343/512) (10155/1048576) (by norm_num) hx18
  have hc18r : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-172740053/200000000) := cos_encl2 _ (1343/512) (isub (-1746681351/2000000000) (-172740053/200000000) (imul_py (-2171352089/2500000000) (-8685001049/10000000000) pt190.1 hd18.1 (by norm_num)) (imul_px (-47998399/10000000000) (47998399/10000000000) pt190.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5040290499/10000000000) := sin_encl2 _ (1343/512) (iadd (76122333/156250000) (5040290499/10000000000) (imul_nn (2477971847/5000000000) (4956176117/10000000000) pt190.2 hd18.1 (by norm_num)) (imul_nx (-42057191/5000000000) (42057191/5000000000) pt190.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-172740053/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (5040290499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1989928767/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-486466463/2500000000) := imul_px (-1989928767/10000000000) (-486466463/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (34299827/312500000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1148442909/10000000000) := imul_nn (34299827/312500000) (1148442909/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (8816717/250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (560896783/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (795349357/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1198685549/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (232401/1048576) := rpow_mid 19 (by norm_num) rp271 rp272 h1 h2
  have hx19r : (21026238750220828359/512000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (4207235246357727227/102400000000000000) := imul_nn (21026238750220828359/512000000000000000) (4207235246357727227/102400000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1765647/524288) (1775857/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6917/2048) (5105/524288) (by norm_num) hx19
  have hc19r : (-974591597/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1939990081/2000000000) := cos_encl2 _ (6917/2048) (isub (-974591597/1000000000) (-1939990081/2000000000) (imul_py (-194463273/200000000) (-388908109/400000000) pt193.1 hd19.1 (by norm_num)) (imul_nx (-71101/31250000) (71101/31250000) pt193.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1215678923/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2241897897/10000000000) := sin_encl2 _ (6917/2048) (iadd (-1215678923/5000000000) (-2241897897/10000000000) (imul_py (-2336683257/10000000000) (-1168286243/5000000000) pt193.2 hd19.1 (by norm_num)) (imul_nx (-94674589/10000000000) (94674589/10000000000) pt193.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-974591597/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1939990081/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1215678923/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2241897897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2160034769/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1062629559/5000000000) := imul_px (-2160034769/10000000000) (-1062629559/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-134718417/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-19647993/400000000) := imul_px (-134718417/2500000000) (-19647993/400000000) hp19 hs19 (by norm_num)
  have hS19 : (-1807366089/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-62716597/625000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3437873117/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4303542371/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1811043/8388608) := rpow_mid 20 (by norm_num) rp273 rp274 h1 h2
  have hx20r : (21392524165442322909/512000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (34244215619005913297/819200000000000000) := imul_nn (21392524165442322909/512000000000000000) (34244215619005913297/819200000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4281501/1048576) (4302691/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8383/2048) (10595/1048576) (by norm_num) hx20
  have hc20r : (-588553331/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5720663177/10000000000) := cos_encl2 _ (8383/2048) (isub (-588553331/1000000000) (-5720663177/10000000000) (imul_py (-1450811591/2500000000) (-5802950123/10000000000) pt196.1 hd20.1 (by norm_num)) (imul_nx (-41143473/5000000000) (41143473/5000000000) pt196.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8202489427/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4042399809/5000000000) := sin_encl2 _ (8383/2048) (iadd (-8202489427/10000000000) (-4042399809/5000000000) (imul_py (-254495387/312500000) (-8143436661/10000000000) pt196.2 hd20.1 (by norm_num)) (imul_nx (-58637043/10000000000) (58637043/10000000000) pt196.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-588553331/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5720663177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8202489427/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4042399809/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1270646323/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-76292613/625000000) := imul_px (-1270646323/10000000000) (-76292613/625000000) hp20 hc20 (by norm_num)
  have hi20 : (-442715319/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1725144011/10000000000) := imul_px (-442715319/2500000000) (-1725144011/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-769503103/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-13900921/62500000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1667011841/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (64459959/250000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1766387/8388608) := rpow_mid 21 (by norm_num) rp275 rp276 h1 h2
  have hx21r : (21740934727776236821/512000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (217512099910166887/5120000000000000) := imul_nn (21740934727776236821/512000000000000000) (217512099910166887/5120000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2497523/524288) (2508301/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (9777/2048) (5389/524288) (by norm_num) hx21
  have hc21r : (256177377/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (71757217/1000000000) := cos_encl2 _ (9777/2048) (isub (256177377/5000000000) (71757217/1000000000) (imul_nn (307473609/5000000000) (307489853/5000000000) pt199.1 hd21.1 (by norm_num)) (imul_nx (-6412029/625000000) (6412029/625000000) pt199.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9987393279/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9974223631/10000000000) := sin_encl2 _ (9777/2048) (iadd (-9987393279/10000000000) (-9974223631/10000000000) (imul_py (-1996214417/2000000000) (-399221793/400000000) pt199.2 hd21.1 (by norm_num)) (imul_px (-3160597/5000000000) (3160597/5000000000) pt199.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (256177377/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (71757217/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9987393279/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9974223631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (106610773/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (30219797/2000000000) := imul_nn (106610773/10000000000) (30219797/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-5257607/25000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-207543639/1000000000) := imul_px (-5257607/25000000) (-207543639/1000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2971401639/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-16584387/80000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-436030959/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (50296197/1000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (862417/4194304) := rpow_mid 22 (by norm_num) rp277 rp278 h1 h2
  have hx22r : (22073134159425000593/512000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (35333706284349163803/819200000000000000) := imul_nn (22073134159425000593/512000000000000000) (35333706284349163803/819200000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2837695/524288) (2848577/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5553/1024) (5441/524288) (by norm_num) hx22
  have hc22r : (6442823241/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (264020627/400000000) := cos_encl2 _ (5553/1024) (isub (6442823241/10000000000) (264020627/400000000) (imul_nn (203796683/312500000) (326092253/500000000) pt202.1 hd22.1 (by norm_num)) (imul_nx (-15734123/2000000000) (15734123/2000000000) pt202.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3824142817/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7512511513/10000000000) := sin_encl2 _ (5553/1024) (iadd (-3824142817/5000000000) (-7512511513/10000000000) (imul_py (-7580602683/10000000000) (-236881077/312500000) pt202.2 hd22.1 (by norm_num)) (imul_px (-67682951/10000000000) (67682951/10000000000) pt202.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6442823241/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (264020627/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3824142817/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7512511513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (261769571/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1357173187/10000000000) := imul_nn (261769571/2000000000) (1357173187/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-786305851/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1526153087/10000000000) := imul_px (-786305851/5000000000) (-1526153087/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-207819223/1250000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-178968797/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2008642661/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1023191117/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3372085/16777216) := rpow_mid 23 (by norm_num) rp279 rp280 h1 h2
  have hx23r : (11195282097971659523/256000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (35841834382296367257/819200000000000000) := imul_nn (11195282097971659523/256000000000000000) (35841834382296367257/819200000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6325487/1048576) (6347537/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (1547/256) (11025/1048576) (by norm_num) hx23
  have hc23r : (4843656547/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4868939773/5000000000) := cos_encl2 _ (1547/256) (isub (4843656547/5000000000) (4868939773/5000000000) (imul_nn (9712327881/10000000000) (9712864759/10000000000) pt205.1 hd23.1 (by norm_num)) (imul_nx (-25014787/10000000000) (25014787/10000000000) pt205.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-248125329/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18214997/80000000) := sin_encl2 _ (1547/256) (iadd (-248125329/1000000000) (-18214997/80000000) (imul_py (-2379129711/10000000000) (-594749551/2500000000) pt205.2 hd23.1 (by norm_num)) (imul_px (-102123579/10000000000) (102123579/10000000000) pt205.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4843656547/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4868939773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-248125329/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-18214997/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (961683399/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1957235191/10000000000) := imul_nn (961683399/5000000000) (1957235191/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-99742377/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-452061889/10000000000) := imul_px (-99742377/2000000000) (-452061889/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (130406507/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1241360003/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1253677273/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-737626503/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (206215/1048576) := rpow_mid 24 (by norm_num) rp281 rp282 h1 h2
  have hx24r : (22694482402507934141/512000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (36328333334717624333/819200000000000000) := imul_nn (22694482402507934141/512000000000000000) (36328333334717624333/819200000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (359513/1048576) (381863/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (181/512) (11175/1048576) (by norm_num) hx24
  have hc24r : (1168023239/1250000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1883701903/2000000000) := cos_encl2 _ (181/512) (isub (1168023239/1250000000) (1883701903/2000000000) (imul_nn (4690540663/5000000000) (9381614101/10000000000) pt208.1 hd24.1 (by norm_num)) (imul_px (-18447707/5000000000) (18447707/5000000000) pt208.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (168090113/500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1780982207/5000000000) := sin_encl2 _ (181/512) (iadd (168090113/500000000) (1780982207/5000000000) (imul_nn (692357007/2000000000) (3461981639/10000000000) pt208.2 hd24.1 (by norm_num)) (imul_px (-3999311/400000000) (3999311/400000000) pt208.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1168023239/1250000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1883701903/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (168090113/500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1780982207/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (907485493/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (46306561/250000000) := imul_nn (907485493/5000000000) (46306561/250000000) hp24 hc24 (by norm_num)
  have hi24 : (326490377/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (140100573/2000000000) := imul_nn (326490377/5000000000) (140100573/2000000000) hp24 hs24 (by norm_num)
  have hS24 : (259473/1250000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3093622443/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-57949181/312500000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-774750141/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (6311/32768) := rpow_mid 25 (by norm_num) rp283 rp284 h1 h2
  have hx25r : (2873249033172134387/64000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (36794969554078670669/819200000000000000) := imul_nn (2873249033172134387/64000000000000000) (36794969554078670669/819200000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (956525/1048576) (978835/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (945/1024) (11155/1048576) (by norm_num) hx25
  have hc25r : (2975163471/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (612031131/1000000000) := cos_encl2 _ (945/1024) (isub (2975163471/5000000000) (612031131/1000000000) (imul_nn (6035148363/10000000000) (6035489889/10000000000) pt211.1 hd25.1 (by norm_num)) (imul_px (-84821421/10000000000) (84821421/10000000000) pt211.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (3954300511/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8037466143/10000000000) := sin_encl2 _ (945/1024) (iadd (3954300511/5000000000) (8037466143/10000000000) (imul_nn (3986403997/5000000000) (7973259171/10000000000) pt211.2 hd25.1 (by norm_num)) (imul_px (-16051743/2500000000) (16051743/2500000000) pt211.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (2975163471/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (612031131/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (3954300511/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8037466143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (226338131/2000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (1178750143/10000000000) := imul_nn (226338131/2000000000) (1178750143/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (188016767/1250000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (154798733/1000000000) := imul_nn (188016767/1250000000) (154798733/1000000000) hp25 hs25 (by norm_num)
  have hS25 : (641494931/2000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (2136186293/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-43779957/1250000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (773237189/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (791757/4194304) := rpow_mid 26 (by norm_num) rp285 rp286 h1 h2
  have hx26r : (23266067378004654717/512000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (37243301526133837211/819200000000000000) := imul_nn (23266067378004654717/512000000000000000) (37243301526133837211/819200000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1530119/1048576) (1553145/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3011/2048) (11513/1048576) (by norm_num) hx26
  have hc26r : (178963529/2000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (222672277/2000000000) := cos_encl2 _ (3011/2048) (isub (178963529/2000000000) (222672277/2000000000) (imul_nn (251014813/2500000000) (502059889/5000000000) pt214.1 hd26.1 (by norm_num)) (imul_px (-109241607/10000000000) (109241607/10000000000) pt214.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9937834851/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1245060543/1250000000) := sin_encl2 _ (3011/2048) (iadd (9937834851/10000000000) (1245060543/1250000000) (imul_nn (4974429869/5000000000) (9949459457/10000000000) pt214.2 hd26.1 (by norm_num)) (imul_px (-11024887/10000000000) (11024887/10000000000) pt214.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (178963529/2000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (222672277/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9937834851/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (1245060543/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (83388949/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (5254219/250000000) := imul_nn (83388949/5000000000) (5254219/250000000) hp26 hc26 (by norm_num)
  have hi26 : (463058373/2500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (470059109/2500000000) := imul_nn (463058373/2500000000) (470059109/2500000000) hp26 hs26 (by norm_num)
  have hS26 : (3374252553/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (2241270673/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (375498459/2500000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (21227789/80000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3106451/16777216) := rpow_mid 27 (by norm_num) rp287 rp288 h1 h2
  have hx27r : (2941946382516270643/64000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (37674711215305772699/819200000000000000) := imul_nn (2941946382516270643/64000000000000000) (37674711215305772699/819200000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2082063/1048576) (2105073/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (4089/2048) (11505/1048576) (by norm_num) hx27
  have hc27r : (-211514421/500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4030192193/10000000000) := cos_encl2 _ (4089/2048) (isub (-211514421/500000000) (-4030192193/10000000000) (imul_py (-516295577/1250000000) (-4130115997/10000000000) pt217.1 hd27.1 (by norm_num)) (imul_px (-24980951/2500000000) (24980951/2500000000) pt217.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (1812255651/2000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1144057919/1250000000) := sin_encl2 _ (4089/2048) (iadd (1812255651/2000000000) (1144057919/1250000000) (imul_nn (9106596711/10000000000) (142299139/156250000) pt217.2 hd27.1 (by norm_num)) (imul_nx (-5664807/1250000000) (5664807/1250000000) pt217.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-211514421/500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-4030192193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (1812255651/2000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (1144057919/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-391637793/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-184169809/2500000000) := imul_px (-391637793/5000000000) (-184169809/2500000000) hp27 hc27 (by norm_num)
  have hi27 : (1656311963/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (423665031/2500000000) := imul_nn (1656311963/10000000000) (423665031/2500000000) hp27 hs27 (by norm_num)
  have hS27 : (2590976967/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (374586211/1000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3158305799/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4348133749/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1504869/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3049175/16777216) := rpow_mid 28 (by norm_num) rp289 rp290 h1 h2
  have hx28r : (11897636203577188189/256000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4761303719477880603/102400000000000000) := imul_nn (11897636203577188189/256000000000000000) (4761303719477880603/102400000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (2613931/1048576) (2637141/1048576) hx28r (by norm_num)
  have hd28 := dtrig _ (641/256) (11605/1048576) (by norm_num) hx28
  have hc28r : (-8100641187/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7968372319/10000000000) := cos_encl2 _ (641/256) (isub (-8100641187/10000000000) (-7968372319/10000000000) (imul_py (-1004344099/1250000000) (-4017130357/5000000000) pt220.1 hd28.1 (by norm_num)) (imul_px (-13177679/2000000000) (13177679/2000000000) pt220.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (2932046417/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (755288117/1250000000) := sin_encl2 _ (641/256) (iadd (2932046417/5000000000) (755288117/1250000000) (imul_nn (5953016581/10000000000) (5953381189/10000000000) pt220.2 hd28.1 (by norm_num)) (imul_nx (-88923747/10000000000) (88923747/10000000000) pt220.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-8100641187/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7968372319/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (2932046417/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (755288117/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-736125487/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1429481087/10000000000) := imul_px (-736125487/5000000000) (-1429481087/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (525992603/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (1098158667/10000000000) := imul_nn (525992603/5000000000) (1098158667/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (1118725993/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (2316381023/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (842058201/2000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (85098319/156250000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2955769/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1497455/8388608) := rpow_mid 29 (by norm_num) rp291 rp292 h1 h2
  have hx29r : (3005732440240831931/64000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (307932469060685469/6553600000000000) := imul_nn (3005732440240831931/64000000000000000) (307932469060685469/6553600000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (390837/131072) (393803/131072) hx29r (by norm_num)
  have hd29 := dtrig _ (3065/1024) (1483/131072) (by norm_num) hx29
  have hc29r : (-2476694763/2500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9872681617/10000000000) := cos_encl2 _ (3065/1024) (isub (-2476694763/2500000000) (-9872681617/10000000000) (imul_py (-1978009371/2000000000) (-4944706907/5000000000) pt223.1 hd29.1 (by norm_num)) (imul_px (-16732197/10000000000) (16732197/10000000000) pt223.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (1366847323/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (795370859/5000000000) := sin_encl2 _ (3065/1024) (iadd (1366847323/10000000000) (795370859/5000000000) (imul_nn (1478747191/10000000000) (29576837/200000000) pt223.2 hd29.1 (by norm_num)) (imul_nx (-27974967/2500000000) (27974967/2500000000) pt223.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-2476694763/2500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9872681617/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (1366847323/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (795370859/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-353692909/2000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-173934497/1000000000) := imul_px (-353692909/2000000000) (-173934497/1000000000) hp29 hc29 (by norm_num)
  have hi29 : (60201957/2500000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (141982087/5000000000) := imul_nn (60201957/2500000000) (141982087/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-81217319/1250000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (577036053/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (4451098833/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (573025659/1000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (1452275/8388608) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1471701/8388608) := rpow_mid 30 (by norm_num) rp293 rp294 h1 h2
  have hx30r : (24287950502442693469/512000000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (38879087269790404567/819200000000000000) := imul_nn (24287950502442693469/512000000000000000) (38879087269790404567/819200000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (3622915/1048576) (3646461/1048576) hx30r (by norm_num)
  have hd30 := dtrig _ (7099/2048) (11773/1048576) (by norm_num) hx30
  have hc30r : (-9513234423/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4720498019/5000000000) := cos_encl2 _ (7099/2048) (isub (-9513234423/10000000000) (-4720498019/5000000000) (imul_py (-947741391/1000000000) (-9476816551/10000000000) pt226.1 hd30.1 (by norm_num)) (imul_nx (-35820513/10000000000) (35820513/10000000000) pt226.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-3296804521/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1541893029/5000000000) := sin_encl2 _ (7099/2048) (iadd (-3296804521/10000000000) (-1541893029/5000000000) (imul_py (-638079167/2000000000) (-398774343/1250000000) pt226.2 hd30.1 (by norm_num)) (imul_nx (-53204343/5000000000) (53204343/5000000000) pt226.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-9513234423/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-4720498019/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-3296804521/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1541893029/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-208625743/1250000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-408617333/2500000000) := imul_px (-208625743/1250000000) (-408617333/2500000000) hp30 hc30 (by norm_num)
  have hi30 : (-115678561/2000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-266939723/5000000000) := imul_px (-115678561/2000000000) (-266939723/5000000000) hp30 hs30 (by norm_num)
  have hS30 : (-144921531/625000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-1057433279/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (968176507/2500000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (649547143/1250000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2855855/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2894427/16777216) := rpow_mid 31 (by norm_num) rp295 rp296 h1 h2
  have hx31r : (24522102627221665059/512000000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (1226684616702500459/25600000000000000) := imul_nn (24522102627221665059/512000000000000000) (1226684616702500459/25600000000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (4102479/1048576) (4126385/1048576) hx31r (by norm_num)
  have hd31 := dtrig _ (2009/512) (11953/1048576) (by norm_num) hx31
  have hc31r : (-3586872847/5000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-280503419/400000000) := cos_encl2 _ (2009/512) (isub (-3586872847/5000000000) (-280503419/400000000) (imul_py (-354669801/500000000) (-7092935149/10000000000) pt229.1 hd31.1 (by norm_num)) (imul_nx (-40174837/5000000000) (40174837/5000000000) pt229.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-7129528407/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-348367569/500000000) := sin_encl2 _ (2009/512) (iadd (-7129528407/10000000000) (-348367569/500000000) (imul_py (-1762167219/2500000000) (-7048210911/10000000000) pt229.2 hd31.1 (by norm_num)) (imul_nx (-80859531/10000000000) (80859531/10000000000) pt229.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-3586872847/5000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-280503419/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-7129528407/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-348367569/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-309405971/2500000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-1193697887/10000000000) := imul_px (-309405971/2500000000) (-1193697887/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-1229995461/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-592999019/5000000000) := imul_px (-1229995461/10000000000) (-592999019/5000000000) hp31 hs31 (by norm_num)
  have hS31 : (-177818419/500000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-1125565583/5000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (2642710567/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (2005189553/5000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (702371/4194304) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1423891/8388608) := rpow_mid 32 (by norm_num) rp297 rp298 h1 h2
  have hx32r : (24748820081886080839/512000000000000000) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (39616827104913990099/819200000000000000) := imul_nn (24748820081886080839/512000000000000000) (39616827104913990099/819200000000000000) hT hL32 (by norm_num)
  have hx32 := ared 7 (4566797/1048576) (4590835/1048576) hx32r (by norm_num)
  have hd32 := dtrig _ (8943/2048) (12019/1048576) (by norm_num) hx32
  have hc32r : (-3496298441/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-410049157/1250000000) := cos_encl2 _ (8943/2048) (isub (-3496298441/10000000000) (-410049157/1250000000) (imul_py (-677691429/2000000000) (-423529319/1250000000) pt175.1 hd32.1 (by norm_num)) (imul_nx (-6740081/625000000) (6740081/625000000) pt175.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32r : (-7557807/8000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9368962273/10000000000) := sin_encl2 _ (8943/2048) (iadd (-7557807/8000000) (-9368962273/10000000000) (imul_py (-9408419537/10000000000) (-4703900743/5000000000) pt175.2 hd32.1 (by norm_num)) (imul_nx (-38839213/10000000000) (38839213/10000000000) pt175.1 hd32.2 (by norm_num)) (by norm_num))
  have hc32 : (-3496298441/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-410049157/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc32r; exact hc32r
  have hs32 : (-7557807/8000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-9368962273/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs32r; exact hs32r
  have hr32 : (-118693063/2000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-68666133/1250000000) := imul_px (-118693063/2000000000) (-68666133/1250000000) hp32 hc32 (by norm_num)
  have hi32 : (-801793737/5000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-313782091/2000000000) := imul_px (-801793737/5000000000) (-313782091/2000000000) hp32 hs32 (by norm_num)
  have hS32 : (-829966739/2000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-280046023/1000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (1039123093/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (2441468651/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2765259/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2803291/16777216) := rpow_mid 33 (by norm_num) rp299 rp300 h1 h2
  have hx33r : (6242140124106341003/128000000000000000) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (39968577935133655073/819200000000000000) := imul_nn (6242140124106341003/128000000000000000) (39968577935133655073/819200000000000000) hT hL33 (by norm_num)
  have hx33 := ared 7 (5016719/1048576) (5041009/1048576) hx33r (by norm_num)
  have hd33 := dtrig _ (4911/1024) (12145/1048576) (by norm_num) hx33
  have hc33r : (179662053/2500000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (949544389/10000000000) := cos_encl2 _ (4911/1024) (isub (179662053/2500000000) (949544389/10000000000) (imul_nn (33362733/400000000) (208531069/2500000000) pt234.1 hd33.1 (by norm_num)) (imul_nx (-115420113/10000000000) (115420113/10000000000) pt234.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33r : (-9974812253/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-622176347/625000000) := sin_encl2 _ (4911/1024) (iadd (-9974812253/10000000000) (-622176347/625000000) (imul_py (-9965151113/10000000000) (-2491120673/2500000000) pt234.2 hd33.1 (by norm_num)) (imul_px (-483057/500000000) (483057/500000000) pt234.1 hd33.2 (by norm_num)) (by norm_num))
  have hc33 : (179662053/2500000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (949544389/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc33r; exact hc33r
  have hs33 : (-9974812253/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-622176347/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs33r; exact hs33r
  have hr33 : (118449237/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (158658579/10000000000) := imul_nn (118449237/10000000000) (158658579/10000000000) hp33 hc33 (by norm_num)
  have hi33 : (-1666683043/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1640776389/10000000000) := imul_px (-1666683043/10000000000) (-1640776389/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-2015692229/5000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-2641801651/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (-12551199/200000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (400346131/5000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have e1 := imul_nx (639811337/5000000000) (1968449443/10000000000) hM hS33 (by norm_num)
  have e2 := imul_px (-4378441033/5000000000) (11172745663/10000000000) hT hI33 (by norm_num)
  have e3 := icmul (3908824821/10000000000) (5235733107/10000000000) (((33:ℕ)):ℝ) (by positivity) hr33 (by norm_num)
  have hPR : (-3568434571/10000000000) ≤ PRe 33 σ t ∧ PRe 33 σ t ≤ (18376928213/10000000000) := iadd (-3568434571/10000000000) (18376928213/10000000000) (iadd (-58416089/78125000) (6570597553/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2812668197/500000000) (-7369181871/2000000000) hT hS33 (by norm_num)
  have f2 := imul_nx (-390963019/10000000000) (306425757/10000000000) hM hI33 (by norm_num)
  have f3 := icmul (-55000540419/10000000000) (-54145620837/10000000000) (((33:ℕ)):ℝ) (by positivity) hi33 (by norm_num)
  have hPI : (-120708443/500000000) ≤ PIm 33 σ t ∧ PIm 33 σ t ≤ (18545594083/10000000000) := isub (-120708443/500000000) (18545594083/10000000000) (isub (-56559789697/10000000000) (-1139217073/312500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (131/256) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (3/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-7747001/1000000000) (-57373849/10000000000) hM hr33 (by norm_num)
  have u2 := imul_px (-465133151/200000000) (-357567877/156250000) hT hi33 (by norm_num)
  have hY := iadd (-583353189/250000000) (-22941717977/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1652042971/10000000000) (2213899191/10000000000) hT hr33 (by norm_num)
  have v2 := imul_nx (794751063/10000000000) (5086313/62500000) hM hi33 (by norm_num)
  have hYI := isub (838232891/10000000000) (44348379/312500000) v1 v2 (by norm_num)
  have hm := imul_py (-629425049/2500000000) (-495727539/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1949619069697/10000000000) (-973870410919/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (163444519/500000000) (872116089/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-30932379119/10000000000) (-11535420711/5000000000) hw hr33 (by norm_num)
  have g2 := imul_px (-726770549/10000000000) (-107270363/2000000000) hwi hi33 (by norm_num)
  have hZ := iadd (-7914787417/2500000000) (-23607193237/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (38719757/10000000000) (1383687/200000000) hwi hr33 (by norm_num)
  have g4 := imul_nx (79895178809/2500000000) (162469852189/5000000000) hw hi33 (by norm_num)
  have hZI := isub (-324900984621/10000000000) (-159755765443/5000000000) g3 g4 (by norm_num)
  have hPR2 : (7822477069/10000000000) ≤ PRe2 33 σ t ∧ PRe2 33 σ t ≤ (29984377869/10000000000) := PRe2_encl 33 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-986049989/2500000000) ≤ PIm2 33 σ t ∧ PIm2 33 σ t ≤ (8659815169/5000000000) := PIm2_encl 33 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7822477069/10000000000)^2 ≤ PRe2 33 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 33 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 33 σ t (131/256) (33/64) (57155/4096) (2803291/16777216) (7822477069/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp33.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (57155/4096) ≤ t) (h4 : t ≤ (114337/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57155/4096) ≤ t ∧ t ≤ (114337/8192) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp143 rp144 h1 h2
  have hx2r : (3961682710485044517/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39626184591892038529/4096000000000000000) := imul_nn (3961682710485044517/409600000000000000) (39626184591892038529/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3553509/1048576) (3556123/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6943/2048) (1307/1048576) (by norm_num) hx2
  have hc2r : (-4847891087/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9689642271/10000000000) := cos_encl2 _ (6943/2048) (isub (-4847891087/5000000000) (-9689642271/10000000000) (imul_py (-2423178997/2500000000) (-9692708457/10000000000) pt72.1 hd2.1 (by norm_num)) (imul_nx (-1533093/5000000000) (1533093/5000000000) pt72.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2472011751/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2447846821/10000000000) := sin_encl2 _ (6943/2048) (iadd (-2472011751/10000000000) (-2447846821/10000000000) (imul_py (-1229965121/5000000000) (-245992833/1000000000) pt72.2 hd2.1 (by norm_num)) (imul_nx (-12081509/10000000000) (12081509/10000000000) pt72.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4847891087/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9689642271/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2472011751/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2447846821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6818928591/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-13592363/20000000) := imul_px (-6818928591/10000000000) (-13592363/20000000) hp2 hc2 (by norm_num)
  have hi2 : (-869268271/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-429221503/2500000000) := imul_px (-869268271/5000000000) (-429221503/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3181071409/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (6407637/20000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-869268271/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-429221503/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp146 rp147 h1 h2
  have hx3r : (6279118535877255859/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125612033249547338663/8192000000000000000) := imul_nn (6279118535877255859/409600000000000000) (125612033249547338663/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2897363/1048576) (2901549/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5663/2048) (2093/1048576) (by norm_num) hx3
  have hc3r : (-2326767913/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9292377161/10000000000) := cos_encl2 _ (5663/2048) (isub (-2326767913/2500000000) (-9292377161/10000000000) (imul_py (-929973367/1000000000) (-9299715143/10000000000) pt75.1 hd3.1 (by norm_num)) (imul_px (-3668991/5000000000) (3668991/5000000000) pt75.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (182884951/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3694831633/10000000000) := sin_encl2 _ (5663/2048) (iadd (182884951/500000000) (3694831633/10000000000) (imul_nn (114883177/312500000) (3676268989/10000000000) pt75.2 hd3.1 (by norm_num)) (imul_nx (-4640661/2500000000) (4640661/2500000000) pt75.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2326767913/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9292377161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (182884951/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3694831633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5327519571/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2648163789/5000000000) := imul_px (-5327519571/10000000000) (-2648163789/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2084759567/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2114981873/10000000000) := imul_nn (2084759567/10000000000) (2114981873/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1073224081/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1046254539/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (13848921/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (398095861/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp149 rp150 h1 h2
  have hx4r : (7923365420975404449/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7925236918373331143/409600000000000000) := imul_nn (7923365420975404449/409600000000000000) (7925236918373331143/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (518621/1048576) (523811/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (509/1024) (2595/1048576) (by norm_num) hx4
  have hc4r : (8778005617/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8801634681/10000000000) := cos_encl2 _ (509/1024) (isub (8778005617/10000000000) (8801634681/10000000000) (imul_nn (878980669/1000000000) (1098729201/1250000000) pt78.1 hd4.1 (by norm_num)) (imul_px (-11801073/10000000000) (11801073/10000000000) pt78.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (474675687/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (479027737/1000000000) := sin_encl2 _ (509/1024) (iadd (474675687/1000000000) (479027737/1000000000) (imul_nn (2384254909/5000000000) (2384262211/5000000000) pt78.2 hd4.1 (by norm_num)) (imul_px (-5438237/2500000000) (5438237/2500000000) pt78.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8778005617/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8801634681/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (474675687/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (479027737/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4318275293/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (870682671/2000000000) := imul_nn (4318275293/10000000000) (870682671/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (18681057/80000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2369339133/10000000000) := imul_nn (18681057/80000000) (2369339133/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2171827131/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2260904277/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (53627103/200000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1383717497/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp152 rp153 h1 h2
  have hx5r : (18397484777023531977/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18401830259407945163/819200000000000000) := imul_nn (18397484777023531977/819200000000000000) (18401830259407945163/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3783325/1048576) (3789155/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7395/2048) (2915/1048576) (by norm_num) hx5
  have hc5r : (-8931661127/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8906483863/10000000000) := cos_encl2 _ (7395/2048) (isub (-8931661127/10000000000) (-8906483863/10000000000) (imul_py (-139360777/156250000) (-4459527631/5000000000) pt81.1 hd5.1 (by norm_num)) (imul_nx (-12571399/10000000000) (12571399/10000000000) pt81.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4546944477/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1124334391/2500000000) := sin_encl2 _ (7395/2048) (iadd (-4546944477/10000000000) (-1124334391/2500000000) (imul_py (-2261074879/5000000000) (-4522132283/10000000000) pt81.2 hd5.1 (by norm_num)) (imul_nx (-24794719/10000000000) (24794719/10000000000) pt81.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8931661127/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8906483863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4546944477/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1124334391/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-394445229/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1954339929/5000000000) := imul_px (-394445229/1000000000) (-1954339929/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-401609629/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1973691641/10000000000) := imul_px (-401609629/2000000000) (-1973691641/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1772625159/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1647775581/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (134661401/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (793743353/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp155 rp156 h1 h2
  have hx6r : (20481602492735220151/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (40972880486645976893/1638400000000000000) := imul_nn (20481602492735220151/819200000000000000) (40972880486645976893/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (403193/65536) (403591/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (6303/1024) (199/65536) (by norm_num) hx6
  have hc6r : (9914385061/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2480544427/2500000000) := cos_encl2 _ (6303/1024) (isub (9914385061/10000000000) (2480544427/2500000000) (imul_nn (9918258521/10000000000) (1239788031/1250000000) pt84.1 hd6.1 (by norm_num)) (imul_nx (-193673/500000000) (193673/500000000) pt84.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1305750433/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1245510707/10000000000) := sin_encl2 _ (6303/1024) (iadd (-1305750433/10000000000) (-1245510707/10000000000) (imul_py (-1275633511/10000000000) (-1275627629/10000000000) pt84.2 hd6.1 (by norm_num)) (imul_px (-15058461/5000000000) (15058461/5000000000) pt84.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9914385061/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2480544427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1305750433/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1245510707/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (158537137/400000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (798881213/2000000000) := imul_nn (158537137/400000000) (798881213/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-131415139/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-3983297/80000000) := imul_px (-131415139/2500000000) (-3983297/80000000) hp6 hs6 (by norm_num)
  have hS6 : (1095401633/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (586657621/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (147646449/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (73957807/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp158 rp159 h1 h2
  have hx7r : (22243698913840606349/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55622382178159799187/2048000000000000000) := imul_nn (22243698913840606349/819200000000000000) (55622382178159799187/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1059171/524288) (1062557/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (259/128) (1693/524288) (by norm_num) hx7
  have hc7r : (-4402462021/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1086090049/2500000000) := cos_encl2 _ (259/128) (isub (-4402462021/10000000000) (-1086090049/2500000000) (imul_py (-437342251/1000000000) (-4373399707/10000000000) pt87.1 hd7.1 (by norm_num)) (imul_px (-29039511/10000000000) (29039511/10000000000) pt87.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8978782151/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9007073837/10000000000) := sin_encl2 _ (259/128) (iadd (8978782151/10000000000) (9007073837/10000000000) (imul_nn (179858091/200000000) (4496475719/5000000000) pt87.2 hd7.1 (by norm_num)) (imul_nx (-14122399/10000000000) (14122399/10000000000) pt87.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4402462021/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1086090049/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8978782151/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9007073837/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1638869847/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1604992943/10000000000) := imul_px (-1638869847/10000000000) (-1604992943/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1658573569/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (838248101/2500000000) := imul_nn (1658573569/5000000000) (838248101/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (551933419/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (741637541/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3464793587/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (228051477/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp161 rp162 h1 h2
  have hx8r : (23770096262931517331/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (237757107551149282999/8192000000000000000) := imul_nn (23770096262931517331/819200000000000000) (237757107551149282999/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2035857/524288) (2039663/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (995/256) (1903/524288) (by norm_num) hx8
  have hc8r : (-737463567/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-457835253/625000000) := cos_encl2 _ (995/256) (isub (-737463567/1000000000) (-457835253/625000000) (imul_py (-1837506017/2500000000) (-146999513/200000000) pt90.1 hd8.1 (by norm_num)) (imul_nx (-12305801/5000000000) (12305801/5000000000) pt90.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-170183081/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3376961017/5000000000) := sin_encl2 _ (995/256) (iadd (-170183081/250000000) (-3376961017/5000000000) (imul_py (-6780644971/10000000000) (-6780600303/10000000000) pt90.2 hd8.1 (by norm_num)) (imul_nx (-26678269/10000000000) (26678269/10000000000) pt90.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-737463567/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-457835253/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-170183081/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3376961017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-513062583/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-31594461/125000000) := imul_px (-513062583/2000000000) (-31594461/125000000) hp8 hc8 (by norm_num)
  have hi8 : (-473593951/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2330385493/10000000000) := imul_px (-473593951/2000000000) (-2330385493/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-251672437/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1785919339/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (137102979/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1318438139/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp164 rp165 h1 h2
  have hx9r : (6279118535879907851/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251224066498993260407/8192000000000000000) := imul_nn (6279118535879907851/204800000000000000) (251224066498993260407/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2897747/524288) (2901677/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11327/2048) (1965/524288) (by norm_num) hx9
  have hc9r : (3637341011/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3662980449/5000000000) := cos_encl2 _ (11327/2048) (isub (3637341011/5000000000) (3662980449/5000000000) (imul_nn (3650147911/5000000000) (3650173549/5000000000) pt93.1 hd9.1 (by norm_num)) (imul_nx (-128069/50000000) (128069/50000000) pt93.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1372292391/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3403345713/5000000000) := sin_encl2 _ (11327/2048) (iadd (-1372292391/2000000000) (-3403345713/5000000000) (imul_py (-6834100691/10000000000) (-683405269/1000000000) pt93.2 hd9.1 (by norm_num)) (imul_px (-1710079/625000000) (1710079/625000000) pt93.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3637341011/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3662980449/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1372292391/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3403345713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (472650433/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (480085429/2000000000) := imul_nn (472650433/2000000000) (480085429/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-562057311/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2211220807/10000000000) := imul_px (-562057311/2500000000) (-2211220807/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (349872669/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (307253903/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-287851353/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-223195667/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp167 rp168 h1 h2
  have hx10r : (2632085019800424041/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131635335888881113053/4096000000000000000) := imul_nn (2632085019800424041/81920000000000000) (131635335888881113053/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (748613/1048576) (756667/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (735/1024) (4027/1048576) (by norm_num) hx10
  have hc10r : (3753702869/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3778989611/5000000000) := cos_encl2 _ (735/1024) (isub (3753702869/5000000000) (3778989611/5000000000) (imul_nn (58848943/78125000) (58849377/78125000) pt96.1 hd10.1 (by norm_num)) (imul_px (-12629483/5000000000) (12629483/5000000000) pt96.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1637028363/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3303009987/5000000000) := sin_encl2 _ (735/1024) (iadd (1637028363/2500000000) (3303009987/5000000000) (imul_nn (6577042461/10000000000) (1315418193/2000000000) pt96.2 hd10.1 (by norm_num)) (imul_px (-28929009/10000000000) (28929009/10000000000) pt96.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3753702869/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3778989611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1637028363/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3303009987/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1155422837/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (469486777/2000000000) := imul_nn (1155422837/5000000000) (469486777/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (2015567051/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1025882361/5000000000) := imul_nn (2015567051/10000000000) (1025882361/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2660718343/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2961941691/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (864161639/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (579491027/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp170 rp171 h1 h2
  have hx11r : (13705170431673734027/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274168151806049333631/8192000000000000000) := imul_nn (13705170431673734027/409600000000000000) (274168151806049333631/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (267889/131072) (268943/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (2097/1024) (527/131072) (by norm_num) hx11
  have hc11r : (-4627369707/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4555896901/10000000000) := cos_encl2 _ (2097/1024) (isub (-4627369707/10000000000) (-4555896901/10000000000) (imul_py (-2295825931/5000000000) (-2295807373/5000000000) pt99.1 hd11.1 (by norm_num)) (imul_px (-7143569/2000000000) (7143569/2000000000) pt99.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4432487819/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8901970671/10000000000) := sin_encl2 _ (2097/1024) (iadd (4432487819/5000000000) (8901970671/10000000000) (imul_nn (8883437251/10000000000) (4441754529/5000000000) pt99.2 hd11.1 (by norm_num)) (imul_nx (-18461613/10000000000) (18461613/10000000000) pt99.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4627369707/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4555896901/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4432487819/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8901970671/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-171163897/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-667795541/5000000000) := imul_px (-171163897/1250000000) (-667795541/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (12994129/50000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (658558139/2500000000) := imul_nn (12994129/50000000) (658558139/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1291407167/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1626350609/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3462987439/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (379321461/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp173 rp174 h1 h2
  have hx12r : (28404967913715917153/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284116771616912658941/8192000000000000000) := imul_nn (28404967913715917153/819200000000000000) (284116771616912658941/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (213523/65536) (214061/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (6681/2048) (269/65536) (by norm_num) hx12
  have hc12r : (-124153597/125000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9922326611/10000000000) := cos_encl2 _ (6681/2048) (isub (-124153597/125000000) (-9922326611/10000000000) (imul_py (-9927349/10000000) (-9927265371/10000000000) pt102.1 hd12.1 (by norm_num)) (imul_nx (-123469/250000000) (123469/250000000) pt102.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1243969381/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-581231683/5000000000) := sin_encl2 _ (6681/2048) (iadd (-1243969381/10000000000) (-581231683/5000000000) (imul_py (-601610721/5000000000) (-240642261/2000000000) pt102.2 hd12.1 (by norm_num)) (imul_nx (-40747939/10000000000) (40747939/10000000000) pt102.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-124153597/125000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9922326611/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1243969381/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-581231683/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2812080583/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2782120807/10000000000) := imul_px (-2812080583/10000000000) (-2782120807/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-352199033/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-162971531/5000000000) := imul_px (-352199033/10000000000) (-162971531/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-190084177/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-577885099/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1555394203/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (866817887/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp176 rp177 h1 h2
  have hx13r : (29319936105132107169/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29326861468418185891/819200000000000000) := imul_nn (29319936105132107169/819200000000000000) (29326861468418185891/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4587527/1048576) (4596729/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8969/2048) (4601/1048576) (by norm_num) hx13
  have hc13r : (-82755317/250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3227244793/10000000000) := cos_encl2 _ (8969/2048) (isub (-82755317/250000000) (-3227244793/10000000000) (imul_py (-3268744471/10000000000) (-1634356501/5000000000) pt105.1 hd13.1 (by norm_num)) (imul_nx (-41468209/10000000000) (41468209/10000000000) pt105.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9465020511/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9436243973/10000000000) := sin_encl2 _ (8969/2048) (iadd (-9465020511/10000000000) (-9436243973/10000000000) (imul_py (-2362669433/2500000000) (-73832709/78125000) pt105.2 hd13.1 (by norm_num)) (imul_nx (-14342779/10000000000) (14342779/10000000000) pt105.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-82755317/250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3227244793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9465020511/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9436243973/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-899874181/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-108571527/1250000000) := imul_px (-899874181/10000000000) (-108571527/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-2573045421/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2539646003/10000000000) := imul_px (-2573045421/10000000000) (-2539646003/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2420547597/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1012171207/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (107548597/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (185525109/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp179 rp180 h1 h2
  have hx14r : (377088304185266149/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37717737237040246403/1024000000000000000) := imul_nn (377088304185266149/10240000000000000) (37717737237040246403/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1417963/262144) (1420309/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11087/2048) (1173/262144) (by norm_num) hx14
  have hc14r : (6416983219/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6485427293/10000000000) := cos_encl2 _ (11087/2048) (isub (6416983219/10000000000) (6485427293/10000000000) (imul_nn (6451172963/10000000000) (6451237549/10000000000) pt108.1 hd14.1 (by norm_num)) (imul_nx (-2136859/625000000) (2136859/625000000) pt108.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7669647953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-951479691/1250000000) := sin_encl2 _ (11087/2048) (iadd (-7669647953/10000000000) (-951479691/1250000000) (imul_py (-1910195247/2500000000) (-7640704493/10000000000) pt108.2 hd14.1 (by norm_num)) (imul_px (-5773393/2000000000) (5773393/2000000000) pt108.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6416983219/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6485427293/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7669647953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-951479691/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (83139119/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (339586703/2000000000) := imul_nn (83139119/500000000) (339586703/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2007971367/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-986197789/5000000000) := imul_px (-2007971367/10000000000) (-986197789/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-757765217/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-326408899/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-735114191/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1044770033/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp182 rp183 h1 h2
  have hx15r : (30955721848788628801/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1209493499388771883/32000000000000000) := imul_nn (30955721848788628801/819200000000000000) (1209493499388771883/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (92935/1048576) (102649/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (191/2048) (4857/1048576) (by norm_num) hx15
  have hc15r : (497606117/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1245107049/1250000000) := cos_encl2 _ (191/2048) (isub (497606117/500000000) (1245107049/1250000000) (imul_nn (248910899/250000000) (2489135693/2500000000) pt111.1 hd15.1 (by norm_num)) (imul_px (-215681/500000000) (215681/500000000) pt111.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (885137171/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (977384499/10000000000) := sin_encl2 _ (191/2048) (iadd (885137171/10000000000) (977384499/10000000000) (imul_nn (931255839/10000000000) (931265831/10000000000) pt111.2 hd15.1 (by norm_num)) (imul_px (-11529667/2500000000) (11529667/2500000000) pt111.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (497606117/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1245107049/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (885137171/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (977384499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2489358743/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2518042629/10000000000) := imul_nn (2489358743/10000000000) (2518042629/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (110701209/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (247076731/10000000000) := imul_nn (110701209/5000000000) (247076731/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (865796763/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (219163373/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-312206491/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-398846651/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp185 rp186 h1 h2
  have hx16r : (15846730841956101451/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79252369183708042953/2048000000000000000) := imul_nn (15846730841956101451/409600000000000000) (79252369183708042953/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (518501/524288) (523419/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2035/2048) (2459/524288) (by norm_num) hx16
  have hc16r : (1354240687/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5495632307/10000000000) := cos_encl2 _ (2035/2048) (isub (1354240687/2500000000) (5495632307/10000000000) (imul_nn (4262709/7812500) (1091265507/2000000000) pt114.1 hd16.1 (by norm_num)) (imul_px (-9826193/2500000000) (9826193/2500000000) pt114.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (417728037/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8405835127/10000000000) := sin_encl2 _ (2035/2048) (iadd (417728037/500000000) (8405835127/10000000000) (imul_nn (4190075923/5000000000) (8380244021/10000000000) pt114.2 hd16.1 (by norm_num)) (imul_px (-12795553/5000000000) (12795553/5000000000) pt114.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1354240687/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5495632307/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (417728037/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8405835127/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (655472951/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1344468809/10000000000) := imul_nn (655472951/5000000000) (1344468809/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (404373361/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2056429999/10000000000) := imul_nn (404373361/2000000000) (2056429999/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (760634857/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3536102539/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (773040841/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1258736697/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp188 rp189 h1 h2
  have hx17r : (8096615433973964989/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (323941114119457900407/8192000000000000000) := imul_nn (8096615433973964989/204800000000000000) (323941114119457900407/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (962141/524288) (967075/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (471/256) (2467/524288) (by norm_num) hx17
  have hc17r : (-2703493993/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2612741581/10000000000) := cos_encl2 _ (471/256) (isub (-2703493993/10000000000) (-2612741581/10000000000) (imul_py (-2658132501/10000000000) (-2658103073/10000000000) pt117.1 hd17.1 (by norm_num)) (imul_px (-11340373/2500000000) (11340373/2500000000) pt117.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1925526207/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9652753067/10000000000) := sin_encl2 _ (471/256) (iadd (1925526207/2000000000) (9652753067/10000000000) (imul_nn (9640138689/10000000000) (9640245413/10000000000) pt117.2 hd17.1 (by norm_num)) (imul_nx (-6253827/5000000000) (6253827/5000000000) pt117.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2703493993/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2612741581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1925526207/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9652753067/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-641340059/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-306494297/5000000000) := imul_px (-641340059/10000000000) (-306494297/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (2258787497/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1144943771/5000000000) := imul_nn (2258787497/10000000000) (1144943771/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2401199369/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (584622789/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1515914169/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3548624239/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp191 rp192 h1 h2
  have hx18r : (4129979945562538193/102400000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16523821784133807461/409600000000000000) := imul_nn (4129979945562538193/102400000000000000) (16523821784133807461/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1380303/524288) (1385521/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (2701/1024) (2609/524288) (by norm_num) hx18
  have hc18r : (-878110171/1000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-43664691/50000000) := cos_encl2 _ (2701/1024) (isub (-878110171/1000000000) (-43664691/50000000) (imul_py (-8757074169/10000000000) (-8756965741/10000000000) pt120.1 hd18.1 (by norm_num)) (imul_px (-24027541/10000000000) (24027541/10000000000) pt120.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4784783901/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (304499929/625000000) := sin_encl2 _ (2701/1024) (iadd (4784783901/10000000000) (304499929/625000000) (imul_nn (482836149/1000000000) (193136851/400000000) pt120.2 hd18.1 (by norm_num)) (imul_nx (-43577589/10000000000) (43577589/10000000000) pt120.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-878110171/1000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-43664691/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4784783901/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (304499929/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-2023514119/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-994909701/5000000000) := imul_px (-2023514119/10000000000) (-994909701/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (1090223659/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1122701777/10000000000) := imul_nn (1090223659/10000000000) (1122701777/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (1510741/40000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (933294543/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4122051997/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (72989469/156250000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp194 rp195 h1 h2
  have hx19r : (33657881970840819069/819200000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42082289945131962029/1024000000000000000) := imul_nn (33657881970840819069/819200000000000000) (42082289945131962029/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (887925/262144) (890507/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6947/2048) (1291/262144) (by norm_num) hx19
  have hc19r : (-4850050381/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4837783829/5000000000) := cos_encl2 _ (6947/2048) (isub (-4850050381/5000000000) (-4837783829/5000000000) (imul_py (-1210986619/1250000000) (-2421943867/2500000000) pt0.1 hd19.1 (by norm_num)) (imul_nx (-1220781/1000000000) (1220781/1000000000) pt0.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2526567309/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2431115877/10000000000) := sin_encl2 _ (6947/2048) (iadd (-2526567309/10000000000) (-2431115877/10000000000) (imul_py (-154928539/625000000) (-1239413281/5000000000) pt0.2 hd19.1 (by norm_num)) (imul_nx (-9542137/2000000000) (9542137/2000000000) pt0.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4850050381/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4837783829/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2526567309/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2431115877/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-43495011/200000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1072220123/5000000000) := imul_px (-43495011/200000000) (-1072220123/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-113290651/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-269409657/5000000000) := imul_px (-113290651/2000000000) (-269409657/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-17970653/100000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1211145703/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1777799371/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2066253351/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp197 rp198 h1 h2
  have hx20r : (34244215618984903119/819200000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (342523040961445114919/8192000000000000000) := imul_nn (34244215618984903119/819200000000000000) (342523040961445114919/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4302207/1048576) (4312705/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8413/2048) (5249/1048576) (by norm_num) hx20
  have hc20r : (-1431130313/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1128414831/2000000000) := cos_encl2 _ (8413/2048) (isub (-1431130313/2500000000) (-1128414831/2000000000) (imul_py (-1420833327/2500000000) (-5683262099/10000000000) pt125.1 hd20.1 (by norm_num)) (imul_nx (-5148493/1250000000) (5148493/1250000000) pt125.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-2064108487/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-409971559/500000000) := sin_encl2 _ (8413/2048) (iadd (-2064108487/2500000000) (-409971559/500000000) (imul_py (-822798411/1000000000) (-4113940509/5000000000) pt125.2 hd20.1 (by norm_num)) (imul_nx (-14224919/5000000000) (14224919/5000000000) pt125.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1431130313/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1128414831/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-2064108487/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-409971559/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-156304041/1250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-304520869/2500000000) := imul_px (-156304041/1250000000) (-304520869/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-901744571/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-110637411/625000000) := imul_px (-901744571/5000000000) (-110637411/625000000) hp20 hs20 (by norm_num)
  have hS20 : (-761874407/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2429229179/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (2190137/12500000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1181154063/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp200 rp201 h1 h2
  have hx21r : (34801935985605680311/819200000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2175634762263034849/51200000000000000) := imul_nn (34801935985605680311/819200000000000000) (2175634762263034849/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5015743/1048576) (5026625/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9807/2048) (5441/1048576) (by norm_num) hx21
  have hc21r : (88670807/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (406427257/5000000000) := cos_encl2 _ (9807/2048) (isub (88670807/1250000000) (406427257/5000000000) (imul_nn (761105361/10000000000) (761115609/10000000000) pt128.1 hd21.1 (by norm_num)) (imul_nx (-10347781/2000000000) (10347781/2000000000) pt128.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9974942467/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-498345473/500000000) := sin_encl2 _ (9807/2048) (iadd (-9974942467/10000000000) (-498345473/500000000) (imul_py (-4985496541/5000000000) (-1994171769/2000000000) pt128.2 hd21.1 (by norm_num)) (imul_px (-789877/2000000000) (789877/2000000000) pt128.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (88670807/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (406427257/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9974942467/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-498345473/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (74685449/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (692841/40000000) := imul_nn (74685449/5000000000) (692841/40000000) hp21 hc21 (by norm_num)
  have hi21 : (-106277461/500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-524681639/2500000000) := imul_px (-106277461/500000000) (-524681639/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-289812673/1000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2256018929/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-18671981/500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (26358157/1000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp203 rp204 h1 h2
  have hx22r : (35333706284328130763/819200000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353420520989732336781/8192000000000000000) := imul_nn (35333706284328130763/819200000000000000) (353420520989732336781/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5696755/1048576) (5707533/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11137/2048) (5389/1048576) (by norm_num) hx22
  have hc22r : (3298651891/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6674286581/10000000000) := cos_encl2 _ (11137/2048) (isub (3298651891/5000000000) (6674286581/10000000000) (imul_nn (6635751363/10000000000) (6635839/10000000) pt131.1 hd22.1 (by norm_num)) (imul_nx (-38447581/10000000000) (38447581/10000000000) pt131.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3757561303/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1489363199/2000000000) := sin_encl2 _ (11137/2048) (iadd (-3757561303/5000000000) (-1489363199/2000000000) (imul_py (-74810187/100000000) (-7480919901/10000000000) pt131.2 hd22.1 (by norm_num)) (imul_px (-17051953/5000000000) (17051953/5000000000) pt131.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3298651891/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6674286581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3757561303/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1489363199/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1356510803/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (277802533/2000000000) := imul_nn (1356510803/10000000000) (277802533/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1564002437/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1531184053/10000000000) := imul_px (-1564002437/10000000000) (-1531184053/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1541615927/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-108375783/1250000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1937442057/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1267602483/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3413641/16777216) := rpow_mid 23 (by norm_num) rp206 rp207 h1 h2
  have hx23r : (17920917191137661393/409600000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (358503002166793783839/8192000000000000000) := imul_nn (17920917191137661393/409600000000000000) (358503002166793783839/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6346759/1048576) (6358009/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12407/2048) (5625/1048576) (by norm_num) hx23
  have hc23r : (4867825063/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9759735449/10000000000) := cos_encl2 _ (12407/2048) (isub (4867825063/5000000000) (9759735449/10000000000) (imul_nn (9747622659/10000000000) (2436940729/2500000000) pt134.1 hd23.1 (by norm_num)) (imul_nx (-11972533/10000000000) (11972533/10000000000) pt134.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2284132951/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-435903737/2000000000) := sin_encl2 _ (12407/2048) (iadd (-2284132951/10000000000) (-435903737/2000000000) (imul_py (-3570947/16000000) (-2231809761/10000000000) pt134.2 hd23.1 (by norm_num)) (imul_px (-13072769/2500000000) (13072769/2500000000) pt134.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4867825063/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9759735449/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2284132951/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-435903737/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1956784193/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (992901119/5000000000) := imul_nn (1956784193/10000000000) (992901119/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-232374963/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-219032507/5000000000) := imul_px (-232374963/5000000000) (-219032507/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (207584133/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (559397987/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2402191983/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1705667497/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (208791/1048576) := rpow_mid 24 (by norm_num) rp209 rp210 h1 h2
  have hx24r : (36328333334696568431/819200000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (363369140800595662091/8192000000000000000) := imul_nn (36328333334696568431/819200000000000000) (363369140800595662091/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (47685/131072) (49083/131072) hx24r (by norm_num)
  have hd24 := dtrig _ (189/512) (699/131072) (by norm_num) hx24
  have hc24r : (9307002999/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9345619669/10000000000) := cos_encl2 _ (189/512) (isub (9307002999/10000000000) (9345619669/10000000000) (imul_nn (4663122511/5000000000) (4663188823/5000000000) pt137.1 hd24.1 (by norm_num)) (imul_px (-19242023/10000000000) (19242023/10000000000) pt137.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (889588103/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1828938937/5000000000) := sin_encl2 _ (189/512) (iadd (889588103/2500000000) (1828938937/5000000000) (imul_nn (225505593/625000000) (1804070399/5000000000) pt137.2 hd24.1 (by norm_num)) (imul_px (-12434269/2500000000) (12434269/2500000000) pt137.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9307002999/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9345619669/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (889588103/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1828938937/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (114395661/625000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (930443419/5000000000) := imul_nn (114395661/625000000) (930443419/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (34989573/500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (364175787/5000000000) := imul_nn (34989573/500000000) (364175787/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (1122749421/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (744920703/2500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1702400523/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-977315923/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-293312527/2000000000) (-1096434981/10000000000) hM hS24 (by norm_num)
  have e2 := imul_px (-23760665113/10000000000) (-2727465409/2000000000) hT hI24 (by norm_num)
  have e3 := icmul (343186983/78125000) (2791330257/625000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (4675176519/2500000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (14963761043/5000000000) := iadd (4675176519/2500000000) (14963761043/5000000000) (iadd (-6306806937/2500000000) (-7366881013/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15666685341/5000000000) (41587889853/10000000000) hT hS24 (by norm_num)
  have f2 := imul_nx (5965063/125000000) (418950129/5000000000) hM hI24 (by norm_num)
  have f3 := icmul (104968719/62500000) (1092527361/625000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (1626879081/1250000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (24315689773/10000000000) := isub (1626879081/1250000000) (24315689773/10000000000) (isub (3811933803/1250000000) (41110684813/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (131/256) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-915905241/10000000000) (-893716101/10000000000) hM hr24 (by norm_num)
  have u2 := imul_nn (9764790257/10000000000) (1016571459/1000000000) hT hi24 (by norm_num)
  have hY := iadd (1106110627/1250000000) (9271998489/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (6385042973/2500000000) (2597268291/1000000000) hT hr24 (by norm_num)
  have v2 := imul_py (-358485541/10000000000) (-42711881/1250000000) hM hi24 (by norm_num)
  have hYI := isub (1294093347/500000000) (26331168451/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2518615723/10000000000) (-1239776611/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1950539903791/10000000000) (-974790461361/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1090145111/5000000000) (327120781/1000000000) hT h2s (by norm_num)
  have g1 := imul_py (-90743350849/2500000000) (-89209439331/2500000000) hw hr24 (by norm_num)
  have g2 := imul_nn (152574847/10000000000) (29782367/1250000000) hwi hi24 (by norm_num)
  have hZ := iadd (-362820828549/10000000000) (-89149874597/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (79813037/2000000000) (152183689/2500000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-35516970227/2500000000) (-136430008029/10000000000) hw hi24 (by norm_num)
  have hZI := isub (68414536607/5000000000) (8917288479/625000000) g3 g4 (by norm_num)
  have hPR2 : (12804912287/10000000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (6066221719/2500000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (32454937/1000000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (11870161219/10000000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (12804912287/10000000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (32454937/1000000000)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 24 σ t (65/128) (131/256) (114337/8192) (208791/1048576) (12804912287/10000000000) (32454937/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (114337/8192) ≤ t) (h4 : t ≤ (28591/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114337/8192) ≤ t ∧ t ≤ (28591/2048) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp143 rp144 h1 h2
  have hx2r : (39626184591787991859/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9908885519707402447/1024000000000000000) := imul_nn (39626184591787991859/4096000000000000000) (9908885519707402447/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3555425/1048576) (3558303/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6947/2048) (1439/1048576) (by norm_num) hx2
  have hc2r : (-484564739/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4842241/5000000) := cos_encl2 _ (6947/2048) (isub (-484564739/500000000) (-4842241/5000000) (imul_py (-1210986619/1250000000) (-2421970957/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-850457/2500000000) (850457/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1246075841/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-246555923/1000000000) := sin_encl2 _ (6947/2048) (iadd (-1246075841/5000000000) (-246555923/1000000000) (imul_py (-154928539/625000000) (-154928393/625000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-6647529/5000000000) (6647529/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-484564739/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4842241/5000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1246075841/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-246555923/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-340788633/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6792562157/10000000000) := imul_px (-340788633/500000000) (-6792562157/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-438175179/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-432327313/2500000000) := imul_px (-438175179/2500000000) (-432327313/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (159211367/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3207437843/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-438175179/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-432327313/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp146 rp147 h1 h2
  have hx3r : (62806016624669565493/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31410423945335350409/2048000000000000000) := imul_nn (62806016624669565493/4096000000000000000) (31410423945335350409/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (362693/131072) (363195/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5671/2048) (251/131072) (by norm_num) hx3
  have hc3r : (-1165124183/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9307035673/10000000000) := cos_encl2 _ (5671/2048) (isub (-1165124183/1250000000) (-9307035673/10000000000) (imul_py (-2328505777/2500000000) (-9314006029/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-1742589/2500000000) (1742589/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3622071123/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3657750099/10000000000) := sin_encl2 _ (5671/2048) (iadd (3622071123/10000000000) (3657750099/10000000000) (imul_nn (3639907273/10000000000) (3639913949/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-356723/200000000) (356723/200000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1165124183/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9307035673/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3622071123/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3657750099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5335488643/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2652341207/5000000000) := imul_px (-5335488643/10000000000) (-2652341207/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2064452921/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2093755799/10000000000) := imul_nn (2064452921/10000000000) (2093755799/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2151261303/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-2097244571/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (62350441/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (364446547/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp149 rp150 h1 h2
  have hx4r : (79252369183629150423/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1981777103940211049/102400000000000000) := imul_nn (79252369183629150423/4096000000000000000) (1981777103940211049/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (130853/262144) (132059/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (1027/2048) (603/262144) (by norm_num) hx4
  have hc4r : (4378856283/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (274370343/312500000) := cos_encl2 _ (1027/2048) (isub (4378856283/5000000000) (274370343/312500000) (imul_nn (8768770171/10000000000) (8768793371/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-2211521/2000000000) (2211521/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2393461103/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4827275979/10000000000) := sin_encl2 _ (1027/2048) (iadd (2393461103/5000000000) (4827275979/10000000000) (imul_nn (4807092733/10000000000) (1201776363/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-20170527/10000000000) (20170527/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4378856283/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (274370343/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2393461103/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4827275979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1077073069/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2171319413/5000000000) := imul_nn (1077073069/2500000000) (2171319413/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2354891167/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2387639169/10000000000) := imul_nn (2354891167/10000000000) (2387639169/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2157030973/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (449078851/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (666660843/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (688021429/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp152 rp153 h1 h2
  have hx5r : (184018302593871015279/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4601543935442879909/204800000000000000) := imul_nn (184018302593871015279/8192000000000000000) (4601543935442879909/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1894513/524288) (1897359/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3703/1024) (1423/524288) (by norm_num) hx5
  have hc5r : (-8907075973/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-888223587/1000000000) := cos_encl2 _ (3703/1024) (isub (-8907075973/10000000000) (-888223587/1000000000) (imul_py (-8894672303/10000000000) (-444731977/500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-1240367/1000000000) (1240367/1000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-918826221/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4545831193/10000000000) := sin_encl2 _ (3703/1024) (iadd (-918826221/2000000000) (-4545831193/10000000000) (imul_py (-2284994783/5000000000) (-1142493183/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-24141539/10000000000) (24141539/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8907075973/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-888223587/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-918826221/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4545831193/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3933594851/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3898038437/10000000000) := imul_px (-3933594851/10000000000) (-3898038437/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2028886979/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-249371681/1250000000) := imul_px (-2028886979/10000000000) (-249371681/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-888281939/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-826322091/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (637756393/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (189278067/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp155 rp156 h1 h2
  have hx6r : (204864402433021333777/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10245638996944953299/409600000000000000) := imul_nn (204864402433021333777/8192000000000000000) (10245638996944953299/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (201787/32768) (201989/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (6309/1024) (101/32768) (by norm_num) hx6
  have hc6r : (9921808551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9929361023/10000000000) := cos_encl2 _ (6309/1024) (isub (9921808551/10000000000) (9929361023/10000000000) (imul_nn (2481390303/2500000000) (4962804181/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-3752661/10000000000) (3752661/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1248090341/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-593448819/5000000000) := sin_encl2 _ (6309/1024) (iadd (-1248090341/10000000000) (-593448819/5000000000) (imul_py (-608748441/5000000000) (-1217491097/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-30593459/10000000000) (30593459/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9921808551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9929361023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1248090341/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-593448819/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (49579951/125000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1998648939/5000000000) := imul_nn (49579951/125000000) (1998648939/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-50244813/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-237240323/5000000000) := imul_px (-50244813/1000000000) (-237240323/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1094916101/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (18317607/78125000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (135308263/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (141315811/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp158 rp159 h1 h2
  have hx7r : (222489528712430531723/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13908879267916482141/512000000000000000) := imul_nn (222489528712430531723/8192000000000000000) (13908879267916482141/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2124967/1048576) (2131801/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4157/2048) (3417/1048576) (by norm_num) hx7
  have hc7r : (-2229816253/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-880236067/2000000000) := cos_encl2 _ (4157/2048) (isub (-2229816253/5000000000) (-880236067/2000000000) (imul_py (-4430418183/10000000000) (-2215197329/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29214323/10000000000) (29214323/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4475262219/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4489723447/5000000000) := sin_encl2 _ (4157/2048) (iadd (4475262219/5000000000) (4489723447/5000000000) (imul_nn (1792992373/2000000000) (8965009467/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-14437427/10000000000) (14437427/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2229816253/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-880236067/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4475262219/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4489723447/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1660152253/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1625984739/10000000000) := imul_px (-1660152253/10000000000) (-1625984739/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3306707527/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (167135397/500000000) := imul_nn (3306707527/10000000000) (167135397/500000000) hp7 hs7 (by norm_num)
  have hS7 : (529679949/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (718668957/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (344201579/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1812669781/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp161 rp162 h1 h2
  have hx8r : (237757107550940503637/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59453313118193665657/2048000000000000000) := imul_nn (237757107550940503637/8192000000000000000) (59453313118193665657/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4078863/1048576) (4086513/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3987/1024) (3825/1048576) (by norm_num) hx8
  have hc8r : (-7328417799/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-727853487/1000000000) := cos_encl2 _ (3987/1024) (isub (-7328417799/10000000000) (-727853487/1000000000) (imul_py (-7303500631/10000000000) (-3651726019/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-1557323/625000000) (1557323/625000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1714343049/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3402021633/5000000000) := sin_encl2 _ (3987/1024) (iadd (-1714343049/2500000000) (-3402021633/5000000000) (imul_py (-1366146091/2000000000) (-6830685007/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-26641741/10000000000) (26641741/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7328417799/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-727853487/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1714343049/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3402021633/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2549235741/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-313924857/1250000000) := imul_px (-2549235741/10000000000) (-313924857/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-596344899/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2347679413/10000000000) := imul_px (-596344899/2500000000) (-2347679413/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-126222237/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1792729899/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (528318097/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1277660149/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp164 rp165 h1 h2
  have hx9r : (62806016624696091677/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62820847890645340601/2048000000000000000) := imul_nn (62806016624696091677/2048000000000000000) (62820847890645340601/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (362693/65536) (363195/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (5671/1024) (251/65536) (by norm_num) hx9
  have hc9r : (45776141/62500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (737617411/1000000000) := cos_encl2 _ (5671/1024) (isub (45776141/62500000) (737617411/1000000000) (imul_nn (367507569/500000000) (735020529/1000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-1298441/500000000) (1298441/500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-680859949/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6752247831/10000000000) := sin_encl2 _ (5671/1024) (iadd (-680859949/1000000000) (-6752247831/10000000000) (imul_py (-3390224263/5000000000) (-1356079759/2000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-7037741/2500000000) (7037741/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (45776141/62500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (737617411/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-680859949/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6752247831/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2379332903/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1208440013/5000000000) := imul_nn (2379332903/10000000000) (1208440013/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2230908309/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-548383567/2500000000) := imul_px (-2230908309/10000000000) (-548383567/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (359777111/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (624150127/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-234854423/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-915874119/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp167 rp168 h1 h2
  have hx10r : (26327067177755321807/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32916605196909136179/1024000000000000000) := imul_nn (26327067177755321807/819200000000000000) (32916605196909136179/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (756655/1048576) (765009/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (743/1024) (4177/1048576) (by norm_num) hx10
  have hc10r : (7454614567/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7507540827/10000000000) := cos_encl2 _ (743/1024) (isub (7454614567/10000000000) (7507540827/10000000000) (imul_nn (3740524009/5000000000) (467569211/625000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-26433451/10000000000) (26433451/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6605885403/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6665540001/10000000000) := sin_encl2 _ (743/1024) (iadd (6605885403/10000000000) (6665540001/10000000000) (imul_nn (6635686377/10000000000) (6635739027/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-14900487/5000000000) (14900487/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7454614567/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7507540827/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6605885403/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6665540001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1147298043/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2331768217/10000000000) := imul_nn (1147298043/5000000000) (2331768217/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (2033349767/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (129390691/625000000) := imul_nn (2033349767/10000000000) (129390691/625000000) hp10 hs10 (by norm_num)
  have hS10 : (2654373197/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (369489793/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (214769413/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1154376937/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp170 rp171 h1 h2
  have hx11r : (137084075902920105629/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68558223744603728433/2048000000000000000) := imul_nn (137084075902920105629/4096000000000000000) (68558223744603728433/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2151209/1048576) (2159831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2105/1024) (4311/1048576) (by norm_num) hx11
  have hc11r : (-4697287533/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1156124991/2500000000) := cos_encl2 _ (2105/1024) (isub (-4697287533/10000000000) (-1156124991/2500000000) (imul_py (-932182689/2000000000) (-1165218513/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-4546761/1250000000) (4546761/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (88281289/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1108316051/1250000000) := sin_encl2 _ (2105/1024) (iadd (88281289/100000000) (1108316051/1250000000) (imul_nn (8847291267/10000000000) (8847366041/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-19162367/10000000000) (19162367/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4697287533/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1156124991/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (88281289/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1108316051/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-347500239/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-33892563/250000000) := imul_px (-347500239/2500000000) (-33892563/250000000) hp11 hc11 (by norm_num)
  have hi11 : (20218937/78125000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (524748927/2000000000) := imul_nn (20218937/78125000) (524748927/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (1264372241/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (100013489/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (861775397/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (944530393/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp173 rp174 h1 h2
  have hx12r : (284116771616703422231/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (71045966024114239763/2048000000000000000) := imul_nn (284116771616703422231/8192000000000000000) (71045966024114239763/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (856239/262144) (858449/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (3349/1024) (1105/262144) (by norm_num) hx12
  have hc12r : (-1240304809/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2477878069/2500000000) := cos_encl2 _ (3349/1024) (isub (-1240304809/1250000000) (-2477878069/2500000000) (imul_py (-9917019427/10000000000) (-9916931321/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-1083809/2000000000) (1083809/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1327386417/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4975079/40000000) := sin_encl2 _ (3349/1024) (iadd (-1327386417/10000000000) (-4975079/40000000) (imul_py (-257116759/2000000000) (-321393093/2500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-20901311/5000000000) (20901311/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1240304809/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2477878069/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1327386417/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4975079/40000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1404646001/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-43423259/156250000) := imul_px (-1404646001/5000000000) (-43423259/156250000) hp12 hc12 (by norm_num)
  have hi12 : (-75163299/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-87185139/2500000000) := imul_px (-75163299/2000000000) (-87185139/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-1544919761/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-73679547/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3071285093/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (428672627/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp176 rp177 h1 h2
  have hx13r : (293268614683972507863/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7333446707920833613/204800000000000000) := imul_nn (293268614683972507863/8192000000000000000) (7333446707920833613/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (574549/131072) (575659/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (4493/1024) (555/131072) (by norm_num) hx13
  have hc13r : (-1615157699/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3150025503/10000000000) := cos_encl2 _ (4493/1024) (isub (-1615157699/5000000000) (-3150025503/10000000000) (imul_py (-3190184751/10000000000) (-63803123/200000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-40130647/10000000000) (40130647/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9490993209/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9463891757/10000000000) := sin_encl2 _ (4493/1024) (iadd (-9490993209/10000000000) (-9463891757/10000000000) (imul_py (-1895496993/2000000000) (-9477400001/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-3377061/2500000000) (3377061/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1615157699/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3150025503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9490993209/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9463891757/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-878154277/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-423894809/5000000000) := imul_px (-878154277/10000000000) (-423894809/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2580106043/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-509417411/2000000000) := imul_px (-2580106043/10000000000) (-509417411/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1211537019/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-202666237/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (9823581/200000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (882293961/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp179 rp180 h1 h2
  have hx14r : (3771773723701406323/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9431661013881925229/256000000000000000) := imul_nn (3771773723701406323/102400000000000000) (9431661013881925229/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1420243/262144) (1422637/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11105/2048) (1197/262144) (by norm_num) hx14
  have hc14r : (6483445833/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1310554369/2000000000) := cos_encl2 _ (11105/2048) (isub (6483445833/10000000000) (1310554369/2000000000) (imul_nn (3259037431/5000000000) (203691963/312500000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-34629029/10000000000) (34629029/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-761354937/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1510788823/2000000000) := sin_encl2 _ (11105/2048) (iadd (-761354937/1000000000) (-1510788823/2000000000) (imul_py (-3791893137/5000000000) (-7583707211/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-3720387/1250000000) (3720387/1250000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6483445833/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1310554369/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-761354937/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1510788823/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (336000863/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (214445603/1250000000) := imul_nn (336000863/2000000000) (214445603/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-1993284337/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1957394113/10000000000) := imul_px (-1993284337/10000000000) (-1957394113/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-743069723/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-155548773/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1502105287/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-134387519/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp182 rp183 h1 h2
  have hx15r : (309630335843316022327/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (302444778514604869/8000000000000000) := imul_nn (309630335843316022327/8192000000000000000) (302444778514604869/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (51147/524288) (55861/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (209/2048) (2357/524288) (by norm_num) hx15
  have hc15r : (9943292979/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1244069153/1250000000) := cos_encl2 _ (209/2048) (isub (9943292979/10000000000) (1244069153/1250000000) (imul_nn (9947872837/10000000000) (4973986683/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-2289929/5000000000) (2289929/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (608753/6250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (66466233/625000000) := sin_encl2 _ (209/2048) (iadd (608753/6250000) (66466233/625000000) (imul_nn (254681779/2500000000) (254684353/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-11180579/2500000000) (11180579/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9943292979/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1244069153/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (608753/6250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (66466233/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (155446889/625000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2515943639/10000000000) := imul_nn (155446889/625000000) (2515943639/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (48726237/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (134418007/5000000000) := imul_nn (48726237/2000000000) (134418007/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1744080501/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2204846093/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-629237051/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-403132069/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp185 rp186 h1 h2
  have hx16r : (158504738367311238877/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19817771039395791879/512000000000000000) := imul_nn (158504738367311238877/4096000000000000000) (19817771039395791879/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (130853/131072) (132059/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1027/1024) (603/131072) (by norm_num) hx16
  have hc16r : (5339505781/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (338570761/625000000) := cos_encl2 _ (1027/1024) (isub (5339505781/10000000000) (338570761/625000000) (imul_nn (134457263/250000000) (5378347437/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-38784739/10000000000) (38784739/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2101417611/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1691049221/2000000000) := sin_encl2 _ (1027/1024) (iadd (2101417611/2500000000) (1691049221/2000000000) (imul_nn (4215206833/5000000000) (8430502883/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-12371611/5000000000) (12371611/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5339505781/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (338570761/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2101417611/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1691049221/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1292200731/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (132526429/1000000000) := imul_nn (1292200731/10000000000) (132526429/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (101711787/500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2068518057/10000000000) := imul_nn (101711787/500000000) (2068518057/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (189767577/625000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3530110383/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (387880819/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1262253919/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp188 rp189 h1 h2
  have hx17r : (80985278529812023003/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (81004402719936860601/2048000000000000000) := imul_nn (80985278529812023003/2048000000000000000) (81004402719936860601/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1934009/1048576) (1943879/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3787/2048) (4935/1048576) (by norm_num) hx17
  have hc17r : (-2792705371/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-540433919/2000000000) := cos_encl2 _ (3787/2048) (isub (-2792705371/10000000000) (-540433919/2000000000) (imul_py (-1373726349/5000000000) (-686855567/2500000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-45252673/10000000000) (45252673/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9602133443/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9628101061/10000000000) := sin_encl2 _ (3787/2048) (iadd (9602133443/10000000000) (9628101061/10000000000) (imul_nn (9615064007/10000000000) (9615170497/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-3232641/2500000000) (3232641/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2792705371/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-540433919/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9602133443/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9628101061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-13250067/200000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-126793951/2000000000) := imul_px (-13250067/200000000) (-126793951/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (1126402689/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (571009859/2500000000) := imul_nn (1126402689/5000000000) (571009859/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (1186888941/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (724035157/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (378570877/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (709258671/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp191 rp192 h1 h2
  have hx18r : (41309554460308278311/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4131930946501742123/102400000000000000) := imul_nn (41309554460308278311/1024000000000000000) (4131930946501742123/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1385253/524288) (1390299/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5421/2048) (2523/524288) (by norm_num) hx18
  have hc18r : (-8824335169/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8778546111/10000000000) := cos_encl2 _ (5421/2048) (isub (-8824335169/10000000000) (-8778546111/10000000000) (imul_py (-2200372899/2500000000) (-2200347421/2500000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-22843573/10000000000) (22843573/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1176140601/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2394663581/5000000000) := sin_encl2 _ (5421/2048) (iadd (1176140601/2500000000) (2394663581/5000000000) (imul_nn (47469173/100000000) (2373486133/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-2647181/625000000) (2647181/625000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8824335169/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8778546111/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1176140601/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2394663581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1016738411/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1000105633/5000000000) := imul_px (-1016738411/5000000000) (-1000105633/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (267986253/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1103650937/10000000000) := imul_nn (267986253/2500000000) (1103650937/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (17015053/500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (447964681/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1025128007/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1162486073/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp194 rp195 h1 h2
  have hx19r : (336658319560845659163/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10523056856671662947/256000000000000000) := imul_nn (336658319560845659163/8192000000000000000) (10523056856671662947/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (890469/262144) (893083/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6967/2048) (1307/262144) (by norm_num) hx19
  have hc19r : (-967605401/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1930054697/2000000000) := cos_encl2 _ (6967/2048) (isub (-967605401/1000000000) (-1930054697/2000000000) (imul_py (-9663223801/10000000000) (-4831551847/5000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-12830209/10000000000) (12830209/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1310762121/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-39455223/156250000) := sin_encl2 _ (6967/2048) (iadd (-1310762121/5000000000) (-39455223/156250000) (imul_py (-10293381/40000000) (-160832079/625000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-3011187/625000000) (3011187/625000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-967605401/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1930054697/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1310762121/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-39455223/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1084679649/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2138834183/10000000000) := imul_px (-1084679649/5000000000) (-2138834183/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-587742481/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-6995713/125000000) := imul_px (-587742481/10000000000) (-6995713/125000000) hp19 hs19 (by norm_num)
  have hS19 : (-914529119/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1242904821/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3512769547/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1022571813/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp197 rp198 h1 h2
  have hx20r : (342523040961234963513/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85650981433207774217/2048000000000000000) := imul_nn (342523040961234963513/8192000000000000000) (85650981433207774217/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4312465/1048576) (4322927/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8433/2048) (5231/1048576) (by norm_num) hx20
  have hc20r : (-1128806759/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5561320843/10000000000) := cos_encl2 _ (8433/2048) (isub (-1128806759/2000000000) (-5561320843/10000000000) (imul_py (-2801356089/5000000000) (-280132123/500000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-41321617/10000000000) (41321617/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8311042277/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2063759759/2500000000) := sin_encl2 _ (8433/2048) (iadd (-8311042277/10000000000) (-2063759759/2500000000) (imul_py (-258846631/312500000) (-8282989121/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-5590017/2000000000) (5590017/2000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1128806759/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5561320843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8311042277/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2063759759/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1232851099/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-600324707/5000000000) := imul_px (-1232851099/10000000000) (-600324707/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1815417479/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-356440783/2000000000) := imul_px (-1815417479/10000000000) (-356440783/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-3061909337/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-488710847/2000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (424338017/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2308083337/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp200 rp201 h1 h2
  have hx21r : (348101561961875310097/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (544037131356100207/12800000000000000) := imul_nn (348101561961875310097/8192000000000000000) (544037131356100207/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5026611/1048576) (5037261/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (2457/512) (5325/1048576) (by norm_num) hx21
  have hc21r : (406355371/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (91390899/1000000000) := cos_encl2 _ (2457/512) (isub (406355371/5000000000) (91390899/1000000000) (imul_nn (863304299/10000000000) (863315433/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-50593557/10000000000) (50593557/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-622940551/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9958151971/10000000000) := sin_encl2 _ (2457/512) (iadd (-622940551/625000000) (-9958151971/10000000000) (imul_py (-9962664627/10000000000) (-62265851/62500000) pt57.2 hd21.1 (by norm_num)) (imul_px (-4384189/10000000000) (4384189/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (406355371/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (91390899/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-622940551/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9958151971/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (85566023/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (38948767/2000000000) := imul_nn (85566023/5000000000) (38948767/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-212386717/1000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2096882497/10000000000) := imul_px (-212386717/1000000000) (-2096882497/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2890777291/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2811013/12500000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-213257551/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (5280021/250000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp203 rp204 h1 h2
  have hx22r : (353420520989521956701/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (88375994783993258883/2048000000000000000) := imul_nn (353420520989521956701/8192000000000000000) (88375994783993258883/2048000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2853719/524288) (2859177/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5579/1024) (2729/524288) (by norm_num) hx22
  have hc22r : (6673523897/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6750782109/10000000000) := cos_encl2 _ (5579/1024) (isub (6673523897/10000000000) (6750782109/10000000000) (imul_nn (3356053769/5000000000) (1678049617/2500000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-38583641/10000000000) (38583641/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-930940171/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-737754489/1000000000) := sin_encl2 _ (5579/1024) (iadd (-930940171/1250000000) (-737754489/1000000000) (imul_py (-3706291669/5000000000) (-185312073/250000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-3493803/1000000000) (3493803/1000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6673523897/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6750782109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-930940171/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-737754489/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1372182873/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1404932457/10000000000) := imul_nn (1372182873/10000000000) (1404932457/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1549933671/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-151694081/1000000000) := imul_px (-1549933671/10000000000) (-151694081/1000000000) hp22 hs22 (by norm_num)
  have hS22 : (-759297209/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-843877943/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1976448773/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-130573997/1000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3413641/16777216) := rpow_mid 23 (by norm_num) rp206 rp207 h1 h2
  have hx23r : (179251501083291644711/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (89646915127655973777/2048000000000000000) := imul_nn (179251501083291644711/4096000000000000000) (89646915127655973777/2048000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1589499/262144) (1592325/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12429/2048) (1413/262144) (by norm_num) hx23
  have hc23r : (1219946007/1250000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1956527961/2000000000) := cos_encl2 _ (12429/2048) (isub (1219946007/1250000000) (1956527961/2000000000) (imul_nn (9771032957/10000000000) (1221396863/1250000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-11464901/10000000000) (11464901/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2179671089/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-414860731/2000000000) := sin_encl2 _ (12429/2048) (iadd (-2179671089/10000000000) (-414860731/2000000000) (imul_py (-1063501411/5000000000) (-1063485961/5000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-52668267/10000000000) (52668267/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (1219946007/1250000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (1956527961/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2179671089/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-414860731/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1961591497/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (995231281/5000000000) := imul_nn (1961591497/10000000000) (995231281/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-44349519/1000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-416917673/10000000000) := imul_px (-44349519/1000000000) (-416917673/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (442997079/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1146584619/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2419943963/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1722657643/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (208791/1048576) := rpow_mid 24 (by norm_num) rp209 rp210 h1 h2
  have hx24r : (363369140800385053337/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (90863737063503770213/2048000000000000000) := imul_nn (363369140800385053337/8192000000000000000) (90863737063503770213/2048000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (196093/524288) (201731/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (777/2048) (2819/524288) (by norm_num) hx24
  have hc24r : (9268842713/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (290900123/312500000) := cos_encl2 _ (777/2048) (isub (9268842713/10000000000) (290900123/312500000) (imul_nn (2322189047/2500000000) (9288890461/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-796539/400000000) (796539/400000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (3653583051/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1876762947/5000000000) := sin_encl2 _ (777/2048) (iadd (3653583051/10000000000) (1876762947/5000000000) (imul_nn (462940963/1250000000) (3703581241/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-49944653/10000000000) (49944653/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9268842713/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (290900123/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (3653583051/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1876762947/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (227853239/1250000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (92677807/500000000) := imul_nn (227853239/1250000000) (92677807/500000000) hp24 hc24 (by norm_num)
  have hi24 : (28740787/400000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (239167/3200000) := imul_nn (28740787/400000000) (239167/3200000) hp24 hs24 (by norm_num)
  have hS24 : (2265822991/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3000140759/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-53169509/312500000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-30476899/312500000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3272117/16777216) := rpow_mid 25 (by norm_num) rp212 rp213 h1 h2
  have hx25r : (46004575648480931159/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (92030878708832409509/2048000000000000000) := imul_nn (46004575648480931159/1024000000000000000) (92030878708832409509/2048000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (989617/1048576) (1001039/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (243/256) (5711/1048576) (by norm_num) hx25
  have hc25r : (5778820183/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5867461303/10000000000) := cos_encl2 _ (243/256) (isub (5778820183/10000000000) (5867461303/10000000000) (imul_nn (2911548779/5000000000) (727897991/1250000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-354219/80000000) (354219/80000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8097772001/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1632264751/2000000000) := sin_encl2 _ (243/256) (iadd (8097772001/10000000000) (1632264751/2000000000) (imul_nn (8129487589/10000000000) (8129608167/10000000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-7928897/2500000000) (7928897/2500000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (5778820183/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5867461303/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8097772001/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (1632264751/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (556489223/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (28608769/250000000) := imul_nn (556489223/5000000000) (28608769/250000000) hp25 hc25 (by norm_num)
  have hi25 : (1559599609/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (198966311/1250000000) := imul_nn (1559599609/10000000000) (198966311/1250000000) hp25 hs25 (by norm_num)
  have hS25 : (3378801437/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4144491519/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-141824679/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (15411743/250000000) := SI_step 24 hI24 hi25 (by norm_num)
  have e1 := imul_py (-50996673/250000000) (-1649805389/10000000000) hM hS25 (by norm_num)
  have e2 := imul_px (-197993623/1000000000) (8606194221/10000000000) hT hI25 (by norm_num)
  have e3 := icmul (556489223/200000000) (28608769/10000000) (((25:ℕ)):ℝ) (by positivity) hr25 (by norm_num)
  have hPR : (11902329/5000000) ≤ PRe 25 σ t ∧ PRe 25 σ t ≤ (4445644729/1250000000) := iadd (11902329/5000000) (4445644729/1250000000) (iadd (-80396063/200000000) (217387151/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9431689939/2000000000) (57858963389/10000000000) hT hS25 (by norm_num)
  have f2 := imul_nx (-303418691/10000000000) (13960867/2000000000) hM hI25 (by norm_num)
  have f3 := icmul (1559599609/400000000) (198966311/50000000) (((25:ℕ)):ℝ) (by positivity) hi25 (by norm_num)
  have hPI : (182384579/250000000) ≤ PIm 25 σ t ∧ PIm 25 σ t ≤ (3834478371/2000000000) := isub (182384579/250000000) (3834478371/2000000000) (isub (588608067/125000000) (45439361/7812500) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (131/256) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-28161757/500000000) (-271723253/5000000000) hM hr25 (by norm_num)
  have u2 := imul_nn (21767570861/10000000000) (2777659081/1250000000) hT hi25 (by norm_num)
  have hY := iadd (21204335721/10000000000) (10838913071/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (15534010813/10000000000) (7987825337/5000000000) hT hr25 (by norm_num)
  have v2 := imul_py (-15668597/200000000) (-380761623/5000000000) hM hi25 (by norm_num)
  have hYI := isub (16295534059/10000000000) (4189770131/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-2518615723/10000000000) (-1239776611/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-30491563119/156250000) (-1950500841289/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1090402603/5000000000) (1635990143/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-44663095589/2000000000) (-8683461581/400000000) hw hr25 (by norm_num)
  have g2 := imul_nn (170059147/5000000000) (260405539/5000000000) hwi hi25 (by norm_num)
  have hZ := iadd (-222975359651/10000000000) (-216565728447/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (121359459/5000000000) (374429313/10000000000) hwi hr25 (by norm_num)
  have g4 := imul_py (-155309922059/5000000000) (-152100017471/5000000000) hw hi25 (by norm_num)
  have hZI := isub (15222137693/500000000) (310994273431/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1222249373/1000000000) ≤ PRe2 25 σ t ∧ PRe2 25 σ t ≤ (24241104211/10000000000) := PRe2_encl 25 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-69347923/10000000000) ≤ PIm2 25 σ t ∧ PIm2 25 σ t ≤ (2412254481/2000000000) := PIm2_encl 25 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1222249373/1000000000)^2 ≤ PRe2 25 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 25 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 25 σ t (65/128) (131/256) (28591/2048) (3272117/16777216) (1222249373/1000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp25.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (57155/4096) ≤ t) (h4 : t ≤ (114337/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57155/4096) ≤ t ∧ t ≤ (114337/8192) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp237 rp238 h1 h2
  have hx2r : (3961682710485044517/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39626184591892038529/4096000000000000000) := imul_nn (3961682710485044517/409600000000000000) (39626184591892038529/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3553509/1048576) (3556123/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6943/2048) (1307/1048576) (by norm_num) hx2
  have hc2r : (-4847891087/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9689642271/10000000000) := cos_encl2 _ (6943/2048) (isub (-4847891087/5000000000) (-9689642271/10000000000) (imul_py (-2423178997/2500000000) (-9692708457/10000000000) pt72.1 hd2.1 (by norm_num)) (imul_nx (-1533093/5000000000) (1533093/5000000000) pt72.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2472011751/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2447846821/10000000000) := sin_encl2 _ (6943/2048) (iadd (-2472011751/10000000000) (-2447846821/10000000000) (imul_py (-1229965121/5000000000) (-245992833/1000000000) pt72.2 hd2.1 (by norm_num)) (imul_nx (-12081509/10000000000) (12081509/10000000000) pt72.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4847891087/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9689642271/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2472011751/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2447846821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3400245417/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-211806409/312500000) := imul_px (-3400245417/5000000000) (-211806409/312500000) hp2 hc2 (by norm_num)
  have hi2 : (-866917849/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1712243669/10000000000) := imul_px (-866917849/5000000000) (-1712243669/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1599754583/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (100693591/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-866917849/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1712243669/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp239 rp240 h1 h2
  have hx3r : (6279118535877255859/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125612033249547338663/8192000000000000000) := imul_nn (6279118535877255859/409600000000000000) (125612033249547338663/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2897363/1048576) (2901549/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5663/2048) (2093/1048576) (by norm_num) hx3
  have hc3r : (-2326767913/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9292377161/10000000000) := cos_encl2 _ (5663/2048) (isub (-2326767913/2500000000) (-9292377161/10000000000) (imul_py (-929973367/1000000000) (-9299715143/10000000000) pt75.1 hd3.1 (by norm_num)) (imul_px (-3668991/5000000000) (3668991/5000000000) pt75.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (182884951/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3694831633/10000000000) := sin_encl2 _ (5663/2048) (iadd (182884951/500000000) (3694831633/10000000000) (imul_nn (114883177/312500000) (3676268989/10000000000) pt75.2 hd3.1 (by norm_num)) (imul_nx (-4640661/2500000000) (4640661/2500000000) pt75.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2326767913/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9292377161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (182884951/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3694831633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1060941139/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5273647203/10000000000) := imul_px (-1060941139/2000000000) (-5273647203/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (518958009/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2105924951/10000000000) := imul_nn (518958009/2500000000) (2105924951/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2105196529/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-2051452291/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (170998169/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (196840641/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp241 rp242 h1 h2
  have hx4r : (7923365420975404449/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7925236918373331143/409600000000000000) := imul_nn (7923365420975404449/409600000000000000) (7925236918373331143/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (518621/1048576) (523811/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (509/1024) (2595/1048576) (by norm_num) hx4
  have hc4r : (8778005617/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8801634681/10000000000) := cos_encl2 _ (509/1024) (isub (8778005617/10000000000) (8801634681/10000000000) (imul_nn (878980669/1000000000) (1098729201/1250000000) pt78.1 hd4.1 (by norm_num)) (imul_px (-11801073/10000000000) (11801073/10000000000) pt78.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (474675687/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (479027737/1000000000) := sin_encl2 _ (509/1024) (iadd (474675687/1000000000) (479027737/1000000000) (imul_nn (2384254909/5000000000) (2384262211/5000000000) pt78.2 hd4.1 (by norm_num)) (imul_px (-5438237/2500000000) (5438237/2500000000) pt78.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8778005617/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8801634681/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (474675687/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (479027737/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2147477129/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4329902061/10000000000) := imul_nn (2147477129/5000000000) (4329902061/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1161260571/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (294567893/1250000000) := imul_nn (1161260571/5000000000) (294567893/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (2189757729/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (227844977/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (66612937/250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1375112213/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp243 rp244 h1 h2
  have hx5r : (18397484777023531977/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18401830259407945163/819200000000000000) := imul_nn (18397484777023531977/819200000000000000) (18401830259407945163/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3783325/1048576) (3789155/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7395/2048) (2915/1048576) (by norm_num) hx5
  have hc5r : (-8931661127/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8906483863/10000000000) := cos_encl2 _ (7395/2048) (isub (-8931661127/10000000000) (-8906483863/10000000000) (imul_py (-139360777/156250000) (-4459527631/5000000000) pt81.1 hd5.1 (by norm_num)) (imul_nx (-12571399/10000000000) (12571399/10000000000) pt81.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4546944477/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1124334391/2500000000) := sin_encl2 _ (7395/2048) (iadd (-4546944477/10000000000) (-1124334391/2500000000) (imul_py (-2261074879/5000000000) (-4522132283/10000000000) pt81.2 hd5.1 (by norm_num)) (imul_nx (-24794719/10000000000) (24794719/10000000000) pt81.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8931661127/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8906483863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4546944477/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1124334391/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-48996647/125000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1942091747/5000000000) := imul_px (-48996647/125000000) (-1942091747/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1995463377/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-980661089/5000000000) := imul_px (-1995463377/10000000000) (-980661089/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1729974031/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-401433431/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (669054103/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (98612781/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp245 rp246 h1 h2
  have hx6r : (20481602492735220151/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (40972880486645976893/1638400000000000000) := imul_nn (20481602492735220151/819200000000000000) (40972880486645976893/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (403193/65536) (403591/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (6303/1024) (199/65536) (by norm_num) hx6
  have hc6r : (9914385061/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2480544427/2500000000) := cos_encl2 _ (6303/1024) (isub (9914385061/10000000000) (2480544427/2500000000) (imul_nn (9918258521/10000000000) (1239788031/1250000000) pt84.1 hd6.1 (by norm_num)) (imul_nx (-193673/500000000) (193673/500000000) pt84.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1305750433/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1245510707/10000000000) := sin_encl2 _ (6303/1024) (iadd (-1305750433/10000000000) (-1245510707/10000000000) (imul_py (-1275633511/10000000000) (-1275627629/10000000000) pt84.2 hd6.1 (by norm_num)) (imul_px (-15058461/5000000000) (15058461/5000000000) pt84.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9914385061/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2480544427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1305750433/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1245510707/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (157431411/400000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1983273307/5000000000) := imul_nn (157431411/400000000) (1983273307/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-20879771/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-49443941/1000000000) := imul_px (-20879771/400000000) (-49443941/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (551452811/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (236081289/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (36764957/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (147231419/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp247 rp248 h1 h2
  have hx7r : (22243698913840606349/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55622382178159799187/2048000000000000000) := imul_nn (22243698913840606349/819200000000000000) (55622382178159799187/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1059171/524288) (1062557/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (259/128) (1693/524288) (by norm_num) hx7
  have hc7r : (-4402462021/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1086090049/2500000000) := cos_encl2 _ (259/128) (isub (-4402462021/10000000000) (-1086090049/2500000000) (imul_py (-437342251/1000000000) (-4373399707/10000000000) pt87.1 hd7.1 (by norm_num)) (imul_px (-29039511/10000000000) (29039511/10000000000) pt87.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8978782151/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9007073837/10000000000) := sin_encl2 _ (259/128) (iadd (8978782151/10000000000) (9007073837/10000000000) (imul_nn (179858091/200000000) (4496475719/5000000000) pt87.2 hd7.1 (by norm_num)) (imul_nx (-14122399/10000000000) (14122399/10000000000) pt87.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4402462021/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1086090049/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8978782151/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9007073837/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1626459561/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-398209851/2500000000) := imul_px (-1626459561/10000000000) (-398209851/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (3292028599/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (665520397/2000000000) := imul_nn (3292028599/10000000000) (665520397/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (579351683/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (383986743/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3439088427/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3622064823/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp249 rp250 h1 h2
  have hx8r : (23770096262931517331/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (237757107551149282999/8192000000000000000) := imul_nn (23770096262931517331/819200000000000000) (237757107551149282999/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2035857/524288) (2039663/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (995/256) (1903/524288) (by norm_num) hx8
  have hc8r : (-737463567/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-457835253/625000000) := cos_encl2 _ (995/256) (isub (-737463567/1000000000) (-457835253/625000000) (imul_py (-1837506017/2500000000) (-146999513/200000000) pt90.1 hd8.1 (by norm_num)) (imul_nx (-12305801/5000000000) (12305801/5000000000) pt90.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-170183081/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3376961017/5000000000) := sin_encl2 _ (995/256) (iadd (-170183081/250000000) (-3376961017/5000000000) (imul_py (-6780644971/10000000000) (-6780600303/10000000000) pt90.2 hd8.1 (by norm_num)) (imul_nx (-26678269/10000000000) (26678269/10000000000) pt90.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-737463567/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-457835253/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-170183081/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3376961017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2544559849/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2507109261/10000000000) := imul_px (-2544559849/10000000000) (-2507109261/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2348813171/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-462306593/2000000000) := imul_px (-2348813171/10000000000) (-462306593/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-982604083/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-69565431/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (136284407/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (655265929/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp251 rp252 h1 h2
  have hx9r : (6279118535879907851/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251224066498993260407/8192000000000000000) := imul_nn (6279118535879907851/204800000000000000) (251224066498993260407/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2897747/524288) (2901677/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11327/2048) (1965/524288) (by norm_num) hx9
  have hc9r : (3637341011/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3662980449/5000000000) := cos_encl2 _ (11327/2048) (isub (3637341011/5000000000) (3662980449/5000000000) (imul_nn (3650147911/5000000000) (3650173549/5000000000) pt93.1 hd9.1 (by norm_num)) (imul_nx (-128069/50000000) (128069/50000000) pt93.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1372292391/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3403345713/5000000000) := sin_encl2 _ (11327/2048) (iadd (-1372292391/2000000000) (-3403345713/5000000000) (imul_py (-6834100691/10000000000) (-683405269/1000000000) pt93.2 hd9.1 (by norm_num)) (imul_px (-1710079/625000000) (1710079/625000000) pt93.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3637341011/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3662980449/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1372292391/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3403345713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (468611057/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1189956399/5000000000) := imul_nn (468611057/2000000000) (1189956399/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2229015599/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2192323221/10000000000) := imul_px (-2229015599/10000000000) (-2192323221/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (377847119/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (640777023/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1138740343/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-881791363/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp253 rp254 h1 h2
  have hx10r : (2632085019800424041/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131635335888881113053/4096000000000000000) := imul_nn (2632085019800424041/81920000000000000) (131635335888881113053/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (748613/1048576) (756667/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (735/1024) (4027/1048576) (by norm_num) hx10
  have hc10r : (3753702869/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3778989611/5000000000) := cos_encl2 _ (735/1024) (isub (3753702869/5000000000) (3778989611/5000000000) (imul_nn (58848943/78125000) (58849377/78125000) pt96.1 hd10.1 (by norm_num)) (imul_px (-12629483/5000000000) (12629483/5000000000) pt96.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1637028363/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3303009987/5000000000) := sin_encl2 _ (735/1024) (iadd (1637028363/2500000000) (3303009987/5000000000) (imul_nn (6577042461/10000000000) (1315418193/2000000000) pt96.2 hd10.1 (by norm_num)) (imul_px (-28929009/10000000000) (28929009/10000000000) pt96.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3753702869/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3778989611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1637028363/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3303009987/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (91606157/400000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (581603723/2500000000) := imul_nn (91606157/400000000) (581603723/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (998759641/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2033393159/10000000000) := imul_nn (998759641/5000000000) (2033393159/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (667000261/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (593438383/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (858778939/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (287900449/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp255 rp256 h1 h2
  have hx11r : (13705170431673734027/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274168151806049333631/8192000000000000000) := imul_nn (13705170431673734027/409600000000000000) (274168151806049333631/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (267889/131072) (268943/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (2097/1024) (527/131072) (by norm_num) hx11
  have hc11r : (-4627369707/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4555896901/10000000000) := cos_encl2 _ (2097/1024) (isub (-4627369707/10000000000) (-4555896901/10000000000) (imul_py (-2295825931/5000000000) (-2295807373/5000000000) pt99.1 hd11.1 (by norm_num)) (imul_px (-7143569/2000000000) (7143569/2000000000) pt99.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4432487819/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8901970671/10000000000) := sin_encl2 _ (2097/1024) (iadd (4432487819/5000000000) (8901970671/10000000000) (imul_nn (8883437251/10000000000) (4441754529/5000000000) pt99.2 hd11.1 (by norm_num)) (imul_nx (-18461613/10000000000) (18461613/10000000000) pt99.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4627369707/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4555896901/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4432487819/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8901970671/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-42392037/312500000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-330784827/2500000000) := imul_px (-42392037/312500000) (-330784827/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (1287298417/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (260967379/1000000000) := imul_nn (1287298417/5000000000) (260967379/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (65572793/500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1644052607/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3433375773/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1880637793/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp257 rp258 h1 h2
  have hx12r : (28404967913715917153/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284116771616912658941/8192000000000000000) := imul_nn (28404967913715917153/819200000000000000) (284116771616912658941/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (213523/65536) (214061/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (6681/2048) (269/65536) (by norm_num) hx12
  have hc12r : (-124153597/125000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9922326611/10000000000) := cos_encl2 _ (6681/2048) (isub (-124153597/125000000) (-9922326611/10000000000) (imul_py (-9927349/10000000) (-9927265371/10000000000) pt102.1 hd12.1 (by norm_num)) (imul_nx (-123469/250000000) (123469/250000000) pt102.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1243969381/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-581231683/5000000000) := sin_encl2 _ (6681/2048) (iadd (-1243969381/10000000000) (-581231683/5000000000) (imul_py (-601610721/5000000000) (-240642261/2000000000) pt102.2 hd12.1 (by norm_num)) (imul_nx (-40747939/10000000000) (40747939/10000000000) pt102.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-124153597/125000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9922326611/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1243969381/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-581231683/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1392458387/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1377623119/5000000000) := imul_px (-1392458387/5000000000) (-1377623119/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-174398451/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-40349317/1250000000) := imul_px (-174398451/5000000000) (-40349317/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-736730457/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1111193631/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3084578871/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (68769621/200000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp259 rp260 h1 h2
  have hx13r : (29319936105132107169/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29326861468418185891/819200000000000000) := imul_nn (29319936105132107169/819200000000000000) (29326861468418185891/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4587527/1048576) (4596729/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8969/2048) (4601/1048576) (by norm_num) hx13
  have hc13r : (-82755317/250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3227244793/10000000000) := cos_encl2 _ (8969/2048) (isub (-82755317/250000000) (-3227244793/10000000000) (imul_py (-3268744471/10000000000) (-1634356501/5000000000) pt105.1 hd13.1 (by norm_num)) (imul_nx (-41468209/10000000000) (41468209/10000000000) pt105.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9465020511/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9436243973/10000000000) := sin_encl2 _ (8969/2048) (iadd (-9465020511/10000000000) (-9436243973/10000000000) (imul_py (-2362669433/2500000000) (-73832709/78125000) pt105.2 hd13.1 (by norm_num)) (imul_nx (-14342779/10000000000) (14342779/10000000000) pt105.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-82755317/250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3227244793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9465020511/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9436243973/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-890902963/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-171982637/2000000000) := imul_px (-890902963/10000000000) (-171982637/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2547393667/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-628581897/2500000000) := imul_px (-2547393667/10000000000) (-628581897/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-2364363877/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1924909/9765625) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (134296301/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (462076731/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp261 rp262 h1 h2
  have hx14r : (377088304185266149/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37717737237040246403/1024000000000000000) := imul_nn (377088304185266149/10240000000000000) (37717737237040246403/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1417963/262144) (1420309/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11087/2048) (1173/262144) (by norm_num) hx14
  have hc14r : (6416983219/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6485427293/10000000000) := cos_encl2 _ (11087/2048) (isub (6416983219/10000000000) (6485427293/10000000000) (imul_nn (6451172963/10000000000) (6451237549/10000000000) pt108.1 hd14.1 (by norm_num)) (imul_nx (-2136859/625000000) (2136859/625000000) pt108.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7669647953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-951479691/1250000000) := sin_encl2 _ (11087/2048) (iadd (-7669647953/10000000000) (-951479691/1250000000) (imul_py (-1910195247/2500000000) (-7640704493/10000000000) pt108.2 hd14.1 (by norm_num)) (imul_px (-5773393/2000000000) (5773393/2000000000) pt108.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6416983219/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6485427293/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7669647953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-951479691/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (82286471/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1680519689/10000000000) := imul_nn (82286471/500000000) (1680519689/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-79495113/400000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-488041831/2500000000) := imul_px (-79495113/400000000) (-488041831/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-718634457/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-290587127/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1450192621/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-514006931/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp263 rp264 h1 h2
  have hx15r : (30955721848788628801/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1209493499388771883/32000000000000000) := imul_nn (30955721848788628801/819200000000000000) (1209493499388771883/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (92935/1048576) (102649/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (191/2048) (4857/1048576) (by norm_num) hx15
  have hc15r : (497606117/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1245107049/1250000000) := cos_encl2 _ (191/2048) (isub (497606117/500000000) (1245107049/1250000000) (imul_nn (248910899/250000000) (2489135693/2500000000) pt111.1 hd15.1 (by norm_num)) (imul_px (-215681/500000000) (215681/500000000) pt111.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (885137171/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (977384499/10000000000) := sin_encl2 _ (191/2048) (iadd (885137171/10000000000) (977384499/10000000000) (imul_nn (931255839/10000000000) (931265831/10000000000) pt111.2 hd15.1 (by norm_num)) (imul_px (-11529667/2500000000) (11529667/2500000000) pt111.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (497606117/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1245107049/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (885137171/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (977384499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2463164539/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2491546391/10000000000) := imul_nn (2463164539/10000000000) (2491546391/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (109536359/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (244476853/10000000000) := imul_nn (109536359/5000000000) (244476853/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (872265041/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (68779977/312500000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1231119903/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-783537009/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp265 rp266 h1 h2
  have hx16r : (15846730841956101451/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79252369183708042953/2048000000000000000) := imul_nn (15846730841956101451/409600000000000000) (79252369183708042953/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (518501/524288) (523419/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2035/2048) (2459/524288) (by norm_num) hx16
  have hc16r : (1354240687/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5495632307/10000000000) := cos_encl2 _ (2035/2048) (isub (1354240687/2500000000) (5495632307/10000000000) (imul_nn (4262709/7812500) (1091265507/2000000000) pt114.1 hd16.1 (by norm_num)) (imul_px (-9826193/2500000000) (9826193/2500000000) pt114.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (417728037/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8405835127/10000000000) := sin_encl2 _ (2035/2048) (iadd (417728037/500000000) (8405835127/10000000000) (imul_nn (4190075923/5000000000) (8380244021/10000000000) pt114.2 hd16.1 (by norm_num)) (imul_px (-12795553/5000000000) (12795553/5000000000) pt114.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1354240687/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5495632307/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (417728037/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8405835127/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1296824591/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (166248271/1250000000) := imul_nn (1296824591/10000000000) (166248271/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (1000043781/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (20342781/100000000) := imul_nn (1000043781/5000000000) (20342781/100000000) hp16 hs16 (by norm_num)
  have hS16 : (3041354673/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (441368179/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (768967659/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1250741091/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp267 rp268 h1 h2
  have hx17r : (8096615433973964989/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (323941114119457900407/8192000000000000000) := imul_nn (8096615433973964989/204800000000000000) (323941114119457900407/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (962141/524288) (967075/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (471/256) (2467/524288) (by norm_num) hx17
  have hc17r : (-2703493993/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2612741581/10000000000) := cos_encl2 _ (471/256) (isub (-2703493993/10000000000) (-2612741581/10000000000) (imul_py (-2658132501/10000000000) (-2658103073/10000000000) pt117.1 hd17.1 (by norm_num)) (imul_px (-11340373/2500000000) (11340373/2500000000) pt117.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1925526207/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9652753067/10000000000) := sin_encl2 _ (471/256) (iadd (1925526207/2000000000) (9652753067/10000000000) (imul_nn (9640138689/10000000000) (9640245413/10000000000) pt117.2 hd17.1 (by norm_num)) (imul_nx (-6253827/5000000000) (6253827/5000000000) pt117.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2703493993/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2612741581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1925526207/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9652753067/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-317140643/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-606241837/10000000000) := imul_px (-317140643/5000000000) (-606241837/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (17452551/78125000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2264684383/10000000000) := imul_nn (17452551/78125000) (2264684383/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2407073387/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (584940719/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (3002894187/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1757712737/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3822731/16777216) := rpow_mid 18 (by norm_num) rp269 rp270 h1 h2
  have hx18r : (4129979945562538193/102400000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16523821784133807461/409600000000000000) := imul_nn (4129979945562538193/102400000000000000) (16523821784133807461/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1380303/524288) (1385521/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (2701/1024) (2609/524288) (by norm_num) hx18
  have hc18r : (-878110171/1000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-43664691/50000000) := cos_encl2 _ (2701/1024) (isub (-878110171/1000000000) (-43664691/50000000) (imul_py (-8757074169/10000000000) (-8756965741/10000000000) pt120.1 hd18.1 (by norm_num)) (imul_px (-24027541/10000000000) (24027541/10000000000) pt120.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4784783901/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (304499929/625000000) := sin_encl2 _ (2701/1024) (iadd (4784783901/10000000000) (304499929/625000000) (imul_nn (482836149/1000000000) (193136851/400000000) pt120.2 hd18.1 (by norm_num)) (imul_nx (-43577589/10000000000) (43577589/10000000000) pt120.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-878110171/1000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-43664691/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4784783901/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (304499929/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-2000796183/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1967479567/10000000000) := imul_px (-2000796183/10000000000) (-1967479567/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (215596729/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (222019447/2000000000) := imul_nn (215596729/2000000000) (222019447/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (101569301/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (239306007/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (510109729/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4625522709/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (232401/1048576) := rpow_mid 19 (by norm_num) rp271 rp272 h1 h2
  have hx19r : (33657881970840819069/819200000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42082289945131962029/1024000000000000000) := imul_nn (33657881970840819069/819200000000000000) (42082289945131962029/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (887925/262144) (890507/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6947/2048) (1291/262144) (by norm_num) hx19
  have hc19r : (-4850050381/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4837783829/5000000000) := cos_encl2 _ (6947/2048) (isub (-4850050381/5000000000) (-4837783829/5000000000) (imul_py (-1210986619/1250000000) (-2421943867/2500000000) pt0.1 hd19.1 (by norm_num)) (imul_nx (-1220781/1000000000) (1220781/1000000000) pt0.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2526567309/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2431115877/10000000000) := sin_encl2 _ (6947/2048) (iadd (-2526567309/10000000000) (-2431115877/10000000000) (imul_py (-154928539/625000000) (-1239413281/5000000000) pt0.2 hd19.1 (by norm_num)) (imul_nx (-9542137/2000000000) (9542137/2000000000) pt0.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4850050381/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4837783829/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2526567309/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2431115877/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1074940261/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2119916859/10000000000) := imul_px (-1074940261/5000000000) (-2119916859/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-139993851/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-133164371/2500000000) := imul_px (-139993851/2500000000) (-133164371/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-871801659/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1162692831/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (880225607/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (163714609/400000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1811043/8388608) := rpow_mid 20 (by norm_num) rp273 rp274 h1 h2
  have hx20r : (34244215618984903119/819200000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (342523040961445114919/8192000000000000000) := imul_nn (34244215618984903119/819200000000000000) (342523040961445114919/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4302207/1048576) (4312705/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8413/2048) (5249/1048576) (by norm_num) hx20
  have hc20r : (-1431130313/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1128414831/2000000000) := cos_encl2 _ (8413/2048) (isub (-1431130313/2500000000) (-1128414831/2000000000) (imul_py (-1420833327/2500000000) (-5683262099/10000000000) pt125.1 hd20.1 (by norm_num)) (imul_nx (-5148493/1250000000) (5148493/1250000000) pt125.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-2064108487/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-409971559/500000000) := sin_encl2 _ (8413/2048) (iadd (-2064108487/2500000000) (-409971559/500000000) (imul_py (-822798411/1000000000) (-4113940509/5000000000) pt125.2 hd20.1 (by norm_num)) (imul_nx (-14224919/5000000000) (14224919/5000000000) pt125.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1431130313/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1128414831/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-2064108487/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-409971559/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-617942461/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1203912391/10000000000) := imul_px (-617942461/5000000000) (-1203912391/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-222813441/1250000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-437401057/2500000000) := imul_px (-222813441/1250000000) (-437401057/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-37243603/125000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1183302611/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (17383949/100000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2343260997/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1766387/8388608) := rpow_mid 21 (by norm_num) rp275 rp276 h1 h2
  have hx21r : (34801935985605680311/819200000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2175634762263034849/51200000000000000) := imul_nn (34801935985605680311/819200000000000000) (2175634762263034849/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5015743/1048576) (5026625/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9807/2048) (5441/1048576) (by norm_num) hx21
  have hc21r : (88670807/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (406427257/5000000000) := cos_encl2 _ (9807/2048) (isub (88670807/1250000000) (406427257/5000000000) (imul_nn (761105361/10000000000) (761115609/10000000000) pt128.1 hd21.1 (by norm_num)) (imul_nx (-10347781/2000000000) (10347781/2000000000) pt128.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9974942467/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-498345473/500000000) := sin_encl2 _ (9807/2048) (iadd (-9974942467/10000000000) (-498345473/500000000) (imul_py (-4985496541/5000000000) (-1994171769/2000000000) pt128.2 hd21.1 (by norm_num)) (imul_px (-789877/2000000000) (789877/2000000000) pt128.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (88670807/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (406427257/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9974942467/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-498345473/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (147604967/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (42790641/2500000000) := imul_nn (147604967/10000000000) (42790641/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-525105259/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2073914457/10000000000) := imul_px (-525105259/2500000000) (-2073914457/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2831883273/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1097721329/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-45253267/1250000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (13467327/500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (862417/4194304) := rpow_mid 22 (by norm_num) rp277 rp278 h1 h2
  have hx22r : (35333706284328130763/819200000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353420520989732336781/8192000000000000000) := imul_nn (35333706284328130763/819200000000000000) (353420520989732336781/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5696755/1048576) (5707533/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11137/2048) (5389/1048576) (by norm_num) hx22
  have hc22r : (3298651891/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6674286581/10000000000) := cos_encl2 _ (11137/2048) (isub (3298651891/5000000000) (6674286581/10000000000) (imul_nn (6635751363/10000000000) (6635839/10000000) pt131.1 hd22.1 (by norm_num)) (imul_nx (-38447581/10000000000) (38447581/10000000000) pt131.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3757561303/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1489363199/2000000000) := sin_encl2 _ (11137/2048) (iadd (-3757561303/5000000000) (-1489363199/2000000000) (imul_py (-74810187/100000000) (-7480919901/10000000000) pt131.2 hd22.1 (by norm_num)) (imul_px (-17051953/5000000000) (17051953/5000000000) pt131.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3298651891/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6674286581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3757561303/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1489363199/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1340230297/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1372341683/10000000000) := imul_nn (1340230297/10000000000) (1372341683/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-772615611/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-756403581/5000000000) := imul_px (-772615611/5000000000) (-756403581/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-93228311/625000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-32924039/400000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-953628679/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-621730311/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3372085/16777216) := rpow_mid 23 (by norm_num) rp279 rp280 h1 h2
  have hx23r : (17920917191137661393/409600000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (358503002166793783839/8192000000000000000) := imul_nn (17920917191137661393/409600000000000000) (358503002166793783839/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6346759/1048576) (6358009/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12407/2048) (5625/1048576) (by norm_num) hx23
  have hc23r : (4867825063/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9759735449/10000000000) := cos_encl2 _ (12407/2048) (isub (4867825063/5000000000) (9759735449/10000000000) (imul_nn (9747622659/10000000000) (2436940729/2500000000) pt134.1 hd23.1 (by norm_num)) (imul_nx (-11972533/10000000000) (11972533/10000000000) pt134.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2284132951/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-435903737/2000000000) := sin_encl2 _ (12407/2048) (iadd (-2284132951/10000000000) (-435903737/2000000000) (imul_py (-3570947/16000000) (-2231809761/10000000000) pt134.2 hd23.1 (by norm_num)) (imul_px (-13072769/2500000000) (13072769/2500000000) pt134.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4867825063/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9759735449/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2284132951/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-435903737/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (193296387/1000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1961628051/10000000000) := imul_nn (193296387/1000000000) (1961628051/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-459092287/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-432732361/10000000000) := imul_px (-459092287/10000000000) (-432732361/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (220655447/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (284631769/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-473269929/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1676192983/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (206215/1048576) := rpow_mid 24 (by norm_num) rp281 rp282 h1 h2
  have hx24r : (36328333334696568431/819200000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (363369140800595662091/8192000000000000000) := imul_nn (36328333334696568431/819200000000000000) (363369140800595662091/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (47685/131072) (49083/131072) hx24r (by norm_num)
  have hd24 := dtrig _ (189/512) (699/131072) (by norm_num) hx24
  have hc24r : (9307002999/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9345619669/10000000000) := cos_encl2 _ (189/512) (isub (9307002999/10000000000) (9345619669/10000000000) (imul_nn (4663122511/5000000000) (4663188823/5000000000) pt137.1 hd24.1 (by norm_num)) (imul_px (-19242023/10000000000) (19242023/10000000000) pt137.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (889588103/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1828938937/5000000000) := sin_encl2 _ (189/512) (iadd (889588103/2500000000) (1828938937/5000000000) (imul_nn (225505593/625000000) (1804070399/5000000000) pt137.2 hd24.1 (by norm_num)) (imul_px (-12434269/2500000000) (12434269/2500000000) pt137.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9307002999/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9345619669/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (889588103/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1828938937/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1446199/8000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1837927781/10000000000) := imul_nn (1446199/8000000) (1837927781/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (86394717/1250000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (719365393/10000000000) := imul_nn (86394717/1250000000) (719365393/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (562264911/2500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (2976454857/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1675191909/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-95682759/1000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-1453347099/10000000000) (-217877653/2000000000) hM hS24 (by norm_num)
  have e2 := imul_px (-4676182063/2000000000) (-1668929471/1250000000) hT hI24 (by norm_num)
  have e3 := icmul (4338597/1000000) (5513783343/1250000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (9275856293/5000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (29669442711/10000000000) := iadd (9275856293/5000000000) (29669442711/10000000000) (iadd (-12417128707/5000000000) (-14440824033/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6276611521/2000000000) (41542836791/10000000000) hT hS24 (by norm_num)
  have f2 := imul_nx (463463363/10000000000) (127807/1562500) hM hI24 (by norm_num)
  have f3 := icmul (259184151/156250000) (2158096179/1250000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (13300323373/10000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (6122896941/2500000000) := isub (13300323373/10000000000) (6122896941/2500000000) (isub (6113018561/2000000000) (10269843357/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (131/256) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (3/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-35897027/400000000) (-8756283/100000000) hM hr24 (by norm_num)
  have u2 := imul_nn (1205539563/1250000000) (2510073271/2500000000) hT hi24 (by norm_num)
  have hY := iadd (8746890829/10000000000) (572791549/625000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3153133539/1250000000) (3206529979/1250000000) hT hr24 (by norm_num)
  have v2 := imul_py (-175626317/5000000000) (-41847441/1250000000) hM hi24 (by norm_num)
  have hYI := isub (159749049/62500000) (13001746233/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-629425049/2500000000) (-495727539/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-243817373533/1250000000) (-389916001439/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3270435333/10000000000) (4361610413/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-179247489723/5000000000) (-352435082103/10000000000) hw hr24 (by norm_num)
  have g2 := imul_nn (56509667/2500000000) (313759159/10000000000) hwi hi24 (by norm_num)
  have hZ := iadd (-179134470389/5000000000) (-5501895671/156250000) g1 g2 (by norm_num)
  have g3 := imul_nn (295606269/5000000000) (160326499/2000000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-70157512293/5000000000) (-16843341299/1250000000) hw hi24 (by norm_num)
  have hZI := isub (13533794293/1000000000) (141116657081/10000000000) g3 g4 (by norm_num)
  have hPR2 : (397668463/312500000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (4814670763/2000000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (96062569/1250000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (12201652237/10000000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (397668463/312500000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (96062569/1250000000)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 24 σ t (131/256) (33/64) (114337/8192) (206215/1048576) (397668463/312500000) (96062569/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (114337/8192) ≤ t) (h4 : t ≤ (28591/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114337/8192) ≤ t ∧ t ≤ (28591/2048) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp237 rp238 h1 h2
  have hx2r : (39626184591787991859/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9908885519707402447/1024000000000000000) := imul_nn (39626184591787991859/4096000000000000000) (9908885519707402447/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3555425/1048576) (3558303/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6947/2048) (1439/1048576) (by norm_num) hx2
  have hc2r : (-484564739/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4842241/5000000) := cos_encl2 _ (6947/2048) (isub (-484564739/500000000) (-4842241/5000000) (imul_py (-1210986619/1250000000) (-2421970957/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-850457/2500000000) (850457/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1246075841/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-246555923/1000000000) := sin_encl2 _ (6947/2048) (iadd (-1246075841/5000000000) (-246555923/1000000000) (imul_py (-154928539/625000000) (-154928393/625000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-6647529/5000000000) (6647529/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-484564739/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4842241/5000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1246075841/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-246555923/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1699335859/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6774195531/10000000000) := imul_px (-1699335859/2500000000) (-6774195531/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-873980787/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1724633317/10000000000) := imul_px (-873980787/5000000000) (-1724633317/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (800664141/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3225804469/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-873980787/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1724633317/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp239 rp240 h1 h2
  have hx3r : (62806016624669565493/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31410423945335350409/2048000000000000000) := imul_nn (62806016624669565493/4096000000000000000) (31410423945335350409/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (362693/131072) (363195/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5671/2048) (251/131072) (by norm_num) hx3
  have hc3r : (-1165124183/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9307035673/10000000000) := cos_encl2 _ (5671/2048) (isub (-1165124183/1250000000) (-9307035673/10000000000) (imul_py (-2328505777/2500000000) (-9314006029/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-1742589/2500000000) (1742589/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3622071123/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3657750099/10000000000) := sin_encl2 _ (5671/2048) (iadd (3622071123/10000000000) (3657750099/10000000000) (imul_nn (3639907273/10000000000) (3639913949/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-356723/200000000) (356723/200000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1165124183/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9307035673/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3622071123/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3657750099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2656320321/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5281966261/10000000000) := imul_px (-2656320321/5000000000) (-5281966261/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2055612349/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (521197443/2500000000) := imul_nn (2055612349/10000000000) (521197443/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-1054992039/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-4015941/19531250) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (12306031/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (72031291/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp241 rp242 h1 h2
  have hx4r : (79252369183629150423/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1981777103940211049/102400000000000000) := imul_nn (79252369183629150423/4096000000000000000) (1981777103940211049/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (130853/262144) (132059/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (1027/2048) (603/262144) (by norm_num) hx4
  have hc4r : (4378856283/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (274370343/312500000) := cos_encl2 _ (1027/2048) (isub (4378856283/5000000000) (274370343/312500000) (imul_nn (8768770171/10000000000) (8768793371/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-2211521/2000000000) (2211521/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2393461103/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4827275979/10000000000) := sin_encl2 _ (1027/2048) (iadd (2393461103/5000000000) (4827275979/10000000000) (imul_nn (4807092733/10000000000) (1201776363/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-20170527/10000000000) (20170527/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4378856283/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (274370343/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2393461103/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4827275979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2142512577/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4319185721/10000000000) := imul_nn (2142512577/5000000000) (4319185721/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1171086737/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (593686087/2500000000) := imul_nn (1171086737/5000000000) (593686087/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (543760269/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2263023929/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2649824249/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2734900803/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp243 rp244 h1 h2
  have hx5r : (184018302593871015279/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4601543935442879909/204800000000000000) := imul_nn (184018302593871015279/8192000000000000000) (4601543935442879909/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1894513/524288) (1897359/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3703/1024) (1423/524288) (by norm_num) hx5
  have hc5r : (-8907075973/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-888223587/1000000000) := cos_encl2 _ (3703/1024) (isub (-8907075973/10000000000) (-888223587/1000000000) (imul_py (-8894672303/10000000000) (-444731977/500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-1240367/1000000000) (1240367/1000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-918826221/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4545831193/10000000000) := sin_encl2 _ (3703/1024) (iadd (-918826221/2000000000) (-4545831193/10000000000) (imul_py (-2284994783/5000000000) (-1142493183/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-24141539/10000000000) (24141539/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8907075973/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-888223587/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-918826221/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4545831193/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1954471183/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-774721753/2000000000) := imul_px (-1954471183/5000000000) (-774721753/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2016171611/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1982470609/10000000000) := imul_px (-2016171611/10000000000) (-1982470609/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-173390129/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-402646209/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (316826319/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (376215097/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp245 rp246 h1 h2
  have hx6r : (204864402433021333777/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10245638996944953299/409600000000000000) := imul_nn (204864402433021333777/8192000000000000000) (10245638996944953299/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (201787/32768) (201989/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (6309/1024) (101/32768) (by norm_num) hx6
  have hc6r : (9921808551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9929361023/10000000000) := cos_encl2 _ (6309/1024) (isub (9921808551/10000000000) (9929361023/10000000000) (imul_nn (2481390303/2500000000) (4962804181/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-3752661/10000000000) (3752661/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1248090341/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-593448819/5000000000) := sin_encl2 _ (6309/1024) (iadd (-1248090341/10000000000) (-593448819/5000000000) (imul_py (-608748441/5000000000) (-1217491097/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-30593459/10000000000) (30593459/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9921808551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9929361023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1248090341/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-593448819/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (492341529/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3969418257/10000000000) := imul_nn (492341529/1250000000) (3969418257/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-498943747/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-94234271/2000000000) := imul_px (-498943747/10000000000) (-94234271/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (1102415471/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2358833421/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (134708891/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (281258839/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp247 rp248 h1 h2
  have hx7r : (222489528712430531723/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13908879267916482141/512000000000000000) := imul_nn (222489528712430531723/8192000000000000000) (13908879267916482141/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2124967/1048576) (2131801/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4157/2048) (3417/1048576) (by norm_num) hx7
  have hc7r : (-2229816253/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-880236067/2000000000) := cos_encl2 _ (4157/2048) (isub (-2229816253/5000000000) (-880236067/2000000000) (imul_py (-4430418183/10000000000) (-2215197329/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29214323/10000000000) (29214323/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4475262219/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4489723447/5000000000) := sin_encl2 _ (4157/2048) (iadd (4475262219/5000000000) (4489723447/5000000000) (imul_nn (1792992373/2000000000) (8965009467/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-14437427/10000000000) (14437427/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2229816253/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-880236067/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4475262219/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4489723447/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1647580807/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1613672243/10000000000) := imul_px (-1647580807/10000000000) (-1613672243/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3281668041/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3317395399/10000000000) := imul_nn (3281668041/10000000000) (3317395399/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (111450027/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (372580589/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (854094233/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1799327119/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp249 rp250 h1 h2
  have hx8r : (237757107550940503637/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59453313118193665657/2048000000000000000) := imul_nn (237757107550940503637/8192000000000000000) (59453313118193665657/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4078863/1048576) (4086513/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3987/1024) (3825/1048576) (by norm_num) hx8
  have hc8r : (-7328417799/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-727853487/1000000000) := cos_encl2 _ (3987/1024) (isub (-7328417799/10000000000) (-727853487/1000000000) (imul_py (-7303500631/10000000000) (-3651726019/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-1557323/625000000) (1557323/625000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1714343049/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3402021633/5000000000) := sin_encl2 _ (3987/1024) (iadd (-1714343049/2500000000) (-3402021633/5000000000) (imul_py (-1366146091/2000000000) (-6830685007/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-26641741/10000000000) (26641741/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7328417799/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-727853487/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1714343049/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3402021633/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2528612737/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2491081953/10000000000) := imul_px (-2528612737/10000000000) (-2491081953/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2366082169/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-116434349/500000000) := imul_px (-2366082169/10000000000) (-116434349/500000000) hp8 hs8 (by norm_num)
  have hS8 : (-985681301/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-69836831/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1050294763/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (634983629/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp251 rp252 h1 h2
  have hx9r : (62806016624696091677/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62820847890645340601/2048000000000000000) := imul_nn (62806016624696091677/2048000000000000000) (62820847890645340601/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (362693/65536) (363195/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (5671/1024) (251/65536) (by norm_num) hx9
  have hc9r : (45776141/62500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (737617411/1000000000) := cos_encl2 _ (5671/1024) (isub (45776141/62500000) (737617411/1000000000) (imul_nn (367507569/500000000) (735020529/1000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-1298441/500000000) (1298441/500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-680859949/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6752247831/10000000000) := sin_encl2 _ (5671/1024) (iadd (-680859949/1000000000) (-6752247831/10000000000) (imul_py (-3390224263/5000000000) (-1356079759/2000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-7037741/2500000000) (7037741/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (45776141/62500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (737617411/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-680859949/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6752247831/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2358998593/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2396225069/10000000000) := imul_nn (2358998593/10000000000) (2396225069/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-221184269/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-434957567/2000000000) := imul_px (-221184269/1000000000) (-434957567/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (387635991/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (325152147/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1161547927/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-904820577/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp253 rp254 h1 h2
  have hx10r : (26327067177755321807/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32916605196909136179/1024000000000000000) := imul_nn (26327067177755321807/819200000000000000) (32916605196909136179/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (756655/1048576) (765009/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (743/1024) (4177/1048576) (by norm_num) hx10
  have hc10r : (7454614567/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7507540827/10000000000) := cos_encl2 _ (743/1024) (isub (7454614567/10000000000) (7507540827/10000000000) (imul_nn (3740524009/5000000000) (467569211/625000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-26433451/10000000000) (26433451/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6605885403/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6665540001/10000000000) := sin_encl2 _ (743/1024) (iadd (6605885403/10000000000) (6665540001/10000000000) (imul_nn (6635686377/10000000000) (6635739027/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-14900487/5000000000) (14900487/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7454614567/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7507540827/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6605885403/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6665540001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2274049839/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1155444747/5000000000) := imul_nn (2274049839/10000000000) (1155444747/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (125946423/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1025856983/5000000000) := imul_nn (125946423/625000000) (1025856983/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (266168583/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (740298447/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (853594841/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1146893389/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp255 rp256 h1 h2
  have hx11r : (137084075902920105629/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68558223744603728433/2048000000000000000) := imul_nn (137084075902920105629/4096000000000000000) (68558223744603728433/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2151209/1048576) (2159831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2105/1024) (4311/1048576) (by norm_num) hx11
  have hc11r : (-4697287533/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1156124991/2500000000) := cos_encl2 _ (2105/1024) (isub (-4697287533/10000000000) (-1156124991/2500000000) (imul_py (-932182689/2000000000) (-1165218513/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-4546761/1250000000) (4546761/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (88281289/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1108316051/1250000000) := sin_encl2 _ (2105/1024) (iadd (88281289/100000000) (1108316051/1250000000) (imul_nn (8847291267/10000000000) (8847366041/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-19162367/10000000000) (19162367/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4697287533/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1156124991/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (88281289/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1108316051/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-55081683/400000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1343063247/10000000000) := imul_px (-55081683/400000000) (-1343063247/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2563895677/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (40613807/156250000) := imul_nn (2563895677/10000000000) (40613807/156250000) hp11 hs11 (by norm_num)
  have hS11 : (256928751/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1618130541/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1708745259/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3746177037/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp257 rp258 h1 h2
  have hx12r : (284116771616703422231/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (71045966024114239763/2048000000000000000) := imul_nn (284116771616703422231/8192000000000000000) (71045966024114239763/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (856239/262144) (858449/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (3349/1024) (1105/262144) (by norm_num) hx12
  have hc12r : (-1240304809/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2477878069/2500000000) := cos_encl2 _ (3349/1024) (isub (-1240304809/1250000000) (-2477878069/2500000000) (imul_py (-9917019427/10000000000) (-9916931321/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-1083809/2000000000) (1083809/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1327386417/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4975079/40000000) := sin_encl2 _ (3349/1024) (iadd (-1327386417/10000000000) (-4975079/40000000) (imul_py (-257116759/2000000000) (-321393093/2500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-20901311/5000000000) (20901311/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1240304809/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2477878069/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1327386417/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4975079/40000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2782155129/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2752243297/10000000000) := imul_px (-2782155129/10000000000) (-2752243297/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-372186227/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-86342953/2500000000) := imul_px (-372186227/10000000000) (-86342953/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-748755687/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-283528189/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3045304291/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (136032209/400000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp259 rp260 h1 h2
  have hx13r : (293268614683972507863/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7333446707920833613/204800000000000000) := imul_nn (293268614683972507863/8192000000000000000) (7333446707920833613/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (574549/131072) (575659/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (4493/1024) (555/131072) (by norm_num) hx13
  have hc13r : (-1615157699/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3150025503/10000000000) := cos_encl2 _ (4493/1024) (isub (-1615157699/5000000000) (-3150025503/10000000000) (imul_py (-3190184751/10000000000) (-63803123/200000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-40130647/10000000000) (40130647/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9490993209/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9463891757/10000000000) := sin_encl2 _ (4493/1024) (iadd (-9490993209/10000000000) (-9463891757/10000000000) (imul_py (-1895496993/2000000000) (-9477400001/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-3377061/2500000000) (3377061/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1615157699/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3150025503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9490993209/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9463891757/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-434699797/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-33573511/400000000) := imul_px (-434699797/5000000000) (-33573511/400000000) hp13 hc13 (by norm_num)
  have hi13 : (-2554383899/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1260847229/5000000000) := imul_px (-2554383899/10000000000) (-1260847229/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-295863871/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1973450531/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (61365049/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (879110767/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp261 rp262 h1 h2
  have hx14r : (3771773723701406323/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9431661013881925229/256000000000000000) := imul_nn (3771773723701406323/102400000000000000) (9431661013881925229/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1420243/262144) (1422637/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11105/2048) (1197/262144) (by norm_num) hx14
  have hc14r : (6483445833/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1310554369/2000000000) := cos_encl2 _ (11105/2048) (isub (6483445833/10000000000) (1310554369/2000000000) (imul_nn (3259037431/5000000000) (203691963/312500000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-34629029/10000000000) (34629029/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-761354937/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1510788823/2000000000) := sin_encl2 _ (11105/2048) (iadd (-761354937/1000000000) (-1510788823/2000000000) (imul_py (-3791893137/5000000000) (-7583707211/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-3720387/1250000000) (3720387/1250000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6483445833/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1310554369/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-761354937/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1510788823/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (415693683/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1697970173/10000000000) := imul_nn (415693683/2500000000) (1697970173/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-123302589/625000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-193731971/1000000000) := imul_px (-123302589/625000000) (-193731971/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-176034059/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-137740179/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-185240129/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1058208943/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp263 rp264 h1 h2
  have hx15r : (309630335843316022327/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (302444778514604869/8000000000000000) := imul_nn (309630335843316022327/8192000000000000000) (302444778514604869/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (51147/524288) (55861/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (209/2048) (2357/524288) (by norm_num) hx15
  have hc15r : (9943292979/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1244069153/1250000000) := cos_encl2 _ (209/2048) (isub (9943292979/10000000000) (1244069153/1250000000) (imul_nn (9947872837/10000000000) (4973986683/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-2289929/5000000000) (2289929/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (608753/6250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (66466233/625000000) := sin_encl2 _ (209/2048) (iadd (608753/6250000) (66466233/625000000) (imul_nn (254681779/2500000000) (254684353/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-11180579/2500000000) (11180579/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9943292979/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1244069153/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (608753/6250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (66466233/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (123048963/500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2489469489/10000000000) := imul_nn (123048963/500000000) (2489469489/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (241067583/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (266007173/10000000000) := imul_nn (241067583/10000000000) (266007173/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (109802689/625000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2213989131/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1240853449/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-79220177/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp265 rp266 h1 h2
  have hx16r : (158504738367311238877/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19817771039395791879/512000000000000000) := imul_nn (158504738367311238877/4096000000000000000) (19817771039395791879/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (130853/131072) (132059/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1027/1024) (603/131072) (by norm_num) hx16
  have hc16r : (5339505781/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (338570761/625000000) := cos_encl2 _ (1027/1024) (isub (5339505781/10000000000) (338570761/625000000) (imul_nn (134457263/250000000) (5378347437/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-38784739/10000000000) (38784739/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2101417611/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1691049221/2000000000) := sin_encl2 _ (1027/1024) (iadd (2101417611/2500000000) (1691049221/2000000000) (imul_nn (4215206833/5000000000) (8430502883/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-12371611/5000000000) (12371611/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5339505781/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (338570761/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2101417611/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1691049221/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (63914067/500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (32774713/250000000) := imul_nn (63914067/500000000) (32774713/250000000) hp16 hc16 (by norm_num)
  have hi16 : (100616163/500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (409247189/2000000000) := imul_nn (100616163/500000000) (409247189/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (758781091/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3524977651/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (771469811/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (50161367/400000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp267 rp268 h1 h2
  have hx17r : (80985278529812023003/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (81004402719936860601/2048000000000000000) := imul_nn (80985278529812023003/2048000000000000000) (81004402719936860601/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1934009/1048576) (1943879/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3787/2048) (4935/1048576) (by norm_num) hx17
  have hc17r : (-2792705371/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-540433919/2000000000) := cos_encl2 _ (3787/2048) (isub (-2792705371/10000000000) (-540433919/2000000000) (imul_py (-1373726349/5000000000) (-686855567/2500000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-45252673/10000000000) (45252673/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9602133443/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9628101061/10000000000) := sin_encl2 _ (3787/2048) (iadd (9602133443/10000000000) (9628101061/10000000000) (imul_nn (9615064007/10000000000) (9615170497/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-3232641/2500000000) (3232641/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2792705371/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-540433919/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9602133443/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9628101061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-5118841/78125000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-626992073/10000000000) := imul_px (-5118841/78125000) (-626992073/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2228010249/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2258900643/10000000000) := imul_nn (2228010249/10000000000) (2258900643/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (594978179/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1448992789/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (149974003/500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1756467409/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3822731/16777216) := rpow_mid 18 (by norm_num) rp269 rp270 h1 h2
  have hx18r : (41309554460308278311/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4131930946501742123/102400000000000000) := imul_nn (41309554460308278311/1024000000000000000) (4131930946501742123/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1385253/524288) (1390299/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5421/2048) (2523/524288) (by norm_num) hx18
  have hc18r : (-8824335169/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8778546111/10000000000) := cos_encl2 _ (5421/2048) (isub (-8824335169/10000000000) (-8778546111/10000000000) (imul_py (-2200372899/2500000000) (-2200347421/2500000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-22843573/10000000000) (22843573/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1176140601/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2394663581/5000000000) := sin_encl2 _ (5421/2048) (iadd (1176140601/2500000000) (2394663581/5000000000) (imul_nn (47469173/100000000) (2373486133/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-2647181/625000000) (2647181/625000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8824335169/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8778546111/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1176140601/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2394663581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-402129407/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-49443869/250000000) := imul_px (-402129407/2000000000) (-49443869/250000000) hp18 hc18 (by norm_num)
  have hi18 : (529955107/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1091260279/10000000000) := imul_nn (529955107/5000000000) (1091260279/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (369265681/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (460115409/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2029695137/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4604195097/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (232401/1048576) := rpow_mid 19 (by norm_num) rp271 rp272 h1 h2
  have hx19r : (336658319560845659163/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10523056856671662947/256000000000000000) := imul_nn (336658319560845659163/8192000000000000000) (10523056856671662947/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (890469/262144) (893083/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6967/2048) (1307/262144) (by norm_num) hx19
  have hc19r : (-967605401/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1930054697/2000000000) := cos_encl2 _ (6967/2048) (isub (-967605401/1000000000) (-1930054697/2000000000) (imul_py (-9663223801/10000000000) (-4831551847/5000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-12830209/10000000000) (12830209/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1310762121/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-39455223/156250000) := sin_encl2 _ (6967/2048) (iadd (-1310762121/5000000000) (-39455223/156250000) (imul_py (-10293381/40000000) (-160832079/625000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-3011187/625000000) (3011187/625000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-967605401/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1930054697/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1310762121/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-39455223/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2144550923/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-422874981/2000000000) := imul_px (-2144550923/10000000000) (-422874981/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-581021171/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-110651383/2000000000) := imul_px (-581021171/10000000000) (-110651383/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-887642621/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1194144087/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3478369103/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2025469091/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1811043/8388608) := rpow_mid 20 (by norm_num) rp273 rp274 h1 h2
  have hx20r : (342523040961234963513/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85650981433207774217/2048000000000000000) := imul_nn (342523040961234963513/8192000000000000000) (85650981433207774217/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4312465/1048576) (4322927/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8433/2048) (5231/1048576) (by norm_num) hx20
  have hc20r : (-1128806759/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5561320843/10000000000) := cos_encl2 _ (8433/2048) (isub (-1128806759/2000000000) (-5561320843/10000000000) (imul_py (-2801356089/5000000000) (-280132123/500000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-41321617/10000000000) (41321617/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8311042277/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2063759759/2500000000) := sin_encl2 _ (8433/2048) (iadd (-8311042277/10000000000) (-2063759759/2500000000) (imul_py (-258846631/312500000) (-8282989121/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-5590017/2000000000) (5590017/2000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1128806759/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5561320843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8311042277/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2063759759/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-152313529/1250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-237336231/2000000000) := imul_px (-152313529/1250000000) (-237336231/2000000000) hp20 hc20 (by norm_num)
  have hi20 : (-448574273/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-880734949/5000000000) := imul_px (-448574273/2500000000) (-880734949/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1496896737/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1190412621/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1684072011/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (572367071/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1766387/8388608) := rpow_mid 21 (by norm_num) rp275 rp276 h1 h2
  have hx21r : (348101561961875310097/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (544037131356100207/12800000000000000) := imul_nn (348101561961875310097/8192000000000000000) (544037131356100207/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5026611/1048576) (5037261/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (2457/512) (5325/1048576) (by norm_num) hx21
  have hc21r : (406355371/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (91390899/1000000000) := cos_encl2 _ (2457/512) (isub (406355371/5000000000) (91390899/1000000000) (imul_nn (863304299/10000000000) (863315433/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-50593557/10000000000) (50593557/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-622940551/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9958151971/10000000000) := sin_encl2 _ (2457/512) (iadd (-622940551/625000000) (-9958151971/10000000000) (imul_py (-9962664627/10000000000) (-62265851/62500000) pt57.2 hd21.1 (by norm_num)) (imul_px (-4384189/10000000000) (4384189/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (406355371/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (91390899/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-622940551/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9958151971/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (84554423/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (96220789/5000000000) := imul_nn (84554423/5000000000) (96220789/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-262344859/1250000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2072092199/10000000000) := imul_px (-262344859/1250000000) (-2072092199/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-706171157/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-136773979/625000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-414686861/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (43475217/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (862417/4194304) := rpow_mid 22 (by norm_num) rp277 rp278 h1 h2
  have hx22r : (353420520989521956701/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (88375994783993258883/2048000000000000000) := imul_nn (353420520989521956701/8192000000000000000) (88375994783993258883/2048000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2853719/524288) (2859177/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5579/1024) (2729/524288) (by norm_num) hx22
  have hc22r : (6673523897/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6750782109/10000000000) := cos_encl2 _ (5579/1024) (isub (6673523897/10000000000) (6750782109/10000000000) (imul_nn (3356053769/5000000000) (1678049617/2500000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-38583641/10000000000) (38583641/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-930940171/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-737754489/1000000000) := sin_encl2 _ (5579/1024) (iadd (-930940171/1250000000) (-737754489/1000000000) (imul_py (-3706291669/5000000000) (-185312073/250000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-3493803/1000000000) (3493803/1000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6673523897/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6750782109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-930940171/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-737754489/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (54228571/400000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (694035203/5000000000) := imul_nn (54228571/400000000) (694035203/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-153133131/1000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1498734863/10000000000) := imul_px (-153133131/1000000000) (-1498734863/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1468970353/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-400156629/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1946018171/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-640679389/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3372085/16777216) := rpow_mid 23 (by norm_num) rp279 rp280 h1 h2
  have hx23r : (179251501083291644711/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (89646915127655973777/2048000000000000000) := imul_nn (179251501083291644711/4096000000000000000) (89646915127655973777/2048000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1589499/262144) (1592325/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12429/2048) (1413/262144) (by norm_num) hx23
  have hc23r : (1219946007/1250000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1956527961/2000000000) := cos_encl2 _ (12429/2048) (isub (1219946007/1250000000) (1956527961/2000000000) (imul_nn (9771032957/10000000000) (1221396863/1250000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-11464901/10000000000) (11464901/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2179671089/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-414860731/2000000000) := sin_encl2 _ (12429/2048) (iadd (-2179671089/10000000000) (-414860731/2000000000) (imul_py (-1063501411/5000000000) (-1063485961/5000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-52668267/10000000000) (52668267/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (1219946007/1250000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (1956527961/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2179671089/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-414860731/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1937712653/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1966231641/10000000000) := imul_nn (1937712653/10000000000) (1966231641/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-54762037/1250000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-102960613/2500000000) := imul_px (-54762037/1250000000) (-102960613/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (4687423/100000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1165918383/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2384114467/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-169320123/1000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (206215/1048576) := rpow_mid 24 (by norm_num) rp281 rp282 h1 h2
  have hx24r : (363369140800385053337/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (90863737063503770213/2048000000000000000) := imul_nn (363369140800385053337/8192000000000000000) (90863737063503770213/2048000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (196093/524288) (201731/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (777/2048) (2819/524288) (by norm_num) hx24
  have hc24r : (9268842713/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (290900123/312500000) := cos_encl2 _ (777/2048) (isub (9268842713/10000000000) (290900123/312500000) (imul_nn (2322189047/2500000000) (9288890461/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-796539/400000000) (796539/400000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (3653583051/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1876762947/5000000000) := sin_encl2 _ (777/2048) (iadd (3653583051/10000000000) (1876762947/5000000000) (imul_nn (462940963/1250000000) (3703581241/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-49944653/10000000000) (49944653/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9268842713/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (290900123/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (3653583051/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1876762947/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (72013467/400000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1830687527/10000000000) := imul_nn (72013467/400000000) (1830687527/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (70965489/1000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (738175719/10000000000) := imul_nn (70965489/1000000000) (738175719/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (90763159/400000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (299660591/1000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1674459577/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-955025511/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-18289831/125000000) (-137385641/1250000000) hM hS24 (by norm_num)
  have e2 := imul_px (-11688103947/5000000000) (-13329437481/10000000000) hT hI24 (by norm_num)
  have e3 := icmul (216040401/50000000) (5492062581/1250000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (9184342913/5000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (29507978039/10000000000) := iadd (9184342913/5000000000) (29507978039/10000000000) (iadd (-12419697187/5000000000) (-14428522609/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (31669883149/10000000000) (10458491159/2500000000) hT hS24 (by norm_num)
  have f2 := imul_nx (462590481/10000000000) (51100451/625000000) hM hI24 (by norm_num)
  have f3 := icmul (212896467/125000000) (2214527157/1250000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (13136058677/10000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (4867931359/2000000000) := isub (13136058677/10000000000) (4867931359/2000000000) (isub (30852275933/10000000000) (8274274831/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (131/256) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (3/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-178778079/2000000000) (-218009519/2500000000) hM hr24 (by norm_num)
  have u2 := imul_nn (1238095263/1250000000) (2012747/1953125) hT hi24 (by norm_num)
  have hY := iadd (9010871709/10000000000) (2358306641/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (25127575001/10000000000) (25557220257/10000000000) hT hr24 (by norm_num)
  have v2 := imul_py (-360437363/10000000000) (-343739087/10000000000) hM hi24 (by norm_num)
  have hYI := isub (3183914261/1250000000) (1295882881/500000000) v1 v2 (by norm_num)
  have hm := imul_py (-629425049/2500000000) (-495727539/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1951459124089/10000000000) (-975249962881/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3271207809/10000000000) (4362640381/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-357251187793/10000000000) (-351155655093/10000000000) hw hr24 (by norm_num)
  have g2 := imul_nn (232142861/10000000000) (2012747/62500000) hwi hi24 (by norm_num)
  have hZ := iadd (-89254761233/2500000000) (-350833615573/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (588927539/10000000000) (399331567/5000000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-144051974203/10000000000) (-69209090513/5000000000) hw hi24 (by norm_num)
  have hZI := isub (27801421713/2000000000) (144850637337/10000000000) g3 g4 (by norm_num)
  have hPR2 : (6206211541/5000000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (23784369909/10000000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (329946719/5000000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (12106953353/10000000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6206211541/5000000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (329946719/5000000000)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 24 σ t (131/256) (33/64) (28591/2048) (206215/1048576) (6206211541/5000000000) (329946719/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (28591/2048) ≤ t) (h4 : t ≤ (114391/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28591/2048) ≤ t ∧ t ≤ (114391/8192) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9908885519681384637/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39644899565767181047/4096000000000000000) := imul_nn (9908885519681384637/1024000000000000000) (39644899565767181047/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3558149/1048576) (3560699/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (869/256) (1275/1048576) (by norm_num) hx2
  have hc2r : (-9684855069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1209845269/1250000000) := cos_encl2 _ (869/256) (isub (-9684855069/10000000000) (-1209845269/1250000000) (imul_py (-968181219/1000000000) (-9681805031/10000000000) pt301.1 hd2.1 (by norm_num)) (imul_nx (-3042879/10000000000) (3042879/10000000000) pt301.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-628568437/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2490726993/10000000000) := sin_encl2 _ (869/256) (iadd (-628568437/2500000000) (-2490726993/10000000000) (imul_py (-156406331/625000000) (-500499889/2000000000) pt301.2 hd2.1 (by norm_num)) (imul_nx (-2943113/2500000000) (2943113/2500000000) pt301.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9684855069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1209845269/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-628568437/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2490726993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6848228309/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1706352827/2500000000) := imul_px (-6848228309/10000000000) (-1706352827/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1777860437/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-351289471/2000000000) := imul_px (-1777860437/10000000000) (-351289471/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3151771691/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (793647173/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1777860437/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-351289471/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15705211972641643099/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125671358313135464609/8192000000000000000) := imul_nn (15705211972641643099/1024000000000000000) (125671358313135464609/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1452565/524288) (1454571/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2839/1024) (1003/524288) (by norm_num) hx3
  have hc3r : (-466665613/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2329872563/2500000000) := cos_encl2 _ (2839/1024) (isub (-466665613/500000000) (-2329872563/2500000000) (imul_py (-932640979/1000000000) (-4663196361/5000000000) pt302.1 hd3.1 (by norm_num)) (imul_px (-690247/1000000000) (690247/1000000000) pt302.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7012127/19531250) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (226618737/625000000) := sin_encl2 _ (2839/1024) (iadd (7012127/19531250) (226618737/625000000) (imul_nn (1804025553/5000000000) (360805771/1000000000) pt302.2 hd3.1 (by norm_num)) (imul_nx (-8921041/5000000000) (8921041/5000000000) pt302.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-466665613/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2329872563/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7012127/19531250) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (226618737/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2694295959/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1339391871/2500000000) := imul_px (-2694295959/5000000000) (-1339391871/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1031965623/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (130838427/625000000) := imul_nn (1031965623/5000000000) (130838427/625000000) hp3 hs3 (by norm_num)
  have hS3 : (-2236820227/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-272872349/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (286070809/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (336967477/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19817771039376064089/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7928979913148357249/409600000000000000) := imul_nn (19817771039376064089/1024000000000000000) (7928979913148357249/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (527863/1048576) (533001/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (259/512) (2569/1048576) (by norm_num) hx4
  have hc4r : (1747137177/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4379727723/5000000000) := cos_encl2 _ (259/512) (isub (1747137177/2000000000) (4379727723/5000000000) (imul_nn (4373778769/5000000000) (8747583793/10000000000) pt303.1 hd4.1 (by norm_num)) (imul_px (-11871653/10000000000) (11871653/10000000000) pt303.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (150754613/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2433512567/5000000000) := sin_encl2 _ (259/512) (iadd (150754613/312500000) (2433512567/5000000000) (imul_nn (4845579103/10000000000) (4845593647/10000000000) pt303.2 hd4.1 (by norm_num)) (imul_px (-21431487/10000000000) (21431487/10000000000) pt303.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1747137177/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4379727723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (150754613/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2433512567/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1086063169/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (34216631/78125000) := imul_nn (1086063169/2500000000) (34216631/78125000) hp4 hc4 (by norm_num)
  have hi4 : (149940403/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (608378287/2500000000) := imul_nn (149940403/625000000) (608378287/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2107432449/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (274593747/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2685117257/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4432769/16000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (46015439354376677697/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18410521224135094109/819200000000000000) := imul_nn (46015439354376677697/2048000000000000000) (18410521224135094109/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1897355/524288) (1900149/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7417/2048) (1397/524288) (by norm_num) hx5
  have hc5r : (-8882302441/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8857662629/10000000000) := cos_encl2 _ (7417/2048) (isub (-8882302441/10000000000) (-8857662629/10000000000) (imul_py (-221749957/250000000) (-886996679/1000000000) pt304.1 hd5.1 (by norm_num)) (imul_nx (-12304161/10000000000) (12304161/10000000000) pt304.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4641332233/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-918809289/2000000000) := sin_encl2 _ (7417/2048) (iadd (-4641332233/10000000000) (-918809289/2000000000) (imul_py (-18037881/39062500) (-2308840571/5000000000) pt304.2 hd5.1 (by norm_num)) (imul_nx (-23634697/10000000000) (23634697/10000000000) pt304.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8882302441/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8857662629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4641332233/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-918809289/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-248267997/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3936439887/10000000000) := imul_px (-248267997/625000000) (-3936439887/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2075667681/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-127602707/625000000) := imul_px (-2075667681/10000000000) (-127602707/625000000) hp5 hs5 (by norm_num)
  have hS5 : (-1864855503/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1739689911/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (76181197/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (728837313/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (51228194984672616511/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (40992231488913649499/1638400000000000000) := imul_nn (51228194984672616511/2048000000000000000) (40992231488913649499/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6463279/1048576) (6469841/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6315/1024) (3281/1048576) (by norm_num) hx6
  have hc6r : (9928895569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4968099611/5000000000) := cos_encl2 _ (6315/1024) (isub (9928895569/10000000000) (4968099611/5000000000) (imul_nn (9932523083/10000000000) (2483142927/2500000000) pt305.1 hd6.1 (by norm_num)) (imul_nx (-1813757/5000000000) (1813757/5000000000) pt305.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-47615901/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-564116853/5000000000) := sin_encl2 _ (6315/1024) (iadd (-47615901/400000000) (-564116853/5000000000) (imul_py (-579659227/5000000000) (-1159312777/10000000000) pt305.2 hd6.1 (by norm_num)) (imul_px (-31079071/10000000000) (31079071/10000000000) pt305.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9928895569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4968099611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-47615901/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-564116853/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (201259087/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (4056437679/10000000000) := imul_nn (201259087/500000000) (4056437679/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-97195583/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-457386793/10000000000) := imul_px (-97195583/2000000000) (-457386793/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2160326237/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (289593471/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (123471661/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (6786263/250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55635517071613749989/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55648651965172057941/2048000000000000000) := imul_nn (55635517071613749989/2048000000000000000) (55648651965172057941/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2131553/1048576) (2138527/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2085/1024) (3487/1048576) (by norm_num) hx7
  have hc7r : (-564619253/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4457491849/10000000000) := cos_encl2 _ (2085/1024) (isub (-564619253/1250000000) (-4457491849/10000000000) (imul_py (-4487235343/10000000000) (-448721053/1000000000) pt169.1 hd7.1 (by norm_num)) (imul_px (-29718681/10000000000) (29718681/10000000000) pt169.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8921734723/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1790325681/2000000000) := sin_encl2 _ (2085/1024) (iadd (8921734723/10000000000) (1790325681/2000000000) (imul_nn (1117082107/1250000000) (279272071/312500000) pt169.2 hd7.1 (by norm_num)) (imul_nx (-14922133/10000000000) (14922133/10000000000) pt169.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-564619253/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4457491849/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8921734723/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1790325681/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1707248793/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-209001887/1250000000) := imul_px (-1707248793/10000000000) (-209001887/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (1673281259/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (422924849/1250000000) := imul_nn (1673281259/5000000000) (422924849/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (113269361/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2518487/39062500) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3470034179/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (114214041/312500000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (59453313118141458491/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (237869397394400042257/8192000000000000000) := imul_nn (59453313118141458491/2048000000000000000) (237869397394400042257/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1021503/262144) (1023425/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (1997/512) (961/262144) (by norm_num) hx8
  have hc8r : (-7281859281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7231363761/10000000000) := cos_encl2 _ (1997/512) (isub (-7281859281/10000000000) (-7231363761/10000000000) (imul_py (-3628317951/5000000000) (-362829357/500000000) pt306.1 hd8.1 (by norm_num)) (imul_nx (-25223379/10000000000) (25223379/10000000000) pt306.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3453549509/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6853848229/10000000000) := sin_encl2 _ (1997/512) (iadd (-3453549509/5000000000) (-6853848229/10000000000) (imul_py (-6880496741/10000000000) (-3440225253/5000000000) pt306.2 hd8.1 (by norm_num)) (imul_nx (-26602277/10000000000) (26602277/10000000000) pt306.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7281859281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7231363761/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3453549509/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6853848229/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-64363177/250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2535988991/10000000000) := imul_px (-64363177/250000000) (-2535988991/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-488405853/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2403596919/10000000000) := imul_px (-488405853/2000000000) (-2403596919/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-530362409/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1891256319/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (514002457/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1251252393/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15705211972648276211/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251342716626169464401/8192000000000000000) := imul_nn (15705211972648276211/512000000000000000) (251342716626169464401/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1452565/262144) (1454571/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (2839/512) (1003/262144) (by norm_num) hx9
  have hc9r : (7370579669/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3711067009/5000000000) := cos_encl2 _ (2839/512) (isub (7370579669/10000000000) (3711067009/5000000000) (imul_nn (7396329773/10000000000) (3698191957/5000000000) pt307.1 hd9.1 (by norm_num)) (imul_nx (-3218763/1250000000) (3218763/1250000000) pt307.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-84479307/125000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-268067843/400000000) := sin_encl2 _ (2839/512) (iadd (-84479307/125000000) (-268067843/400000000) (imul_py (-6730044949/10000000000) (-3364997843/5000000000) pt307.2 hd9.1 (by norm_num)) (imul_px (-28299611/10000000000) (28299611/10000000000) pt307.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7370579669/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3711067009/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-84479307/125000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-268067843/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2435861967/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2474045853/10000000000) := imul_nn (2435861967/10000000000) (2474045853/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-450556519/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-110740317/500000000) := imul_px (-450556519/2000000000) (-110740317/500000000) hp9 hs9 (by norm_num)
  have hS9 : (314412331/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (291394767/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1224777681/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-963553947/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6583321039376600801/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131697505686391976379/4096000000000000000) := imul_nn (6583321039376600801/204800000000000000) (131697505686391976379/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (382221/524288) (386291/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1501/2048) (2035/524288) (by norm_num) hx10
  have hc10r : (7406281257/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7458273853/10000000000) := cos_encl2 _ (1501/2048) (isub (7406281257/10000000000) (7458273853/10000000000) (imul_nn (7432249561/10000000000) (7432305549/10000000000) pt308.1 hd10.1 (by norm_num)) (imul_px (-1623019/625000000) (1623019/625000000) pt308.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3330727633/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6719201977/10000000000) := sin_encl2 _ (1501/2048) (iadd (3330727633/5000000000) (6719201977/10000000000) (imul_nn (3345151711/5000000000) (6690353821/10000000000) pt308.2 hd10.1 (by norm_num)) (imul_px (-7212039/2500000000) (7212039/2500000000) pt308.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7406281257/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7458273853/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3330727633/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6719201977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2321099633/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (3773623/16000000) := imul_nn (2321099633/10000000000) (3773623/16000000) hp10 hc10 (by norm_num)
  have hi10 : (83506963/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1062399609/5000000000) := imul_nn (83506963/400000000) (1062399609/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (658877991/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2941303909/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (431448197/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1161245271/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (34279111872275717747/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274297638150780493833/8192000000000000000) := imul_nn (34279111872275717747/1024000000000000000) (274297638150780493833/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (539955/262144) (542157/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4227/2048) (1101/262144) (by norm_num) hx11
  have hc11r : (-4771187081/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1174288829/2500000000) := cos_encl2 _ (4227/2048) (isub (-4771187081/10000000000) (-1174288829/2500000000) (imul_py (-4734192077/10000000000) (-59176879/125000000) pt309.1 hd11.1 (by norm_num)) (imul_px (-9248751/2500000000) (9248751/2500000000) pt309.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (549275703/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8828255981/10000000000) := sin_encl2 _ (4227/2048) (iadd (549275703/625000000) (8828255981/10000000000) (imul_nn (8808294769/10000000000) (440418623/500000000) pt309.2 hd11.1 (by norm_num)) (imul_nx (-19883521/10000000000) (19883521/10000000000) pt309.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4771187081/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1174288829/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (549275703/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8828255981/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-719283807/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-280608259/2000000000) := imul_px (-719283807/5000000000) (-280608259/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (525020063/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (332727551/1250000000) := imul_nn (525020063/2000000000) (332727551/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (23938887/200000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (769131307/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3487996709/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3823065679/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (71045966024061918233/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284250956576001259163/8192000000000000000) := imul_nn (71045966024061918233/2048000000000000000) (284250956576001259163/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (429193/131072) (430327/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (6715/2048) (567/131072) (by norm_num) hx12
  have hc12r : (-2477980929/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-618749793/625000000) := cos_encl2 _ (6715/2048) (isub (-2477980929/2500000000) (-618749793/625000000) (imul_py (-4953003273/5000000000) (-4952956929/5000000000) pt310.1 hd12.1 (by norm_num)) (imul_nx (-591717/1000000000) (591717/1000000000) pt310.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1410709633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-264998541/2000000000) := sin_encl2 _ (6715/2048) (iadd (-1410709633/10000000000) (-264998541/2000000000) (imul_py (-1367857569/10000000000) (-1367844769/10000000000) pt310.2 hd12.1 (by norm_num)) (imul_nx (-1339127/312500000) (1339127/312500000) pt310.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2477980929/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-618749793/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1410709633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-264998541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1430663817/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2830275071/10000000000) := imul_px (-1430663817/5000000000) (-2830275071/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-407237039/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-189398741/5000000000) := imul_px (-407237039/10000000000) (-189398741/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-416095821/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1292012457/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (308075967/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3444268197/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (73334467079155986009/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29340712194948483013/819200000000000000) := imul_nn (73334467079155986009/2048000000000000000) (29340712194948483013/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1151235/262144) (1153533/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (9003/2048) (1149/262144) (by norm_num) hx13
  have hc13r : (-1576530249/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3069720051/10000000000) := cos_encl2 _ (9003/2048) (isub (-1576530249/5000000000) (-3069720051/10000000000) (imul_py (-3111405219/10000000000) (-311137533/1000000000) pt311.1 hd13.1 (by norm_num)) (imul_nx (-41655279/10000000000) (41655279/10000000000) pt311.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-148707449/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9489910323/10000000000) := sin_encl2 _ (9003/2048) (iadd (-148707449/156250000) (-9489910323/10000000000) (imul_py (-380145567/400000000) (-2375886971/2500000000) pt311.2 hd13.1 (by norm_num)) (imul_nx (-13637561/10000000000) (13637561/10000000000) pt311.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1576530249/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3069720051/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-148707449/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9489910323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-218625527/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-842898923/10000000000) := imul_px (-218625527/2500000000) (-842898923/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2639619053/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1302893271/5000000000) := imul_px (-2639619053/10000000000) (-1302893271/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-158680337/625000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-106745569/500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (441140617/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (167696331/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (943166101387537789/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37735550874015155429/1024000000000000000) := imul_nn (943166101387537789/25600000000000000) (37735550874015155429/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5689703/1048576) (5699225/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5561/1024) (4761/1048576) (by norm_num) hx14
  have hc14r : (51145423/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (413440987/625000000) := cos_encl2 _ (5561/1024) (isub (51145423/78125000) (413440987/625000000) (imul_nn (131616021/200000000) (3290434443/5000000000) pt312.1 hd14.1 (by norm_num)) (imul_nx (-17093453/5000000000) (17093453/5000000000) pt312.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7559300009/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-749946227/1000000000) := sin_encl2 _ (5561/1024) (iadd (-7559300009/10000000000) (-749946227/1000000000) (imul_py (-3764709973/5000000000) (-7529342333/10000000000) pt312.2 hd14.1 (by norm_num)) (imul_px (-29880063/10000000000) (29880063/10000000000) pt312.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (51145423/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (413440987/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7559300009/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-749946227/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (432927771/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1767948979/10000000000) := imul_nn (432927771/2500000000) (1767948979/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2020308997/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-991879287/5000000000) := imul_px (-2020308997/10000000000) (-991879287/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-201793577/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-366962401/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-78958419/500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1145276919/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (77425863299686439161/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1210064728728067069/32000000000000000) := imul_nn (77425863299686439161/2048000000000000000) (1210064728728067069/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (55711/524288) (60513/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (227/2048) (2401/524288) (by norm_num) hx15
  have hc15r : (9933465717/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4971850541/5000000000) := cos_encl2 _ (227/2048) (isub (9933465717/10000000000) (4971850541/5000000000) (imul_nn (993853129/1000000000) (9938635509/10000000000) pt313.1 hd15.1 (by norm_num)) (imul_px (-5065573/10000000000) (5065573/10000000000) pt313.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (530302139/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1151644719/10000000000) := sin_encl2 _ (227/2048) (iadd (530302139/5000000000) (1151644719/10000000000) (imul_nn (553059349/5000000000) (1106130299/10000000000) pt313.2 hd15.1 (by norm_num)) (imul_px (-2275721/500000000) (2275721/500000000) pt313.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9933465717/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4971850541/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (530302139/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1151644719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (253782009/1000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (513490807/2000000000) := imul_nn (253782009/1000000000) (513490807/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (270965131/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (297353557/10000000000) := imul_nn (270965131/10000000000) (297353557/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (865322891/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1100245817/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1308203249/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-423961681/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39635542078765365811/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79289799131458292079/2048000000000000000) := imul_nn (39635542078765365811/1024000000000000000) (79289799131458292079/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (528203/524288) (533173/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2073/2048) (2485/524288) (by norm_num) hx16
  have hc16r : (5259651551/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5340097781/10000000000) := cos_encl2 _ (2073/2048) (isub (5259651551/10000000000) (5340097781/10000000000) (imul_nn (5299844899/10000000000) (5299904433/10000000000) pt314.1 hd16.1 (by norm_num)) (imul_px (-10048337/2500000000) (10048337/2500000000) pt314.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8454820607/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2126289107/2500000000) := sin_encl2 _ (2073/2048) (iadd (8454820607/10000000000) (2126289107/2500000000) (imul_nn (847994089/1000000000) (1696007229/2000000000) pt314.2 hd16.1 (by norm_num)) (imul_px (-25120283/10000000000) (25120283/10000000000) pt314.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5259651551/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5340097781/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8454820607/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2126289107/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (5081047/39062500) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (667512541/5000000000) := imul_nn (5081047/39062500) (667512541/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (2090935333/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2126290121/10000000000) := imul_nn (2090935333/10000000000) (2126290121/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1515696907/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (883879179/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (195683021/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1278366759/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (20251100679971099029/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324094107640036984401/8192000000000000000) := imul_nn (20251100679971099029/512000000000000000) (324094107640036984401/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1943673/1048576) (1953671/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1903/1024) (4999/1048576) (by norm_num) hx17
  have hc17r : (-1441126237/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-139539407/500000000) := cos_encl2 _ (1903/1024) (isub (-1441126237/5000000000) (-139539407/500000000) (imul_py (-113461457/400000000) (-2836504189/10000000000) pt315.1 hd17.1 (by norm_num)) (imul_px (-45716049/10000000000) (45716049/10000000000) pt315.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1196954511/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9602790973/10000000000) := sin_encl2 _ (1903/1024) (iadd (1196954511/1250000000) (9602790973/10000000000) (imul_nn (9589159043/10000000000) (4794634009/5000000000) pt315.2 hd17.1 (by norm_num)) (imul_nx (-2704591/2000000000) (2704591/2000000000) pt315.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1441126237/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-139539407/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1196954511/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9602790973/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-699049323/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-133883081/2000000000) := imul_px (-699049323/10000000000) (-133883081/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (2296870271/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2329020303/10000000000) := imul_nn (2296870271/10000000000) (2329020303/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2332344491/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2866101311/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (615920471/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1803693531/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (10329827366247793673/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16531625787880129523/409600000000000000) := imul_nn (10329827366247793673/256000000000000000) (16531625787880129523/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (347573/131072) (348875/131072) hx18r (by norm_num)
  have hd18 := dtrig _ (5441/2048) (651/131072) (by norm_num) hx18
  have hc18r : (-1774115453/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8824170259/10000000000) := cos_encl2 _ (5441/2048) (isub (-1774115453/2000000000) (-8824170259/10000000000) (imul_py (-4423714163/5000000000) (-4423659599/5000000000) pt316.1 hd18.1 (by norm_num)) (imul_px (-23148939/10000000000) (23148939/10000000000) pt316.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (923358977/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2352369027/5000000000) := sin_encl2 _ (5441/2048) (iadd (923358977/2000000000) (2352369027/5000000000) (imul_nn (186429509/400000000) (2330397607/5000000000) pt316.2 hd18.1 (by norm_num)) (imul_nx (-1098571/250000000) (1098571/250000000) pt316.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1774115453/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8824170259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (923358977/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2352369027/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-2090816311/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2056524849/10000000000) := imul_px (-2090816311/10000000000) (-2056524849/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1075971239/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (110891803/1000000000) := imul_nn (1075971239/10000000000) (110891803/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (12076409/500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (404788231/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2077786797/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1179076273/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (84184454853320781909/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42102164908241341547/1024000000000000000) := imul_nn (84184454853320781909/2048000000000000000) (42102164908241341547/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (893013/262144) (895659/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6987/2048) (1323/262144) (by norm_num) hx19
  have hc19r : (-4825548003/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-300751483/312500000) := cos_encl2 _ (6987/2048) (isub (-4825548003/5000000000) (-300751483/312500000) (imul_py (-9637633101/10000000000) (-9637510361/10000000000) pt317.1 hd19.1 (by norm_num)) (imul_nx (-2692581/2000000000) (2692581/2000000000) pt317.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-27162281/100000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1309457427/5000000000) := sin_encl2 _ (6987/2048) (iadd (-27162281/100000000) (-1309457427/5000000000) (imul_py (-166724279/625000000) (-266755449/1000000000) pt317.2 hd19.1 (by norm_num)) (imul_nx (-12159909/2500000000) (12159909/2500000000) pt317.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4825548003/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-300751483/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-27162281/100000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1309457427/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1107057407/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2182657331/10000000000) := imul_px (-1107057407/5000000000) (-2182657331/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-623145897/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-118789807/2000000000) := imul_px (-623145897/10000000000) (-118789807/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-986293317/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1373080869/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3532427697/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4122356057/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (85650981433155223959/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (342684810504217078817/8192000000000000000) := imul_nn (85650981433155223959/2048000000000000000) (342684810504217078817/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4322591/1048576) (4333281/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8453/2048) (5345/1048576) (by norm_num) hx20
  have hc20r : (-5564055761/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5478985973/10000000000) := cos_encl2 _ (8453/2048) (isub (-5564055761/10000000000) (-5478985973/10000000000) (imul_py (-1104311347/2000000000) (-5521484999/10000000000) pt318.1 hd20.1 (by norm_num)) (imul_nx (-21249513/5000000000) (21249513/5000000000) pt318.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8365555867/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16618313/20000000) := sin_encl2 _ (8453/2048) (iadd (-8365555867/10000000000) (-16618313/20000000) (imul_py (-8337410343/10000000000) (-1042162753/1250000000) pt318.2 hd20.1 (by norm_num)) (imul_nx (-7036381/2500000000) (7036381/2500000000) pt318.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5564055761/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5478985973/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8365555867/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-16618313/20000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-622080753/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-302721181/2500000000) := imul_px (-622080753/5000000000) (-302721181/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-1870596383/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-18363673/100000000) := imul_px (-1870596383/10000000000) (-18363673/100000000) hp20 hs20 (by norm_num)
  have hS20 : (-160837407/500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2583965593/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (830915657/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2285988757/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (87045941016923454271/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2176662288585766807/51200000000000000) := imul_nn (87045941016923454271/2048000000000000000) (2176662288585766807/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1259171/262144) (1261917/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (1231/256) (1373/262144) (by norm_num) hx21
  have hc21r : (227104397/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1012697969/10000000000) := cos_encl2 _ (1231/256) (isub (227104397/2500000000) (1012697969/10000000000) (imul_nn (96055119/1000000000) (960564367/10000000000) pt319.1 hd21.1 (by norm_num)) (imul_nx (-26066801/5000000000) (26066801/5000000000) pt319.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4979394963/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2487147833/2500000000) := sin_encl2 _ (1231/256) (iadd (-4979394963/5000000000) (-2487147833/2500000000) (imul_py (-9953758893/10000000000) (-1990724473/2000000000) pt319.2 hd21.1 (by norm_num)) (imul_px (-5031033/10000000000) (5031033/10000000000) pt319.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (227104397/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1012697969/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4979394963/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2487147833/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (195889281/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (44197791/2000000000) := imul_nn (195889281/10000000000) (44197791/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-434637501/2000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-536323391/2500000000) := imul_px (-434637501/2000000000) (-536323391/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-3020858859/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1181488319/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-511356191/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (140695193/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (88375994783940651443/2048000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353587437282213734283/8192000000000000000) := imul_nn (88375994783940651443/2048000000000000000) (353587437282213734283/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5718121/1048576) (5729175/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11179/2048) (5527/1048576) (by norm_num) hx22
  have hc22r : (3374525661/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6826558793/10000000000) := cos_encl2 _ (11179/2048) (isub (3374525661/5000000000) (6826558793/10000000000) (imul_nn (678775791/1000000000) (1357570441/2000000000) pt320.1 hd22.1 (by norm_num)) (imul_nx (-9676647/2500000000) (9676647/2500000000) pt320.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-461196693/625000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1826872027/2500000000) := sin_encl2 _ (11179/2048) (iadd (-461196693/625000000) (-1826872027/2500000000) (imul_py (-1835842151/2500000000) (-229477081/312500000) pt320.2 hd22.1 (by norm_num)) (imul_px (-8944621/2500000000) (8944621/2500000000) pt320.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3374525661/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6826558793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-461196693/625000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1826872027/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1421632327/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (291085651/2000000000) := imul_nn (1421632327/10000000000) (291085651/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1573240559/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-769631229/5000000000) := imul_px (-1573240559/10000000000) (-769631229/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-399806633/2500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-907548383/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-8338387/40000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-279713453/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (44823457563801668873/1024000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (358672318854454006377/8192000000000000000) := imul_nn (44823457563801668873/1024000000000000000) (358672318854454006377/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (99513/16384) (99687/16384) hx23r (by norm_num)
  have hd23 := dtrig _ (6225/1024) (87/16384) (by norm_num) hx23
  have hc23r : (391262839/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2450808207/2500000000) := cos_encl2 _ (6225/1024) (isub (391262839/400000000) (2450808207/2500000000) (imul_nn (1224041609/1250000000) (9792470931/10000000000) pt321.1 hd23.1 (by norm_num)) (imul_nx (-10761897/10000000000) (10761897/10000000000) pt321.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2078698643/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-987336439/5000000000) := sin_encl2 _ (6225/1024) (iadd (-2078698643/10000000000) (-987336439/5000000000) (imul_py (-126668753/625000000) (-2026671473/10000000000) pt321.2 hd23.1 (by norm_num)) (imul_px (-10399719/2000000000) (10399719/2000000000) pt321.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (391262839/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2450808207/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2078698643/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-987336439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (2014768371/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (204411689/1000000000) := imul_nn (2014768371/10000000000) (204411689/1000000000) hp23 hc23 (by norm_num)
  have hi23 : (-433438957/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-406735121/10000000000) := imul_px (-433438957/10000000000) (-406735121/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (415541839/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1136568507/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2518035707/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-902651193/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (90863737063451105591/2048000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (363540755707434499613/8192000000000000000) := imul_nn (90863737063451105591/2048000000000000000) (363540755707434499613/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (403447/1048576) (414729/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (799/2048) (5641/1048576) (by norm_num) hx24
  have hc24r : (461398859/500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1853806087/2000000000) := cos_encl2 _ (799/2048) (isub (461398859/500000000) (1853806087/2000000000) (imul_nn (9248436891/10000000000) (2312142681/2500000000) pt322.1 hd24.1 (by norm_num)) (imul_px (-20459711/10000000000) (20459711/10000000000) pt322.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (3753339283/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1926451481/5000000000) := sin_encl2 _ (799/2048) (iadd (3753339283/10000000000) (1926451481/5000000000) (imul_nn (760618721/2000000000) (23769679/62500000) pt322.2 hd24.1 (by norm_num)) (imul_px (-24877161/5000000000) (24877161/5000000000) pt322.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (461398859/500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1853806087/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (3753339283/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1926451481/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (930206021/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1892034089/10000000000) := imul_nn (930206021/5000000000) (1892034089/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (151338857/2000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (196617753/2500000000) := imul_nn (151338857/2000000000) (196617753/2500000000) hp24 hs24 (by norm_num)
  have hS24 : (2275953881/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (757150649/2500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-880670711/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-509415687/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (11503859838597464537/256000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368210424482601103709/8192000000000000000) := imul_nn (11503859838597464537/256000000000000000) (368210424482601103709/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1001021/1048576) (1012163/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (983/1024) (5571/1048576) (by norm_num) hx25
  have hc25r : (355744819/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2889520827/5000000000) := cos_encl2 _ (983/1024) (isub (355744819/625000000) (2889520827/5000000000) (imul_nn (716929863/1250000000) (2867759927/5000000000) pt323.1 hd25.1 (by norm_num)) (imul_px (-217609/50000000) (217609/50000000) pt323.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (326444147/400000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4111082001/5000000000) := sin_encl2 _ (983/1024) (iadd (326444147/400000000) (4111082001/5000000000) (imul_nn (8191576031/10000000000) (4095845823/5000000000) pt323.2 hd25.1 (by norm_num)) (imul_px (-7618089/2500000000) (7618089/2500000000) pt323.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (355744819/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (2889520827/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (326444147/400000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (4111082001/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (1124158323/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (72238081/625000000) := imul_nn (1124158323/10000000000) (72238081/625000000) hp25 hc25 (by norm_num)
  have hi25 : (402956177/2500000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1644434173/10000000000) := imul_nn (402956177/2500000000) (1644434173/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (850028051/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (1046102973/2500000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-74758357/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (625602799/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp325 rp326 h1 h2
  have hx26r : (93152238118545173367/2048000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (372696921080918184971/8192000000000000000) := imul_nn (93152238118545173367/2048000000000000000) (372696921080918184971/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1574653/1048576) (1586435/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3087/2048) (5891/1048576) (by norm_num) hx26
  have hc26r : (289108573/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (345181403/5000000000) := cos_encl2 _ (3087/2048) (isub (289108573/5000000000) (345181403/5000000000) (imul_nn (63428497/1000000000) (317147491/5000000000) pt324.1 hd26.1 (by norm_num)) (imul_px (-3504239/625000000) (3504239/625000000) pt324.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9976142191/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (39933707/40000000) := sin_encl2 _ (3087/2048) (iadd (9976142191/10000000000) (39933707/40000000) (imul_nn (9979705721/10000000000) (498993161/500000000) pt324.2 hd26.1 (by norm_num)) (imul_px (-356353/1000000000) (356353/1000000000) pt324.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (289108573/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (345181403/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9976142191/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (39933707/40000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (111963551/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (67695689/5000000000) := imul_nn (111963551/10000000000) (67695689/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (965869243/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1957912403/10000000000) := imul_nn (965869243/5000000000) (1957912403/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (702415151/2000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (431980327/1000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (445555443/2500000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1291757601/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-431980327/2000000000) (-1742318831/10000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (777519267/312500000) (9018886947/2500000000) hT hI26 (by norm_num)
  have e3 := icmul (1455526163/5000000000) (880043957/2500000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (5126353447/2000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (7570680957/2000000000) := iadd (5126353447/2000000000) (7570680957/2000000000) (iadd (22720714909/10000000000) (34333228957/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4903015523/1000000000) (60320631819/10000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-1291757601/10000000000) (-442074541/5000000000) hM hI26 (by norm_num)
  have f3 := icmul (12556300159/2500000000) (25452861239/5000000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (-495709083/5000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (711699299/625000000) := isub (-495709083/5000000000) (711699299/625000000) (isub (6239288039/1250000000) (3080619471/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (129/256) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-67695689/10000000000) (-55544417/10000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (26967937037/10000000000) (13669894879/5000000000) hT hi26 (by norm_num)
  have hY := iadd (6725060337/2500000000) (27284245341/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (390765367/2500000000) (945285347/5000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-489478101/5000000000) (-958323389/10000000000) hM hi26 (by norm_num)
  have hYI := isub (2521384857/10000000000) (179345431/625000000) v1 v2 (by norm_num)
  have hm := imul_py (-129/512) (-127/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-488095327057/2500000000) (-975710946321/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (272729397/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-26433559571/10000000000) (-21848812459/10000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (0) (53398027/2500000000) hwi hi26 (by norm_num)
  have hZ := iadd (-26433559571/10000000000) (-21635220351/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (3692521/2500000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-382259157877/10000000000) (-376963677243/10000000000) hw hi26 (by norm_num)
  have hZI := isub (376963677243/10000000000) (382273927961/10000000000) g3 g4 (by norm_num)
  have hPR2 : (744057601/625000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (24333940457/10000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-12179647/100000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (2270346661/2000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (744057601/625000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 26 σ t (1/2) (129/256) (114391/8192) (3290285/16777216) (744057601/625000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

end RB2_H_c46
end EM

#print axioms EM.RB2_H_c46.tile0
#print axioms EM.RB2_H_c46.tile1
#print axioms EM.RB2_H_c46.tile2
#print axioms EM.RB2_H_c46.tile3
#print axioms EM.RB2_H_c46.tile4
#print axioms EM.RB2_H_c46.tile5
#print axioms EM.RB2_H_c46.tile6
#print axioms EM.RB2_H_c46.tile7
#print axioms EM.RB2_H_c46.tile8
#print axioms EM.RB2_H_c46.tile9
