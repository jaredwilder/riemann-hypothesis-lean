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
namespace RB2_H_c47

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

theorem pt0 : ((-9675673719/10000000000) ≤ Real.cos (6957/2048) ∧ Real.cos (6957/2048) ≤ (-4837836859/5000000000)) ∧ ((-2526131051/10000000000) ≤ Real.sin (6957/2048) ∧ Real.sin (6957/2048) ≤ (-50522621/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (129/256) 129 256 (11831203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 128 256 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-373617303/400000000) ≤ Real.cos (2843/1024) ∧ Real.cos (2843/1024) ≤ (-4670216287/5000000000)) ∧ ((1785799493/5000000000) ≤ Real.sin (2843/1024) ∧ Real.sin (2843/1024) ≤ (3571598987/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (129/256) 129 256 (602803/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 128 256 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((4361909741/5000000000) ≤ Real.cos (523/1024) ∧ Real.cos (523/1024) ≤ (8723819483/10000000000)) ∧ ((1222062131/2500000000) ≤ Real.sin (523/1024) ∧ Real.sin (523/1024) ≤ (195529941/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (129/256) 129 256 (4171651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 128 256 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-8845068369/10000000000) ≤ Real.cos (1857/512) ∧ Real.cos (1857/512) ≤ (-552816773/625000000)) ∧ ((-1166318073/2500000000) ≤ Real.sin (1857/512) ∧ Real.sin (1857/512) ≤ (-4665272291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (129/256) 129 256 (3727987/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 128 256 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((4969597023/5000000000) ≤ Real.cos (6321/1024) ∧ Real.cos (6321/1024) ≤ (9939194047/10000000000)) ∧ ((-1101100223/10000000000) ≤ Real.sin (6321/1024) ∧ Real.sin (6321/1024) ≤ (-550550111/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (129/256) 129 256 (850187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 128 256 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-45438717/100000000) ≤ Real.cos (4183/2048) ∧ Real.cos (4183/2048) ≤ (-4543871699/10000000000)) ∧ ((8908042993/10000000000) ≤ Real.sin (4183/2048) ∧ Real.sin (4183/2048) ≤ (4454021497/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (129/256) 129 256 (6293171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 128 256 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1801511863/2500000000) ≤ Real.cos (8003/2048) ∧ Real.cos (8003/2048) ≤ (-7206047451/10000000000)) ∧ ((-3466730453/5000000000) ≤ Real.sin (8003/2048) ∧ Real.sin (8003/2048) ≤ (-1386692181/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (129/256) 129 256 (5883653/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 128 256 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((232671169/312500000) ≤ Real.cos (11371/2048) ∧ Real.cos (11371/2048) ≤ (7445477409/10000000000)) ∧ ((-3337846093/5000000000) ≤ Real.sin (11371/2048) ∧ Real.sin (11371/2048) ≤ (-1335138437/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (129/256) 129 256 (5544609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 128 256 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((59038487/80000000) ≤ Real.cos (1517/2048) ∧ Real.cos (1517/2048) ≤ (1844952719/2500000000)) ∧ ((843526743/1250000000) ≤ Real.sin (1517/2048) ∧ Real.sin (1517/2048) ≤ (1349642789/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (129/256) 129 256 (2628957/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 128 256 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-600357789/1250000000) ≤ Real.cos (4243/2048) ∧ Real.cos (4243/2048) ≤ (-4802862311/10000000000)) ∧ ((175422363/200000000) ≤ Real.sin (4243/2048) ∧ Real.sin (4243/2048) ≤ (8771118151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (129/256) 129 256 (2505679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 128 256 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9895017961/10000000000) ≤ Real.cos (6731/2048) ∧ Real.cos (6731/2048) ≤ (-247375449/250000000)) ∧ ((-722602857/5000000000) ≤ Real.sin (6731/2048) ∧ Real.sin (6731/2048) ≤ (-1445205713/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (129/256) 129 256 (4796379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 128 256 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-1513879021/5000000000) ≤ Real.cos (9021/2048) ∧ Real.cos (9021/2048) ≤ (-3027758041/10000000000)) ∧ ((-4765309047/5000000000) ≤ Real.sin (9021/2048) ∧ Real.sin (9021/2048) ≤ (-9530618093/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (129/256) 129 256 (4606771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 128 256 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((6646790399/10000000000) ≤ Real.cos (2785/512) ∧ Real.cos (2785/512) ≤ (1038561/1562500)) ∧ ((-747129021/1000000000) ≤ Real.sin (2785/512) ∧ Real.sin (2785/512) ≤ (-7471290209/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (129/256) 129 256 (4437911/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 128 256 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((4963973001/5000000000) ≤ Real.cos (123/1024) ∧ Real.cos (123/1024) ≤ (9927946003/10000000000)) ∧ ((149785689/1250000000) ≤ Real.sin (123/1024) ∧ Real.sin (123/1024) ≤ (1198285513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (129/256) 129 256 (2143137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 128 256 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((2612584561/5000000000) ≤ Real.cos (2091/2048) ∧ Real.cos (2091/2048) ≤ (5225169123/10000000000)) ∧ ((4263144603/5000000000) ≤ Real.sin (2091/2048) ∧ Real.sin (2091/2048) ≤ (8526289207/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (129/256) 129 256 (4149121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 128 256 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-2925376017/10000000000) ≤ Real.cos (3825/2048) ∧ Real.cos (3825/2048) ≤ (-182836001/625000000)) ∧ ((2390635051/2500000000) ≤ Real.sin (3825/2048) ∧ Real.sin (3825/2048) ≤ (1912508041/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (129/256) 129 256 (4024285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 128 256 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-8890286763/10000000000) ≤ Real.cos (1365/512) ∧ Real.cos (1365/512) ≤ (-4445143381/5000000000)) ∧ ((4578515183/10000000000) ≤ Real.sin (1365/512) ∧ Real.sin (1365/512) ≤ (286157199/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (129/256) 129 256 (3910029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 128 256 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9612470573/10000000000) ≤ Real.cos (3503/1024) ∧ Real.cos (3503/1024) ≤ (-2403117643/2500000000)) ∧ ((-2756884019/10000000000) ≤ Real.sin (3503/1024) ∧ Real.sin (3503/1024) ≤ (-1378442009/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (129/256) 129 256 (3804939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (15035/65536) :=
  rpow_hi 19 (by norm_num) (1/2) 128 256 (15035/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-5435776937/10000000000) ≤ Real.cos (4237/1024) ∧ Real.cos (4237/1024) ≤ (-679472117/1250000000)) ∧ ((-2098397143/2500000000) ≤ Real.sin (4237/1024) ∧ Real.sin (4237/1024) ≤ (-8393588571/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (129/256) 129 256 (3707853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1875751/8388608) :=
  rpow_hi 20 (by norm_num) (1/2) 128 256 (1875751/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((1062576991/10000000000) ≤ Real.cos (9869/2048) ∧ Real.cos (9869/2048) ≤ (33205531/312500000)) ∧ ((-2485846563/2500000000) ≤ Real.sin (9869/2048) ∧ Real.sin (9869/2048) ≤ (-9943386251/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (129/256) 129 256 (904451/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3661091/16777216) :=
  rpow_hi 21 (by norm_num) (1/2) 128 256 (3661091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((1372558451/2000000000) ≤ Real.cos (175/32) ∧ Real.cos (175/32) ≤ (107231129/156250000)) ∧ ((-7273381777/10000000000) ≤ Real.sin (175/32) ∧ Real.sin (175/32) ≤ (-454586361/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (129/256) 129 256 (3533983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3576917/16777216) :=
  rpow_hi 22 (by norm_num) (1/2) 128 256 (3576917/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((9812737359/10000000000) ≤ Real.cos (12471/2048) ∧ Real.cos (12471/2048) ≤ (122659217/125000000)) ∧ ((-1926184183/10000000000) ≤ Real.sin (12471/2048) ∧ Real.sin (12471/2048) ≤ (-963092091/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (129/256) 129 256 (3455703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1749147/8388608) :=
  rpow_hi 23 (by norm_num) (1/2) 128 256 (1749147/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((9209088071/10000000000) ≤ Real.cos (205/512) ∧ Real.cos (205/512) ≤ (1151136009/1250000000)) ∧ ((194889051/500000000) ≤ Real.sin (205/512) ∧ Real.sin (205/512) ≤ (3897781021/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (129/256) 129 256 (3382381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3424637/16777216) :=
  rpow_hi 24 (by norm_num) (1/2) 128 256 (3424637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((5647193937/10000000000) ≤ Real.cos (497/512) ∧ Real.cos (497/512) ≤ (2823596969/5000000000)) ∧ ((257900933/312500000) ≤ Real.sin (497/512) ∧ Real.sin (497/512) ≤ (8252829857/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (129/256) 129 256 (1656757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1677723/8388608) :=
  rpow_hi 25 (by norm_num) (1/2) 128 256 (1677723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((105410977/2000000000) ≤ Real.cos (3109/2048) ∧ Real.cos (3109/2048) ≤ (263527443/5000000000)) ∧ ((4993050499/5000000000) ≤ Real.sin (3109/2048) ∧ Real.sin (3109/2048) ≤ (9986100999/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (129/256) 129 256 (1624335/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3290285/16777216) :=
  rpow_hi 26 (by norm_num) (1/2) 128 256 (3290285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-968181219/1000000000) ≤ Real.cos (869/256) ∧ Real.cos (869/256) ≤ (-9681812189/10000000000)) ∧ ((-156406331/625000000) ≤ Real.sin (869/256) ∧ Real.sin (869/256) ≤ (-500500259/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 130 256 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((2:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1478901/2097152) :=
  rpow_hi 2 (by norm_num) (129/256) 129 256 (1478901/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-932640979/1000000000) ≤ Real.cos (2839/1024) ∧ Real.cos (2839/1024) ≤ (-9326409789/10000000000)) ∧ ((3608057709/10000000000) ≤ Real.sin (2839/1024) ∧ Real.sin (2839/1024) ≤ (360805771/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 130 256 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((3:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (9644853/16777216) :=
  rpow_hi 3 (by norm_num) (129/256) 129 256 (9644853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((546723987/625000000) ≤ Real.cos (259/512) ∧ Real.cos (259/512) ≤ (8747583793/10000000000)) ∧ ((2422796823/5000000000) ≤ Real.sin (259/512) ∧ Real.sin (259/512) ≤ (4845593647/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 130 256 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((4:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (8343307/16777216) :=
  rpow_hi 4 (by norm_num) (129/256) 129 256 (8343307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-221749957/250000000) ≤ Real.cos (7417/2048) ∧ Real.cos (7417/2048) ≤ (-8869998279/10000000000)) ∧ ((-18037881/39062500) ≤ Real.sin (7417/2048) ∧ Real.sin (7417/2048) ≤ (-923539507/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 130 256 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((5:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (7455979/16777216) :=
  rpow_hi 5 (by norm_num) (129/256) 129 256 (7455979/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((9932571707/10000000000) ≤ Real.cos (6315/1024) ∧ Real.cos (6315/1024) ≤ (2483142927/2500000000)) ∧ ((-579659227/5000000000) ≤ Real.sin (6315/1024) ∧ Real.sin (6315/1024) ≤ (-1159318453/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 130 256 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((6:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (6801501/16777216) :=
  rpow_hi 6 (by norm_num) (129/256) 129 256 (6801501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-4487235343/10000000000) ≤ Real.cos (2085/1024) ∧ Real.cos (2085/1024) ≤ (-2243617671/5000000000)) ∧ ((8936706271/10000000000) ≤ Real.sin (2085/1024) ∧ Real.sin (2085/1024) ≤ (279272071/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 130 256 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((7:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (786647/2097152) :=
  rpow_hi 7 (by norm_num) (129/256) 129 256 (786647/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-3628317951/5000000000) ≤ Real.cos (1997/512) ∧ Real.cos (1997/512) ≤ (-7256635901/10000000000)) ∧ ((-6880496741/10000000000) ≤ Real.sin (1997/512) ∧ Real.sin (1997/512) ≤ (-344024837/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 130 256 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((8:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2941829/8388608) :=
  rpow_hi 8 (by norm_num) (129/256) 129 256 (2941829/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((7396383913/10000000000) ≤ Real.cos (2839/512) ∧ Real.cos (2839/512) ≤ (3698191957/5000000000)) ∧ ((-6730044949/10000000000) ≤ Real.sin (2839/512) ∧ Real.sin (2839/512) ≤ (-1682511237/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 130 256 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((9:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2772307/8388608) :=
  rpow_hi 9 (by norm_num) (129/256) 129 256 (2772307/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((1858076387/2500000000) ≤ Real.cos (1501/2048) ∧ Real.cos (1501/2048) ≤ (7432305549/10000000000)) ∧ ((334517691/500000000) ≤ Real.sin (1501/2048) ∧ Real.sin (1501/2048) ≤ (6690353821/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 130 256 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((10:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5257919/16777216) :=
  rpow_hi 10 (by norm_num) (129/256) 129 256 (5257919/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-4734192077/10000000000) ≤ Real.cos (4227/2048) ∧ Real.cos (4227/2048) ≤ (-1183548019/2500000000)) ∧ ((8808372459/10000000000) ≤ Real.sin (4227/2048) ∧ Real.sin (4227/2048) ≤ (440418623/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 130 256 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((11:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5011363/16777216) :=
  rpow_hi 11 (by norm_num) (129/256) 129 256 (5011363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-4953003273/5000000000) ≤ Real.cos (6715/2048) ∧ Real.cos (6715/2048) ≤ (-1981201309/2000000000)) ∧ ((-1367857569/10000000000) ≤ Real.sin (6715/2048) ∧ Real.sin (6715/2048) ≤ (-42745549/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 130 256 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((12:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (149887/524288) :=
  rpow_hi 12 (by norm_num) (129/256) 129 256 (149887/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-3111405219/10000000000) ≤ Real.cos (9003/2048) ∧ Real.cos (9003/2048) ≤ (-1555702609/5000000000)) ∧ ((-380145567/400000000) ≤ Real.sin (9003/2048) ∧ Real.sin (9003/2048) ≤ (-4751819587/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 130 256 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((13:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (575847/2097152) :=
  rpow_hi 13 (by norm_num) (129/256) 129 256 (575847/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((1316173777/2000000000) ≤ Real.cos (5561/1024) ∧ Real.cos (5561/1024) ≤ (3290434443/5000000000)) ∧ ((-3764709973/5000000000) ≤ Real.sin (5561/1024) ∧ Real.sin (5561/1024) ≤ (-1505883989/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 130 256 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((14:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1109479/4194304) :=
  rpow_hi 14 (by norm_num) (129/256) 129 256 (1109479/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((2484658877/2500000000) ≤ Real.cos (227/2048) ∧ Real.cos (227/2048) ≤ (9938635509/10000000000)) ∧ ((553065149/5000000000) ≤ Real.sin (227/2048) ∧ Real.sin (227/2048) ≤ (1106130299/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 130 256 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((15:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (4286279/16777216) :=
  rpow_hi 15 (by norm_num) (129/256) 129 256 (4286279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((331244027/625000000) ≤ Real.cos (2073/2048) ∧ Real.cos (2073/2048) ≤ (5299904433/10000000000)) ∧ ((530002259/625000000) ≤ Real.sin (2073/2048) ∧ Real.sin (2073/2048) ≤ (1696007229/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 130 256 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((16:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2074563/8388608) :=
  rpow_hi 16 (by norm_num) (129/256) 129 256 (2074563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-113461457/400000000) ≤ Real.cos (1903/1024) ∧ Real.cos (1903/1024) ≤ (-354567053/1250000000)) ∧ ((9589268017/10000000000) ≤ Real.sin (1903/1024) ∧ Real.sin (1903/1024) ≤ (4794634009/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (65/128) 130 256 (3979993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((17:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2012145/8388608) :=
  rpow_hi 17 (by norm_num) (129/256) 129 256 (2012145/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-4423714163/5000000000) ≤ Real.cos (5441/2048) ∧ Real.cos (5441/2048) ≤ (-353897133/400000000)) ∧ ((4660795213/10000000000) ≤ Real.sin (5441/2048) ∧ Real.sin (5441/2048) ≤ (2330397607/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (65/128) 130 256 (3866131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((18:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1955017/8388608) :=
  rpow_hi 18 (by norm_num) (129/256) 129 256 (1955017/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((-9637633101/10000000000) ≤ Real.cos (6987/2048) ∧ Real.cos (6987/2048) ≤ (-96376331/100000000)) ∧ ((-166724279/625000000) ≤ Real.sin (6987/2048) ∧ Real.sin (6987/2048) ≤ (-2667588463/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (65/128) 130 256 (1880713/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((19:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (237809/1048576) :=
  rpow_hi 19 (by norm_num) (129/256) 129 256 (237809/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((-1104311347/2000000000) ≤ Real.cos (8453/2048) ∧ Real.cos (8453/2048) ≤ (-2760778367/5000000000)) ∧ ((-8337410343/10000000000) ≤ Real.sin (8453/2048) ∧ Real.sin (8453/2048) ≤ (-4168705171/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (65/128) 130 256 (916179/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((20:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1853929/8388608) :=
  rpow_hi 20 (by norm_num) (129/256) 129 256 (1853929/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((480282183/5000000000) ≤ Real.cos (1231/256) ∧ Real.cos (1231/256) ≤ (960564367/10000000000)) ∧ ((-9953758893/10000000000) ≤ Real.sin (1231/256) ∧ Real.sin (1231/256) ≤ (-2488439723/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (65/128) 130 256 (3575033/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((21:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3617809/16777216) :=
  rpow_hi 21 (by norm_num) (129/256) 129 256 (3617809/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((1696963051/2500000000) ≤ Real.cos (11179/2048) ∧ Real.cos (11179/2048) ≤ (1357570441/2000000000)) ∧ ((-1835842151/2500000000) ≤ Real.sin (11179/2048) ∧ Real.sin (11179/2048) ≤ (-7343368603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (65/128) 130 256 (3491569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((22:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (883497/4194304) :=
  rpow_hi 22 (by norm_num) (129/256) 129 256 (883497/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((979247093/1000000000) ≤ Real.cos (6225/1024) ∧ Real.cos (6225/1024) ≤ (9792470931/10000000000)) ∧ ((-126668753/625000000) ≤ Real.sin (6225/1024) ∧ Real.sin (6225/1024) ≤ (-2026700047/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (65/128) 130 256 (853409/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((23:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (863927/4194304) :=
  rpow_hi 23 (by norm_num) (129/256) 129 256 (863927/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((9248570723/10000000000) ≤ Real.cos (799/2048) ∧ Real.cos (799/2048) ≤ (2312142681/2500000000)) ∧ ((3803148639/10000000000) ≤ Real.sin (799/2048) ∧ Real.sin (799/2048) ≤ (23769679/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (65/128) 130 256 (3340651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((24:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1691193/8388608) :=
  rpow_hi 24 (by norm_num) (129/256) 129 256 (1691193/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((5735519853/10000000000) ≤ Real.cos (983/1024) ∧ Real.cos (983/1024) ≤ (2867759927/5000000000)) ∧ ((1638338329/2000000000) ≤ Real.sin (983/1024) ∧ Real.sin (983/1024) ≤ (4095845823/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (65/128) 130 256 (204507/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((25:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3313519/16777216) :=
  rpow_hi 25 (by norm_num) (129/256) 129 256 (3313519/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((634294981/10000000000) ≤ Real.cos (3087/2048) ∧ Real.cos (3087/2048) ≤ (317147491/5000000000)) ∧ ((9979863219/10000000000) ≤ Real.sin (3087/2048) ∧ Real.sin (3087/2048) ≤ (498993161/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (65/128) 130 256 (3207587/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((26:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3248675/16777216) :=
  rpow_hi 26 (by norm_num) (129/256) 129 256 (3248675/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((-4834738789/5000000000) ≤ Real.cos (3481/1024) ∧ Real.cos (3481/1024) ≤ (-9669477577/10000000000)) ∧ ((-2549745749/10000000000) ≤ Real.sin (3481/1024) ∧ Real.sin (3481/1024) ≤ (-637436437/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt151 : ((-1870517121/2000000000) ≤ Real.cos (5693/2048) ∧ Real.cos (5693/2048) ≤ (-2338146401/2500000000)) ∧ ((3539652879/10000000000) ≤ Real.sin (5693/2048) ∧ Real.sin (5693/2048) ≤ (44245661/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt152 : ((4351126877/5000000000) ≤ Real.cos (1055/2048) ∧ Real.cos (1055/2048) ≤ (1740450751/2000000000)) ∧ ((4926538297/10000000000) ≤ Real.sin (1055/2048) ∧ Real.sin (1055/2048) ≤ (2463269149/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt153 : ((-8819883291/10000000000) ≤ Real.cos (7439/2048) ∧ Real.cos (7439/2048) ≤ (-881988329/1000000000)) ∧ ((-2356356231/5000000000) ≤ Real.sin (7439/2048) ∧ Real.sin (7439/2048) ≤ (-4712712461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt154 : ((9945983167/10000000000) ≤ Real.cos (12655/2048) ∧ Real.cos (12655/2048) ≤ (155405987/156250000)) ∧ ((-1037987877/10000000000) ≤ Real.sin (12655/2048) ∧ Real.sin (12655/2048) ≤ (-259496969/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt155 : ((-1151164971/2500000000) ≤ Real.cos (4197/2048) ∧ Real.cos (4197/2048) ≤ (-4604659883/10000000000)) ∧ ((2219193369/2500000000) ≤ Real.sin (4197/2048) ∧ Real.sin (4197/2048) ≤ (8876773477/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt156 : ((-7158482747/10000000000) ≤ Real.cos (8017/2048) ∧ Real.cos (8017/2048) ≤ (-3579241373/5000000000)) ∧ ((-1745639653/2500000000) ≤ Real.sin (8017/2048) ∧ Real.sin (8017/2048) ≤ (-6982558611/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt157 : ((3747085749/5000000000) ≤ Real.cos (5693/1024) ∧ Real.cos (5693/1024) ≤ (7494171499/10000000000)) ∧ ((-6620981313/10000000000) ≤ Real.sin (5693/1024) ∧ Real.sin (5693/1024) ≤ (-103452833/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt158 : ((7330187981/10000000000) ≤ Real.cos (383/512) ∧ Real.cos (383/512) ≤ (3665093991/5000000000)) ∧ ((6802083809/10000000000) ≤ Real.sin (383/512) ∧ Real.sin (383/512) ≤ (680208381/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt159 : ((-1217809851/2500000000) ≤ Real.cos (4259/2048) ∧ Real.cos (4259/2048) ≤ (-4871239403/10000000000)) ∧ ((4366664249/5000000000) ≤ Real.sin (4259/2048) ∧ Real.sin (4259/2048) ≤ (8733328499/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt160 : ((-9882680867/10000000000) ≤ Real.cos (1687/512) ∧ Real.cos (1687/512) ≤ (-4941340433/5000000000)) ∧ ((-1527291361/10000000000) ≤ Real.sin (1687/512) ∧ Real.sin (1687/512) ≤ (-9545571/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt161 : ((-368567883/1250000000) ≤ Real.cos (4519/1024) ∧ Real.cos (4519/1024) ≤ (-2948543063/10000000000)) ∧ ((-477771111/500000000) ≤ Real.sin (4519/1024) ∧ Real.sin (4519/1024) ≤ (-9555422219/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt162 : ((6712198467/10000000000) ≤ Real.cos (5579/1024) ∧ Real.cos (5579/1024) ≤ (1678049617/2500000000)) ∧ ((-3706291669/5000000000) ≤ Real.sin (5579/1024) ∧ Real.sin (5579/1024) ≤ (-7412583337/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt163 : ((9917030879/10000000000) ≤ Real.cos (33/256) ∧ Real.cos (33/256) ≤ (61981443/62500000)) ∧ ((321373861/2500000000) ≤ Real.sin (33/256) ∧ Real.sin (33/256) ≤ (257099089/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt164 : ((64323051/125000000) ≤ Real.cos (1055/1024) ∧ Real.cos (1055/1024) ≤ (5145844081/10000000000)) ∧ ((8574397279/10000000000) ≤ Real.sin (1055/1024) ∧ Real.sin (1055/1024) ≤ (53589983/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt165 : ((-120558553/400000000) ≤ Real.cos (961/512) ∧ Real.cos (961/512) ≤ (-188372739/625000000)) ∧ ((4767494679/5000000000) ≤ Real.sin (961/512) ∧ Real.sin (961/512) ≤ (9534989359/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt166 : ((-2233643549/2500000000) ≤ Real.cos (685/256) ∧ Real.cos (685/256) ≤ (-1786914839/2000000000)) ∧ ((4491479037/10000000000) ≤ Real.sin (685/256) ∧ Real.sin (685/256) ≤ (2245739519/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt167 : ((-9585089951/10000000000) ≤ Real.cos (3513/1024) ∧ Real.cos (3513/1024) ≤ (-191701799/200000000)) ∧ ((-2850622853/10000000000) ≤ Real.sin (3513/1024) ∧ Real.sin (3513/1024) ≤ (-712655713/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt168 : ((-1070710081/2000000000) ≤ Real.cos (4247/1024) ∧ Real.cos (4247/1024) ≤ (-1338387601/2500000000)) ∧ ((-8446271253/10000000000) ≤ Real.sin (4247/1024) ∧ Real.sin (4247/1024) ≤ (-2111567813/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt169 : ((582238947/5000000000) ≤ Real.cos (4945/1024) ∧ Real.cos (4945/1024) ≤ (232895579/2000000000)) ∧ ((-4965984073/5000000000) ≤ Real.sin (4945/1024) ∧ Real.sin (4945/1024) ≤ (-1986393629/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt170 : ((1733373251/2500000000) ≤ Real.cos (2805/512) ∧ Real.cos (2805/512) ≤ (1386698601/2000000000)) ∧ ((-7206016567/10000000000) ≤ Real.sin (2805/512) ∧ Real.sin (2805/512) ≤ (-3603008283/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt171 : ((9831972061/10000000000) ≤ Real.cos (3123/512) ∧ Real.cos (3123/512) ≤ (4915986031/5000000000)) ∧ ((-456366449/2500000000) ≤ Real.sin (3123/512) ∧ Real.sin (3123/512) ≤ (-365093159/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt172 : ((71614741/78125000) ≤ Real.cos (421/1024) ∧ Real.cos (421/1024) ≤ (9166686849/10000000000)) ∧ ((3996479979/10000000000) ≤ Real.sin (421/1024) ∧ Real.sin (421/1024) ≤ (199823999/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt173 : ((2781137399/5000000000) ≤ Real.cos (2009/2048) ∧ Real.cos (2009/2048) ≤ (5562274799/10000000000)) ∧ ((415515039/500000000) ≤ Real.sin (2009/2048) ∧ Real.sin (2009/2048) ≤ (8310300781/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt174 : ((419753969/10000000000) ≤ Real.cos (3131/2048) ∧ Real.cos (3131/2048) ≤ (41975397/1000000000)) ∧ ((4995593223/5000000000) ≤ Real.sin (3131/2048) ∧ Real.sin (3131/2048) ≤ (9991186447/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt175 : ((-1166308223/2500000000) ≤ Real.cos (4211/2048) ∧ Real.cos (4211/2048) ≤ (-4665232891/10000000000)) ∧ ((8845089149/10000000000) ≤ Real.sin (4211/2048) ∧ Real.sin (4211/2048) ≤ (176901783/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp176 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (129/256) 129 256 (199217/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((27:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 27 (by norm_num) (1/2) 128 256 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt178 : ((-335210733/400000000) ≤ Real.cos (1313/512) ∧ Real.cos (1313/512) ≤ (-2095067081/2500000000)) ∧ ((1091258041/2000000000) ≤ Real.sin (1313/512) ∧ Real.sin (1313/512) ≤ (2728145103/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp179 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (129/256) 129 256 (3129591/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((28:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1585299/8388608) :=
  rpow_hi 28 (by norm_num) (1/2) 128 256 (1585299/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt181 : ((-4832239583/5000000000) ≤ Real.cos (3483/1024) ∧ Real.cos (3483/1024) ≤ (-1932895833/2000000000)) ∧ ((-642156643/2500000000) ≤ Real.sin (3483/1024) ∧ Real.sin (3483/1024) ≤ (-2568626571/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt182 : ((-4682314687/5000000000) ≤ Real.cos (1425/512) ∧ Real.cos (1425/512) ≤ (-9364629373/10000000000)) ∧ ((175383271/500000000) ≤ Real.sin (1425/512) ∧ Real.sin (1425/512) ≤ (3507665421/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt183 : ((271266249/312500000) ≤ Real.cos (133/256) ∧ Real.cos (133/256) ≤ (8680519969/10000000000)) ∧ ((496473293/1000000000) ≤ Real.sin (133/256) ∧ Real.sin (133/256) ≤ (4964732931/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt184 : ((-2198610943/2500000000) ≤ Real.cos (3725/1024) ∧ Real.cos (3725/1024) ≤ (-8794443771/10000000000)) ∧ ((-4760016677/10000000000) ≤ Real.sin (3725/1024) ∧ Real.sin (3725/1024) ≤ (-1190004169/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt185 : ((9951894359/10000000000) ≤ Real.cos (12667/2048) ∧ Real.cos (12667/2048) ≤ (248797359/250000000)) ∧ ((-979693147/10000000000) ≤ Real.sin (12667/2048) ∧ Real.sin (12667/2048) ≤ (-489846573/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt186 : ((-932182689/2000000000) ≤ Real.cos (2105/1024) ∧ Real.cos (2105/1024) ≤ (-1165228361/2500000000)) ∧ ((221184151/250000000) ≤ Real.sin (2105/1024) ∧ Real.sin (2105/1024) ≤ (8847366041/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt187 : ((-7110583527/10000000000) ≤ Real.cos (8031/2048) ∧ Real.cos (8031/2048) ≤ (-3555291763/5000000000)) ∧ ((-281253201/400000000) ≤ Real.sin (8031/2048) ∧ Real.sin (8031/2048) ≤ (-878916253/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt188 : ((1885615893/2500000000) ≤ Real.cos (11401/2048) ∧ Real.cos (11401/2048) ≤ (7542463573/10000000000)) ∧ ((-1313183053/2000000000) ≤ Real.sin (11401/2048) ∧ Real.sin (11401/2048) ≤ (-51296213/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt189 : ((7276823543/10000000000) ≤ Real.cos (387/512) ∧ Real.cos (387/512) ≤ (909602943/1250000000)) ∧ ((3429571369/5000000000) ≤ Real.sin (387/512) ∧ Real.sin (387/512) ≤ (6859142739/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt190 : ((-2469659591/5000000000) ≤ Real.cos (4275/2048) ∧ Real.cos (4275/2048) ≤ (-4939319181/10000000000)) ∧ ((8695005809/10000000000) ≤ Real.sin (4275/2048) ∧ Real.sin (4275/2048) ≤ (869500581/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt191 : ((-986966283/1000000000) ≤ Real.cos (6765/2048) ∧ Real.cos (6765/2048) ≤ (-9869662829/10000000000)) ∧ ((-804635887/5000000000) ≤ Real.sin (6765/2048) ∧ Real.sin (6765/2048) ≤ (-1609271773/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt192 : ((-717281231/2500000000) ≤ Real.cos (9055/2048) ∧ Real.cos (9055/2048) ≤ (-2869124923/10000000000)) ∧ ((-4789783977/5000000000) ≤ Real.sin (9055/2048) ∧ Real.sin (9055/2048) ≤ (-9579567953/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt193 : ((3388544019/5000000000) ≤ Real.cos (1397/256) ∧ Real.cos (1397/256) ≤ (6777088039/10000000000)) ∧ ((-1470660773/2000000000) ≤ Real.sin (1397/256) ∧ Real.sin (1397/256) ≤ (-919162983/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt194 : ((9905349693/10000000000) ≤ Real.cos (141/1024) ∧ Real.cos (141/1024) ≤ (4952674847/5000000000)) ∧ ((343151519/2500000000) ≤ Real.sin (141/1024) ∧ Real.sin (141/1024) ≤ (1372606077/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt195 : ((2533038071/5000000000) ≤ Real.cos (2129/2048) ∧ Real.cos (2129/2048) ≤ (5066076143/10000000000)) ∧ ((4310883683/5000000000) ≤ Real.sin (2129/2048) ∧ Real.sin (2129/2048) ≤ (8621767367/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt196 : ((-606823/1953125) ≤ Real.cos (483/256) ∧ Real.cos (483/256) ≤ (-3106933759/10000000000)) ∧ ((380204077/400000000) ≤ Real.sin (483/256) ∧ Real.sin (483/256) ≤ (4752550963/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt197 : ((-89758581/100000000) ≤ Real.cos (5499/2048) ∧ Real.cos (5499/2048) ≤ (-8975858099/10000000000)) ∧ ((4408397823/10000000000) ≤ Real.sin (5499/2048) ∧ Real.sin (5499/2048) ≤ (4305076/9765625)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt198 : ((-955679523/1000000000) ≤ Real.cos (3523/1024) ∧ Real.cos (3523/1024) ≤ (-9556795229/10000000000)) ∧ ((-368011229/1250000000) ≤ Real.sin (3523/1024) ∧ Real.sin (3523/1024) ≤ (-2944089831/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt199 : ((-5270813323/10000000000) ≤ Real.cos (4257/1024) ∧ Real.cos (4257/1024) ≤ (-2635406661/5000000000)) ∧ ((-8498148441/10000000000) ≤ Real.sin (4257/1024) ∧ Real.sin (4257/1024) ≤ (-212453711/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt200 : ((630706351/5000000000) ≤ Real.cos (4955/1024) ∧ Real.cos (4955/1024) ≤ (1261412703/10000000000)) ∧ ((-4960061441/5000000000) ≤ Real.sin (4955/1024) ∧ Real.sin (4955/1024) ≤ (-9920122881/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt201 : ((1751754257/2500000000) ≤ Real.cos (11241/2048) ∧ Real.cos (11241/2048) ≤ (7007017029/10000000000)) ∧ ((-17836359/25000000) ≤ Real.sin (11241/2048) ∧ Real.sin (11241/2048) ≤ (-7134543599/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt202 : ((4925086507/5000000000) ≤ Real.cos (12513/2048) ∧ Real.cos (12513/2048) ≤ (1970034603/2000000000)) ∧ ((-1724555477/10000000000) ≤ Real.sin (12513/2048) ∧ Real.sin (12513/2048) ≤ (-431138869/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt203 : ((4562613067/5000000000) ≤ Real.cos (863/2048) ∧ Real.cos (863/2048) ≤ (1825045227/2000000000)) ∧ ((4090262581/10000000000) ≤ Real.sin (863/2048) ∧ Real.sin (863/2048) ≤ (2045131291/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt204 : ((5472684781/10000000000) ≤ Real.cos (2031/2048) ∧ Real.cos (2031/2048) ≤ (2736342391/5000000000)) ∧ ((8369571153/10000000000) ≤ Real.sin (2031/2048) ∧ Real.sin (2031/2048) ≤ (4184785577/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt205 : ((312404617/10000000000) ≤ Real.cos (3153/2048) ∧ Real.cos (3153/2048) ≤ (156202309/5000000000)) ∧ ((78086867/78125000) ≤ Real.sin (3153/2048) ∧ Real.sin (3153/2048) ≤ (9995118977/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt206 : ((-2379988751/5000000000) ≤ Real.cos (4233/2048) ∧ Real.cos (4233/2048) ≤ (-4759977501/10000000000)) ∧ ((4397232487/5000000000) ≤ Real.sin (4233/2048) ∧ Real.sin (4233/2048) ≤ (351778599/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt207 : ((-527399761/625000000) ≤ Real.cos (2637/1024) ∧ Real.cos (2637/1024) ≤ (-337535847/400000000)) ∧ ((670744339/1250000000) ≤ Real.sin (2637/1024) ∧ Real.sin (2637/1024) ≤ (5365954713/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp208 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 27 (by norm_num) (65/128) 130 256 (3146699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (((27:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3187477/16777216) :=
  rpow_hi 27 (by norm_num) (129/256) 129 256 (3187477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 28 (by norm_num) (65/128) 130 256 (3089119/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((28:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (782399/4194304) :=
  rpow_hi 28 (by norm_num) (129/256) 129 256 (782399/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (131/256) 131 256 (2941827/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 130 256 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (131/256) 131 256 (4781211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 130 256 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (131/256) 131 256 (2063357/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 130 256 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (131/256) 131 256 (1840703/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 130 256 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (131/256) 131 256 (6706951/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 130 256 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (131/256) 131 256 (6198223/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 130 256 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (131/256) 131 256 (5788841/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 130 256 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (131/256) 131 256 (1362561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 130 256 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (131/256) 131 256 (5164175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 130 256 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (131/256) 131 256 (4918351/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 130 256 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp232 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (131/256) 131 256 (4704163/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp233 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 130 256 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp234 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (131/256) 131 256 (282211/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp235 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 130 256 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp236 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (131/256) 131 256 (1086837/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp237 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 130 256 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp238 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (131/256) 131 256 (4196543/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp239 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 130 256 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp240 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (131/256) 131 256 (4060213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp241 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 130 256 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp242 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (131/256) 131 256 (984047/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp243 : (((17:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1989999/8388608) :=
  rpow_hi 17 (by norm_num) (65/128) 130 256 (1989999/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp244 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (131/256) 131 256 (1911363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp245 : (((18:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (483267/2097152) :=
  rpow_hi 18 (by norm_num) (65/128) 130 256 (483267/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp246 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (131/256) 131 256 (3718411/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp247 : (((19:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3761431/16777216) :=
  rpow_hi 19 (by norm_num) (65/128) 130 256 (3761431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp248 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (131/256) 131 256 (3622081/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp249 : (((20:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3664721/16777216) :=
  rpow_hi 20 (by norm_num) (65/128) 130 256 (3664721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp250 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (131/256) 131 256 (3532769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp251 : (((21:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1787519/8388608) :=
  rpow_hi 21 (by norm_num) (65/128) 130 256 (1787519/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp252 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (131/256) 131 256 (3449663/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp253 : (((22:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1745787/8388608) :=
  rpow_hi 22 (by norm_num) (65/128) 130 256 (1745787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp254 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (131/256) 131 256 (210755/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp255 : (((23:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3413641/16777216) :=
  rpow_hi 23 (by norm_num) (65/128) 130 256 (3413641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp256 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (131/256) 131 256 (3299435/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp257 : (((24:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (208791/1048576) :=
  rpow_hi 24 (by norm_num) (65/128) 130 256 (208791/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp258 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (131/256) 131 256 (3231227/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp259 : (((25:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3272117/16777216) :=
  rpow_hi 25 (by norm_num) (65/128) 130 256 (3272117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp260 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (131/256) 131 256 (3167023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp261 : (((26:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (400949/2097152) :=
  rpow_hi 26 (by norm_num) (65/128) 130 256 (400949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp262 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 132 256 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp263 : (((2:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (11767313/16777216) :=
  rpow_hi 2 (by norm_num) (131/256) 131 256 (11767313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp264 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 132 256 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp265 : (((3:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (9562427/16777216) :=
  rpow_hi 3 (by norm_num) (131/256) 131 256 (9562427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp266 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 132 256 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp267 : (((4:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (8253433/16777216) :=
  rpow_hi 4 (by norm_num) (131/256) 131 256 (8253433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp268 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 132 256 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp269 : (((5:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (7362817/16777216) :=
  rpow_hi 5 (by norm_num) (131/256) 131 256 (7362817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp270 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 132 256 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp271 : (((6:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1676739/4194304) :=
  rpow_hi 6 (by norm_num) (131/256) 131 256 (1676739/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp272 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 132 256 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp273 : (((7:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1549557/4194304) :=
  rpow_hi 7 (by norm_num) (131/256) 131 256 (1549557/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp274 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 132 256 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp275 : (((8:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2894423/8388608) :=
  rpow_hi 8 (by norm_num) (131/256) 131 256 (2894423/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp276 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 132 256 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp277 : (((9:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (5450249/16777216) :=
  rpow_hi 9 (by norm_num) (131/256) 131 256 (5450249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp278 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 132 256 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp279 : (((10:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1291045/4194304) :=
  rpow_hi 10 (by norm_num) (131/256) 131 256 (1291045/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp280 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 132 256 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp281 : (((11:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1229589/4194304) :=
  rpow_hi 11 (by norm_num) (131/256) 131 256 (1229589/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp282 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 132 256 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp283 : (((12:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (588021/2097152) :=
  rpow_hi 12 (by norm_num) (131/256) 131 256 (588021/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp284 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 132 256 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp285 : (((13:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4515381/16777216) :=
  rpow_hi 13 (by norm_num) (131/256) 131 256 (4515381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp286 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 132 256 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp287 : (((14:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4347353/16777216) :=
  rpow_hi 14 (by norm_num) (131/256) 131 256 (4347353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp288 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 132 256 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp289 : (((15:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1049137/4194304) :=
  rpow_hi 15 (by norm_num) (131/256) 131 256 (1049137/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp290 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 132 256 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp291 : (((16:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2030109/8388608) :=
  rpow_hi 16 (by norm_num) (131/256) 131 256 (2030109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp292 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 132 256 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp293 : (((17:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3936193/16777216) :=
  rpow_hi 17 (by norm_num) (131/256) 131 256 (3936193/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp294 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (33/64) 132 256 (118119/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp295 : (((18:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3822731/16777216) :=
  rpow_hi 18 (by norm_num) (131/256) 131 256 (3822731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp296 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (33/64) 132 256 (229743/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp297 : (((19:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (232401/1048576) :=
  rpow_hi 19 (by norm_num) (131/256) 131 256 (232401/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp298 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (33/64) 132 256 (1789971/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp299 : (((20:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1811043/8388608) :=
  rpow_hi 20 (by norm_num) (131/256) 131 256 (1811043/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp300 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (33/64) 132 256 (3491003/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp301 : (((21:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1766387/8388608) :=
  rpow_hi 21 (by norm_num) (131/256) 131 256 (1766387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp302 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (33/64) 132 256 (3408261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp303 : (((22:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (862417/4194304) :=
  rpow_hi 22 (by norm_num) (131/256) 131 256 (862417/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp304 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 23 (by norm_num) (33/64) 132 256 (3331031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp305 : (((23:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3372085/16777216) :=
  rpow_hi 23 (by norm_num) (131/256) 131 256 (3372085/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp306 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 24 (by norm_num) (33/64) 132 256 (407341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp307 : (((24:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (206215/1048576) :=
  rpow_hi 24 (by norm_num) (131/256) 131 256 (206215/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp308 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 25 (by norm_num) (33/64) 132 256 (3190853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp309 : (((25:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (6311/32768) :=
  rpow_hi 25 (by norm_num) (131/256) 131 256 (6311/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (114391/8192) ≤ t) (h4 : t ≤ (57209/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114391/8192) ≤ t ∧ t ≤ (57209/4096) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (39644899565663085237/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19827128526352376153/2048000000000000000) := imul_nn (39644899565663085237/4096000000000000000) (19827128526352376153/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (445087/131072) (445409/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6957/2048) (161/131072) (by norm_num) hx2
  have hc2r : (-1209847081/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9672563489/10000000000) := cos_encl2 _ (6957/2048) (isub (-1209847081/1250000000) (-9672563489/10000000000) (imul_py (-9675673719/10000000000) (-4837833209/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-3102929/10000000000) (3102929/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-634503999/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2514244199/10000000000) := sin_encl2 _ (6957/2048) (iadd (-634503999/2500000000) (-2514244199/10000000000) (imul_py (-2526131051/10000000000) (-315766143/1250000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-2376989/2000000000) (2376989/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1209847081/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9672563489/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-634503999/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2514244199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1368786043/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1705260011/2500000000) := imul_px (-1368786043/2000000000) (-1705260011/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-358929749/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1773031563/10000000000) := imul_px (-358929749/2000000000) (-1773031563/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (631213957/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (794739989/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-358929749/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1773031563/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (62835679156463579299/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62850510422464763791/4096000000000000000) := imul_nn (62835679156463579299/4096000000000000000) (62850510422464763791/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2909137/1048576) (2913327/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2843/1024) (2095/1048576) (by norm_num) hx3
  have hc3r : (-9347568443/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9333278063/10000000000) := cos_encl2 _ (2843/1024) (isub (-9347568443/10000000000) (-9333278063/10000000000) (imul_py (-373617303/400000000) (-9340413931/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-1783967/2500000000) (1783967/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3552930161/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3590260683/10000000000) := sin_encl2 _ (2843/1024) (iadd (3552930161/10000000000) (3590260683/10000000000) (imul_nn (3571591857/10000000000) (3571598987/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-291589/156250000) (291589/156250000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9347568443/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9333278063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3552930161/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3590260683/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1349205683/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5365493789/10000000000) := imul_px (-1349205683/2500000000) (-5365493789/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2042500457/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2072838577/10000000000) := imul_nn (2042500457/10000000000) (2072838577/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2240752947/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-2186533833/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3872683/156250000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (149903507/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (79289799131379362289/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3965425705267935151/204800000000000000) := imul_nn (79289799131379362289/4096000000000000000) (3965425705267935151/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (266497/524288) (269055/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (523/1024) (1279/524288) (by norm_num) hx4
  have hc4r : (4355934323/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (218393609/250000000) := cos_encl2 _ (523/1024) (isub (4355934323/5000000000) (218393609/250000000) (imul_nn (8723793523/10000000000) (8723819483/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-11924877/10000000000) (11924877/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4866952229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2454765137/5000000000) := sin_encl2 _ (523/1024) (iadd (4866952229/10000000000) (2454765137/5000000000) (imul_nn (2444116989/5000000000) (195529941/400000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-21281749/10000000000) (21281749/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4355934323/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (218393609/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4866952229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2454765137/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2166204187/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2183936611/5000000000) := imul_nn (2166204187/5000000000) (2183936611/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1210166581/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2454765723/10000000000) := imul_nn (1210166581/5000000000) (2454765723/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2091655427/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2181339389/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1334092437/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2754572737/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (184105212241142406297/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9207433353249334291/409600000000000000) := imul_nn (184105212241142406297/8192000000000000000) (9207433353249334291/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3800273/1048576) (3805999/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1857/512) (2863/1048576) (by norm_num) hx5
  have hc5r : (-8857806287/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-220807437/250000000) := cos_encl2 _ (1857/512) (isub (-8857806287/10000000000) (-220807437/250000000) (imul_py (-8845068369/10000000000) (-4422517699/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-6368959/5000000000) (6368959/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2344711299/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-928220919/2000000000) := sin_encl2 _ (1857/512) (iadd (-2344711299/5000000000) (-928220919/2000000000) (imul_py (-1166318073/2500000000) (-4665254901/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-12075153/5000000000) (12075153/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8857806287/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-220807437/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2344711299/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-928220919/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-792266587/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-245322959/625000000) := imul_px (-792266587/2000000000) (-245322959/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-419434871/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2062556457/10000000000) := imul_px (-419434871/2000000000) (-2062556457/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-467419377/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-348765591/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (571010519/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17300407/250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (204961157444359598311/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20500953495023742901/819200000000000000) := imul_nn (204961157444359598311/8192000000000000000) (20500953495023742901/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6469375/1048576) (6476033/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6321/1024) (3329/1048576) (by norm_num) hx6
  have hc6r : (9935648203/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (49713449/50000000) := cos_encl2 _ (6321/1024) (isub (9935648203/10000000000) (49713449/50000000) (imul_nn (2484785989/2500000000) (9939194047/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-3495753/10000000000) (3495753/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-283163749/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1069539899/10000000000) := sin_encl2 _ (6321/1024) (iadd (-283163749/2500000000) (-1069539899/10000000000) (imul_py (-1101100223/10000000000) (-68818417/625000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-31554773/10000000000) (31554773/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9935648203/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (49713449/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-283163749/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1069539899/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (4027919263/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (4059087447/10000000000) := imul_nn (4027919263/10000000000) (4059087447/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-231202309/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-10839807/250000000) := imul_px (-231202309/5000000000) (-10839807/250000000) hp6 hs6 (by norm_num)
  have hS6 : (431648351/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (578814873/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (108605901/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (32303/1250000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (222594607860479468189/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27830893429339093659/1024000000000000000) := imul_nn (222594607860479468189/8192000000000000000) (27830893429339093659/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (534535/262144) (536313/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4183/2048) (889/262144) (by norm_num) hx7
  have hc7r : (-4574081243/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4513636027/10000000000) := cos_encl2 _ (4183/2048) (isub (-4574081243/10000000000) (-4513636027/10000000000) (imul_py (-45438717/100000000) (-454384557/1000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-30209543/10000000000) (30209543/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (889258229/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115431559/1250000000) := sin_encl2 _ (4183/2048) (iadd (889258229/1000000000) (1115431559/1250000000) (imul_nn (1113498971/1250000000) (4454021497/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-7704739/5000000000) (7704739/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4574081243/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4513636027/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (889258229/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1115431559/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-86442043/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-846537451/5000000000) := imul_px (-86442043/500000000) (-846537451/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (26685019/80000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1686374643/5000000000) := imul_nn (26685019/80000000) (1686374643/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (85880179/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (62218459/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (861058319/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1815586643/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (237869397394191164291/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118962771158012710943/4096000000000000000) := imul_nn (237869397394191164291/8192000000000000000) (118962771158012710943/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2046845/524288) (2050691/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8003/2048) (1923/524288) (by norm_num) hx8
  have hc8r : (-3615739109/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7180568213/10000000000) := cos_encl2 _ (8003/2048) (isub (-3615739109/5000000000) (-7180568213/10000000000) (imul_py (-1801511863/2500000000) (-7205998979/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-12715383/5000000000) (12715383/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3479945737/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6906983699/10000000000) := sin_encl2 _ (8003/2048) (iadd (-3479945737/5000000000) (-6906983699/10000000000) (imul_py (-3466730453/5000000000) (-6933414267/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-3303821/1250000000) (3303821/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3615739109/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7180568213/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3479945737/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6906983699/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2556714677/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1259087673/5000000000) := imul_px (-2556714677/10000000000) (-1259087673/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-153793389/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2422231159/10000000000) := imul_px (-153793389/625000000) (-2422231159/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1063656891/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-473997689/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (245884763/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1208942127/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (62835679156490118011/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125701020844878783199/4096000000000000000) := imul_nn (62835679156490118011/2048000000000000000) (125701020844878783199/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2909013/524288) (2912939/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11371/2048) (1963/524288) (by norm_num) hx9
  have hc9r : (7420430591/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3735236019/5000000000) := cos_encl2 _ (11371/2048) (isub (7420430591/10000000000) (3735236019/5000000000) (imul_nn (372271261/500000000) (7445477409/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-24994629/10000000000) (24994629/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6703568987/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-415485537/625000000) := sin_encl2 _ (11371/2048) (iadd (-6703568987/10000000000) (-415485537/625000000) (imul_py (-3337846093/5000000000) (-6675645393/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-27876801/10000000000) (27876801/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7420430591/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3735236019/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6703568987/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-415485537/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2452336921/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1245079267/5000000000) := imul_nn (2452336921/10000000000) (1245079267/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1117262031/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-439396829/2000000000) := imul_px (-1117262031/5000000000) (-439396829/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (325023139/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (297083889/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-125098501/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-494021009/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (26339501137257484601/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65864295292573704021/2048000000000000000) := imul_nn (26339501137257484601/819200000000000000) (65864295292573704021/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (772571/1048576) (780837/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1517/2048) (4133/1048576) (by norm_num) hx10
  have hc10r : (7353155221/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1851602301/2500000000) := cos_encl2 _ (1517/2048) (isub (7353155221/10000000000) (1851602301/2500000000) (imul_nn (7379753549/10000000000) (1844952719/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-3324791/1250000000) (3324791/1250000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3359536867/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1355460347/2000000000) := sin_encl2 _ (1517/2048) (iadd (3359536867/5000000000) (1355460347/2000000000) (imul_nn (1687040381/2500000000) (1349642789/2000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-2908779/1000000000) (2908779/1000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7353155221/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1851602301/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3359536867/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1355460347/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2304450141/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (93684533/400000000) := imul_nn (2304450141/10000000000) (93684533/400000000) hp10 hc10 (by norm_num)
  have hi10 : (1052865739/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2143171983/10000000000) := imul_nn (1052865739/5000000000) (2143171983/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (513569/1953125) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2936281103/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (213686617/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (231025993/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (137148819075285636347/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137181190661573036967/4096000000000000000) := imul_nn (137148819075285636347/4096000000000000000) (137181190661573036967/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2168107/1048576) (2176725/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4243/2048) (4309/1048576) (by norm_num) hx11
  have hc11r : (-4838906193/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1191694469/2500000000) := cos_encl2 _ (4243/2048) (isub (-4838906193/10000000000) (-1191694469/2500000000) (imul_py (-600357789/1250000000) (-4802821757/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-36043881/10000000000) (36043881/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8751307291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (175817099/200000000) := sin_encl2 _ (4243/2048) (iadd (8751307291/10000000000) (175817099/200000000) (imul_nn (877104409/1000000000) (8771118151/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-19736799/10000000000) (19736799/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4838906193/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1191694469/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8751307291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (175817099/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1458985703/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-11123731/78125000) := imul_px (-1458985703/10000000000) (-11123731/78125000) hp11 hc11 (by norm_num)
  have hi11 : (522803471/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (165658973/625000000) := imul_nn (522803471/2000000000) (165658973/625000000) hp11 hs11 (by norm_num)
  have hS11 : (1170487577/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (302488707/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3468763823/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3805673533/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (284250956575791923633/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142159024527772779637/4096000000000000000) := imul_nn (284250956575791923633/8192000000000000000) (142159024527772779637/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3441813/1048576) (3450731/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6731/2048) (4459/1048576) (by norm_num) hx12
  have hc12r : (-9901163603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9888782851/10000000000) := cos_encl2 _ (6731/2048) (isub (-9901163603/10000000000) (-9888782851/10000000000) (imul_py (-9895017961/10000000000) (-9894928493/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-3072821/5000000000) (3072821/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1487283623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1403114737/10000000000) := sin_encl2 _ (6731/2048) (iadd (-1487283623/10000000000) (-1403114737/10000000000) (imul_py (-722602857/5000000000) (-722596323/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-42077909/10000000000) (42077909/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9901163603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9888782851/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1487283623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1403114737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-571644291/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2827069187/10000000000) := imul_px (-571644291/2000000000) (-2827069187/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-429342059/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-200565757/5000000000) := imul_px (-429342059/10000000000) (-200565757/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-843866939/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-328656413/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (759855441/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3404542019/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (293407121949275380209/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14673818779106815787/409600000000000000) := imul_nn (293407121949275380209/8192000000000000000) (14673818779106815787/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4614121/1048576) (4623383/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9021/2048) (4631/1048576) (by norm_num) hx13
  have hc13r : (-3069849691/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2985636863/10000000000) := cos_encl2 _ (9021/2048) (isub (-3069849691/10000000000) (-2985636863/10000000000) (imul_py (-1513879021/5000000000) (-23654129/78125000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-42091649/10000000000) (42091649/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2385997521/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4758576577/5000000000) := sin_encl2 _ (9021/2048) (iadd (-2385997521/2500000000) (-4758576577/5000000000) (imul_py (-4765309047/5000000000) (-1191315643/1250000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-1337199/1000000000) (1337199/1000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3069849691/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2985636863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2385997521/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4758576577/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-85142357/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-163962189/2000000000) := imul_px (-85142357/1000000000) (-163962189/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2647028007/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2613267013/10000000000) := imul_px (-2647028007/10000000000) (-2613267013/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-317394681/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2134436597/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (392393757/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (395637503/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (3773555087398895989/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18872228846251304971/512000000000000000) := imul_nn (3773555087398895989/102400000000000000) (18872228846251304971/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5699015/1048576) (5708345/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2785/512) (4665/1048576) (by norm_num) hx14
  have hc14r : (3306742833/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3340014677/5000000000) := cos_encl2 _ (2785/512) (isub (3306742833/5000000000) (3340014677/5000000000) (imul_nn (332336231/500000000) (1038561/1562500) pt36.1 hd14.1 (by norm_num)) (imul_nx (-16619477/5000000000) (16619477/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3750430527/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3720822713/5000000000) := sin_encl2 _ (2785/512) (iadd (-3750430527/5000000000) (-3720822713/5000000000) (imul_py (-747129021/1000000000) (-747121627/1000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-7392711/2500000000) (7392711/2500000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3306742833/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3340014677/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3750430527/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3720822713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1749399947/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (111582119/625000000) := imul_nn (1749399947/10000000000) (111582119/625000000) hp14 hc14 (by norm_num)
  have hi14 : (-2004690521/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-246058107/1250000000) := imul_px (-2004690521/10000000000) (-246058107/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-789757501/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-349122693/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-403074191/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-23543797/200000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (309776570554175490961/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605175171698857331/16000000000000000) := imul_nn (309776570554175490961/8192000000000000000) (605175171698857331/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (30253/262144) (32723/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (123/1024) (1235/262144) (by norm_num) hx15
  have hc15r : (9922190521/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2483397827/2500000000) := cos_encl2 _ (123/1024) (isub (9922190521/10000000000) (2483397827/2500000000) (imul_nn (4963917913/5000000000) (9927946003/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-1129061/2000000000) (1129061/2000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1799219/15625000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1245057567/10000000000) := sin_encl2 _ (123/1024) (iadd (1799219/15625000) (1245057567/10000000000) (imul_nn (599136107/5000000000) (1198285513/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-23386027/5000000000) (23386027/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9922190521/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2483397827/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1799219/15625000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1245057567/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1267469741/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2564843701/10000000000) := imul_nn (1267469741/5000000000) (2564843701/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (147093689/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (40184083/1250000000) := imul_nn (147093689/5000000000) (40184083/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (1745181981/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (138482563/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-659054693/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-427858593/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (158579598262811687611/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39654257052666708321/1024000000000000000) := imul_nn (158579598262811687611/4096000000000000000) (39654257052666708321/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (8325/8192) (8403/8192) hx16r (by norm_num)
  have hd16 := dtrig _ (2091/2048) (39/8192) (by norm_num) hx16
  have hc16r : (5184518443/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1316440147/2500000000) := cos_encl2 _ (2091/2048) (isub (5184518443/10000000000) (1316440147/2500000000) (imul_nn (1306277477/2500000000) (5225169123/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-8118293/2000000000) (8118293/2000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8501316899/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8551164891/10000000000) := sin_encl2 _ (2091/2048) (iadd (8501316899/10000000000) (8551164891/10000000000) (imul_nn (8526192583/10000000000) (8526289207/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-6218921/2500000000) (6218921/2500000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5184518443/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1316440147/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8501316899/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8551164891/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1282167097/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (52657631/400000000) := imul_nn (1282167097/10000000000) (52657631/400000000) hp16 hc16 (by norm_num)
  have hi16 : (1051217093/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2137792243/10000000000) := imul_nn (1051217093/5000000000) (2137792243/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1513674539/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3532161783/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (490203/6250000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1282075057/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (81023526909956769229/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162085302200163263199/4096000000000000000) := imul_nn (81023526909956769229/2048000000000000000) (162085302200163263199/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (976669/524288) (981731/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3825/2048) (2531/524288) (by norm_num) hx17
  have hc17r : (-118861567/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-287917877/1000000000) := cos_encl2 _ (3825/2048) (isub (-118861567/400000000) (-287917877/1000000000) (imul_py (-2925376017/10000000000) (-365667741/1250000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-23081579/5000000000) (23081579/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4774153263/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1197082807/1250000000) := sin_encl2 _ (3825/2048) (iadd (4774153263/5000000000) (1197082807/1250000000) (imul_nn (9562428777/10000000000) (1912508041/2000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-14122251/10000000000) (14122251/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-118861567/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-287917877/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4774153263/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1197082807/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-360352271/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-690617319/10000000000) := imul_px (-360352271/5000000000) (-690617319/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (572578709/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2322683203/10000000000) := imul_nn (572578709/2500000000) (2322683203/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (288330567/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (177596529/625000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (768659909/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (180237913/500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (41329064469674071073/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8267763894876645277/204800000000000000) := imul_nn (41329064469674071073/1024000000000000000) (8267763894876645277/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (43601/16384) (43759/16384) hx18r (by norm_num)
  have hd18 := dtrig _ (1365/512) (79/16384) (by norm_num) hx18
  have hc18r : (-557022709/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8868106833/10000000000) := cos_encl2 _ (1365/512) (isub (-557022709/625000000) (-8868106833/10000000000) (imul_py (-8890286763/10000000000) (-4445091707/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-22076581/10000000000) (22076581/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (2267797487/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (577672771/1250000000) := sin_encl2 _ (1365/512) (iadd (2267797487/5000000000) (577672771/1250000000) (imul_nn (2289230979/5000000000) (286157199/625000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-5358373/1250000000) (5358373/1250000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-557022709/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8868106833/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (2267797487/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (577672771/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-210066539/1000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2066764527/10000000000) := imul_px (-210066539/1000000000) (-2066764527/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1057047121/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (17019857/156250000) := imul_nn (1057047121/10000000000) (17019857/156250000) hp18 hs18 (by norm_num)
  have hS18 : (102989573/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (774779937/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4131686757/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1173507277/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (336817319265720596109/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21056051194898015653/512000000000000000) := imul_nn (336817319265720596109/8192000000000000000) (21056051194898015653/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1790863/524288) (1796209/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3503/1024) (2673/524288) (by norm_num) hx19
  have hc19r : (-4813263057/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4799145051/5000000000) := cos_encl2 _ (3503/1024) (isub (-4813263057/5000000000) (-4799145051/5000000000) (imul_py (-9612470573/10000000000) (-9612345643/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-14055541/10000000000) (14055541/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2805891691/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-676960129/2500000000) := sin_encl2 _ (3503/1024) (iadd (-2805891691/10000000000) (-676960129/2500000000) (imul_py (-2756884019/10000000000) (-689212047/2500000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-6125959/1250000000) (6125959/1250000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4813263057/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4799145051/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2805891691/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-676960129/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2208478091/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-272101971/1250000000) := imul_px (-2208478091/10000000000) (-272101971/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-12874323/200000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-614116667/10000000000) := imul_px (-12874323/200000000) (-614116667/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-400499789/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1402035831/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3487970607/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4079912441/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (342684810504006828159/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171382847637801530383/4096000000000000000) := imul_nn (342684810504006828159/8192000000000000000) (171382847637801530383/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4333267/1048576) (4344109/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4237/1024) (5421/1048576) (by norm_num) hx20
  have hc20r : (-2739585343/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-337019409/625000000) := cos_encl2 _ (4237/1024) (isub (-2739585343/5000000000) (-337019409/625000000) (imul_py (-5435776937/10000000000) (-5435704293/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-43393749/10000000000) (43393749/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1052711353/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8365374149/10000000000) := sin_encl2 _ (4237/1024) (iadd (-1052711353/1250000000) (-8365374149/10000000000) (imul_py (-2098397143/2500000000) (-8393476401/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-7025563/2500000000) (7025563/2500000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2739585343/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-337019409/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1052711353/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8365374149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-612590307/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-595864499/5000000000) := imul_px (-612590307/5000000000) (-595864499/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-37662971/200000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-115549481/625000000) := imul_px (-37662971/200000000) (-115549481/625000000) hp20 hs20 (by norm_num)
  have hS20 : (-3227679559/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2593764829/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1604822057/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (446224149/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (348265966173512324071/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1088588025873566393/25600000000000000) := imul_nn (348265966173512324071/8192000000000000000) (1088588025873566393/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5047655/1048576) (5058201/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9869/2048) (5273/1048576) (by norm_num) hx21
  have hc21r : (1012561003/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (139072443/1250000000) := cos_encl2 _ (9869/2048) (isub (1012561003/10000000000) (139072443/1250000000) (imul_nn (212512711/2000000000) (33205531/312500000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-6250319/1250000000) (6250319/1250000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-497436483/500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4968958559/5000000000) := sin_encl2 _ (9869/2048) (iadd (-497436483/500000000) (-4968958559/5000000000) (imul_py (-2485846563/2500000000) (-4971630263/5000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-333963/625000000) (333963/625000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1012561003/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (139072443/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-497436483/500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4968958559/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (4366931/200000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (48556983/2000000000) := imul_nn (4366931/200000000) (48556983/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2170992173/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2142991799/10000000000) := imul_px (-2170992173/10000000000) (-2142991799/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-3009333009/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1175489957/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-141542529/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (44064473/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (353587437282003254843/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176835447714227216517/4096000000000000000) := imul_nn (353587437282003254843/8192000000000000000) (176835447714227216517/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5728803/1048576) (5739997/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (175/32) (5597/1048576) (by norm_num) hx22
  have hc22r : (6823871249/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6901615497/10000000000) := cos_encl2 _ (175/32) (isub (6823871249/10000000000) (6901615497/10000000000) (imul_nn (686269449/1000000000) (107231129/156250000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-38823241/10000000000) (38823241/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-228437919/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7236646531/10000000000) := sin_encl2 _ (175/32) (iadd (-228437919/312500000) (-7236646531/10000000000) (imul_py (-7273381777/10000000000) (-3636639081/5000000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-36631631/10000000000) (36631631/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6823871249/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6901615497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-228437919/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7236646531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (359348133/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1471430409/10000000000) := imul_nn (359348133/2500000000) (1471430409/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-779250599/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1524340261/10000000000) := imul_px (-779250599/5000000000) (-1524340261/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1571940477/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-175909901/2000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1062335657/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-287242263/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (179336159427121706273/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179378488599142058823/4096000000000000000) := imul_nn (179336159427121706273/4096000000000000000) (179378488599142058823/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1594917/262144) (1597659/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12471/2048) (1371/262144) (by norm_num) hx23
  have hc23r : (9802529311/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9822811207/10000000000) := cos_encl2 _ (12471/2048) (isub (9802529311/10000000000) (9822811207/10000000000) (imul_nn (4906301579/5000000000) (122659217/125000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-10073847/10000000000) (10073847/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1977504309/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1874837713/10000000000) := sin_encl2 _ (12471/2048) (iadd (-1977504309/10000000000) (-1874837713/10000000000) (imul_py (-1926184183/10000000000) (-1926157839/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-25660063/5000000000) (25660063/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9802529311/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9822811207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1977504309/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1874837713/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (504771321/2500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (2048199267/10000000000) := imul_nn (504771321/2500000000) (2048199267/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-12885577/312500000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-193085739/5000000000) := imul_px (-12885577/312500000) (-193085739/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (447144807/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (584324881/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1268504889/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1822382793/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (363540755707223791391/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181813281580426959187/4096000000000000000) := imul_nn (363540755707223791391/8192000000000000000) (181813281580426959187/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (414251/1048576) (425429/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (205/512) (5589/1048576) (by norm_num) hx24
  have hc24r : (2297045437/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (461493179/500000000) := cos_encl2 _ (205/512) (isub (2297045437/2500000000) (461493179/500000000) (imul_nn (1151119657/1250000000) (1151136009/1250000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-5193877/2500000000) (5193877/2500000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1924320211/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3946866251/10000000000) := sin_encl2 _ (205/512) (iadd (1924320211/5000000000) (3946866251/10000000000) (imul_nn (974431413/2500000000) (3897781021/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-4908523/1000000000) (4908523/1000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (2297045437/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (461493179/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1924320211/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (3946866251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1852389059/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1884039183/10000000000) := imul_nn (1852389059/10000000000) (1884039183/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (77590753/1000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (125883/1562500) := imul_nn (77590753/1000000000) (125883/1562500) hp24 hs24 (by norm_num)
  have hS24 : (1149766933/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (610537789/2000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-220137781/1250000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-1016731593/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (46026303060298785137/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (184148667064936284691/4096000000000000000) := imul_nn (46026303060298785137/1024000000000000000) (184148667064936284691/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (253037/262144) (255891/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (497/512) (1427/262144) (by norm_num) hx25
  have hc25r : (700273173/1250000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (284605941/500000000) := cos_encl2 _ (497/512) (isub (700273173/1250000000) (284605941/500000000) (imul_nn (2823555133/5000000000) (2823596969/5000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-22462441/5000000000) (22462441/5000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8221966667/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (828357077/1000000000) := sin_encl2 _ (497/512) (iadd (8221966667/10000000000) (828357077/1000000000) (imul_nn (412635379/500000000) (8252829857/10000000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-30740913/10000000000) (30740913/10000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (700273173/1250000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (284605941/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8221966667/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (828357077/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (553218117/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (569212357/5000000000) := imul_nn (553218117/5000000000) (569212357/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (1623845199/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1656715537/10000000000) := imul_nn (1623845199/10000000000) (1656715537/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (34059701/100000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4191113659/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-137257049/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (79997993/1250000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26r : (372696921080707247967/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (186392444843722394629/4096000000000000000) := imul_nn (372696921080707247967/8192000000000000000) (186392444843722394629/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1585921/1048576) (1597695/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3109/2048) (5887/1048576) (by norm_num) hx26
  have hc26r : (470981803/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (583119661/10000000000) := cos_encl2 _ (3109/2048) (isub (470981803/10000000000) (583119661/10000000000) (imul_nn (263523289/5000000000) (263527443/5000000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-2242591/400000000) (2242591/400000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9982984581/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4994530017/5000000000) := sin_encl2 _ (3109/2048) (iadd (9982984581/10000000000) (4994530017/5000000000) (imul_nn (156030369/156250000) (9986100999/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_px (-591807/2000000000) (591807/2000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (470981803/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (583119661/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9982984581/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (4994530017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (22799737/2500000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (114359253/10000000000) := imul_nn (22799737/2500000000) (114359253/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (966531709/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (979508591/5000000000) := imul_nn (966531709/5000000000) (979508591/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (437146131/1250000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (269092057/625000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1795806369/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1299500563/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-269092057/1250000000) (-1734923707/10000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (1567261401/625000000) (36300355327/10000000000) hT hI26 (by norm_num)
  have e3 := icmul (296396581/1250000000) (1486670289/5000000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (1580913663/625000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (18769386099/5000000000) := iadd (1580913663/625000000) (18769386099/5000000000) (iadd (573086149/250000000) (1728271581/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (48833577217/10000000000) (30067358377/5000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-1299500563/10000000000) (-178177663/2000000000) hM hI26 (by norm_num)
  have f3 := icmul (12564912217/2500000000) (12733611683/2500000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (-3024953/25000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (11174568449/10000000000) := isub (-3024953/25000000) (11174568449/10000000000) (isub (12431116383/2500000000) (61434217317/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (129/256) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-57179627/10000000000) (-11310807/2500000000) hM hr26 (by norm_num)
  have u2 := imul_nn (26360161/9765625) (6840418333/2500000000) hT hi26 (by norm_num)
  have hY := iadd (26935625237/10000000000) (3414553763/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (79592429/625000000) (798630189/5000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-979508591/10000000000) (-23974517/250000000) hM hi26 (by norm_num)
  have hYI := isub (279057443/1250000000) (2576768969/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-129/512) (-127/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-488325469643/2500000000) (-1952342245727/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (27279377/250000000) hT h2s (by norm_num)
  have g1 := imul_py (-5584453593/2500000000) (-8902577947/5000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (0) (106881537/5000000000) hwi hi26 (by norm_num)
  have hZ := iadd (-5584453593/2500000000) (-879569641/500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (12478597/10000000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-5978987409/156250000) (-377400137463/10000000000) hw hi26 (by norm_num)
  have hZI := isub (377400137463/10000000000) (382667672773/10000000000) g3 g4 (by norm_num)
  have hPR2 : (11564807997/10000000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (24014576911/10000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-64437493/500000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (11284837629/10000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11564807997/10000000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 26 σ t (1/2) (129/256) (57209/4096) (3290285/16777216) (11564807997/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (28591/2048) ≤ t) (h4 : t ≤ (114391/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28591/2048) ≤ t ∧ t ≤ (114391/8192) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp76 rp77 h1 h2
  have hx2r : (9908885519681384637/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39644899565767181047/4096000000000000000) := imul_nn (9908885519681384637/1024000000000000000) (39644899565767181047/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3558149/1048576) (3560699/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (869/256) (1275/1048576) (by norm_num) hx2
  have hc2r : (-9684855069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1209845269/1250000000) := cos_encl2 _ (869/256) (isub (-9684855069/10000000000) (-1209845269/1250000000) (imul_py (-968181219/1000000000) (-9681805031/10000000000) pt75.1 hd2.1 (by norm_num)) (imul_nx (-3042879/10000000000) (3042879/10000000000) pt75.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-628568437/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2490726993/10000000000) := sin_encl2 _ (869/256) (iadd (-628568437/2500000000) (-2490726993/10000000000) (imul_py (-156406331/625000000) (-500499889/2000000000) pt75.2 hd2.1 (by norm_num)) (imul_nx (-2943113/2500000000) (2943113/2500000000) pt75.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9684855069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1209845269/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-628568437/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2490726993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-853713861/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3403477863/5000000000) := imul_px (-853713861/1250000000) (-3403477863/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1773053151/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-875849003/5000000000) := imul_px (-1773053151/10000000000) (-875849003/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (396286139/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1596522137/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1773053151/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-875849003/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp79 rp80 h1 h2
  have hx3r : (15705211972641643099/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125671358313135464609/8192000000000000000) := imul_nn (15705211972641643099/1024000000000000000) (125671358313135464609/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1452565/524288) (1454571/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2839/1024) (1003/524288) (by norm_num) hx3
  have hc3r : (-466665613/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2329872563/2500000000) := cos_encl2 _ (2839/1024) (isub (-466665613/500000000) (-2329872563/2500000000) (imul_py (-932640979/1000000000) (-4663196361/5000000000) pt78.1 hd3.1 (by norm_num)) (imul_px (-690247/1000000000) (690247/1000000000) pt78.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7012127/19531250) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (226618737/625000000) := sin_encl2 _ (2839/1024) (iadd (7012127/19531250) (226618737/625000000) (imul_nn (1804025553/5000000000) (360805771/1000000000) pt78.2 hd3.1 (by norm_num)) (imul_nx (-8921041/5000000000) (8921041/5000000000) pt78.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-466665613/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2329872563/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7012127/19531250) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (226618737/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5365516231/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2667312701/5000000000) := imul_px (-5365516231/10000000000) (-2667312701/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (411018623/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (416890031/2000000000) := imul_nn (411018623/2000000000) (416890031/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2195227119/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-267697641/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (70509991/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (332752149/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp82 rp83 h1 h2
  have hx4r : (19817771039376064089/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7928979913148357249/409600000000000000) := imul_nn (19817771039376064089/1024000000000000000) (7928979913148357249/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (527863/1048576) (533001/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (259/512) (2569/1048576) (by norm_num) hx4
  have hc4r : (1747137177/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4379727723/5000000000) := cos_encl2 _ (259/512) (isub (1747137177/2000000000) (4379727723/5000000000) (imul_nn (4373778769/5000000000) (8747583793/10000000000) pt81.1 hd4.1 (by norm_num)) (imul_px (-11871653/10000000000) (11871653/10000000000) pt81.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (150754613/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2433512567/5000000000) := sin_encl2 _ (259/512) (iadd (150754613/312500000) (2433512567/5000000000) (imul_nn (4845579103/10000000000) (4845593647/10000000000) pt81.2 hd4.1 (by norm_num)) (imul_px (-21431487/10000000000) (21431487/10000000000) pt81.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1747137177/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4379727723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (150754613/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2433512567/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4320791541/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (108901897/250000000) := imul_nn (4320791541/10000000000) (108901897/250000000) hp4 hc4 (by norm_num)
  have hi4 : (1193045199/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (242037087/1000000000) := imul_nn (1193045199/5000000000) (242037087/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (1062782211/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (69202961/312500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1334065181/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2753123019/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp85 rp86 h1 h2
  have hx5r : (46015439354376677697/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18410521224135094109/819200000000000000) := imul_nn (46015439354376677697/2048000000000000000) (18410521224135094109/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1897355/524288) (1900149/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7417/2048) (1397/524288) (by norm_num) hx5
  have hc5r : (-8882302441/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8857662629/10000000000) := cos_encl2 _ (7417/2048) (isub (-8882302441/10000000000) (-8857662629/10000000000) (imul_py (-221749957/250000000) (-886996679/1000000000) pt84.1 hd5.1 (by norm_num)) (imul_nx (-12304161/10000000000) (12304161/10000000000) pt84.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4641332233/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-918809289/2000000000) := sin_encl2 _ (7417/2048) (iadd (-4641332233/10000000000) (-918809289/2000000000) (imul_py (-18037881/39062500) (-2308840571/5000000000) pt84.2 hd5.1 (by norm_num)) (imul_nx (-23634697/10000000000) (23634697/10000000000) pt84.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8882302441/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8857662629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4641332233/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-918809289/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3947392731/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3911770001/10000000000) := imul_px (-3947392731/10000000000) (-3911770001/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1031329503/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2028848221/10000000000) := imul_px (-1031329503/5000000000) (-2028848221/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1821828309/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1697275249/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (151367839/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (362137399/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp88 rp89 h1 h2
  have hx6r : (51228194984672616511/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (40992231488913649499/1638400000000000000) := imul_nn (51228194984672616511/2048000000000000000) (40992231488913649499/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6463279/1048576) (6469841/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6315/1024) (3281/1048576) (by norm_num) hx6
  have hc6r : (9928895569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4968099611/5000000000) := cos_encl2 _ (6315/1024) (isub (9928895569/10000000000) (4968099611/5000000000) (imul_nn (9932523083/10000000000) (2483142927/2500000000) pt87.1 hd6.1 (by norm_num)) (imul_nx (-1813757/5000000000) (1813757/5000000000) pt87.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-47615901/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-564116853/5000000000) := sin_encl2 _ (6315/1024) (iadd (-47615901/400000000) (-564116853/5000000000) (imul_py (-579659227/5000000000) (-1159312777/10000000000) pt87.2 hd6.1 (by norm_num)) (imul_px (-31079071/10000000000) (31079071/10000000000) pt87.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9928895569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4968099611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-47615901/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-564116853/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1998553769/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (503518201/1250000000) := imul_nn (1998553769/5000000000) (503518201/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-60323551/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-113549171/2500000000) := imul_px (-60323551/1250000000) (-113549171/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2175279229/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2330870359/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (30720737/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (135039057/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp91 rp92 h1 h2
  have hx7r : (55635517071613749989/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55648651965172057941/2048000000000000000) := imul_nn (55635517071613749989/2048000000000000000) (55648651965172057941/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2131553/1048576) (2138527/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2085/1024) (3487/1048576) (by norm_num) hx7
  have hc7r : (-564619253/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4457491849/10000000000) := cos_encl2 _ (2085/1024) (isub (-564619253/1250000000) (-4457491849/10000000000) (imul_py (-4487235343/10000000000) (-448721053/1000000000) pt90.1 hd7.1 (by norm_num)) (imul_px (-29718681/10000000000) (29718681/10000000000) pt90.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8921734723/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1790325681/2000000000) := sin_encl2 _ (2085/1024) (iadd (8921734723/10000000000) (1790325681/2000000000) (imul_nn (1117082107/1250000000) (279272071/312500000) pt90.2 hd7.1 (by norm_num)) (imul_nx (-14922133/10000000000) (14922133/10000000000) pt90.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-564619253/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4457491849/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8921734723/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1790325681/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-847160419/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-829677019/5000000000) := imul_px (-847160419/5000000000) (-829677019/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (132848849/400000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3357778373/10000000000) := imul_nn (132848849/400000000) (3357778373/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (480958391/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (671516321/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3444104173/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3627856487/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp94 rp95 h1 h2
  have hx8r : (59453313118141458491/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (237869397394400042257/8192000000000000000) := imul_nn (59453313118141458491/2048000000000000000) (237869397394400042257/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1021503/262144) (1023425/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (1997/512) (961/262144) (by norm_num) hx8
  have hc8r : (-7281859281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7231363761/10000000000) := cos_encl2 _ (1997/512) (isub (-7281859281/10000000000) (-7231363761/10000000000) (imul_py (-3628317951/5000000000) (-362829357/500000000) pt93.1 hd8.1 (by norm_num)) (imul_nx (-25223379/10000000000) (25223379/10000000000) pt93.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3453549509/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6853848229/10000000000) := sin_encl2 _ (1997/512) (iadd (-3453549509/5000000000) (-6853848229/10000000000) (imul_py (-6880496741/10000000000) (-3440225253/5000000000) pt93.2 hd8.1 (by norm_num)) (imul_nx (-26602277/10000000000) (26602277/10000000000) pt93.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7281859281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7231363761/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3453549509/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6853848229/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-255369959/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1257736367/5000000000) := imul_px (-255369959/1000000000) (-1257736367/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-121113683/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2384151719/10000000000) := imul_px (-121113683/500000000) (-2384151719/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-2072741199/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1843956413/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1021830513/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (19432887/156250000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp97 rp98 h1 h2
  have hx9r : (15705211972648276211/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251342716626169464401/8192000000000000000) := imul_nn (15705211972648276211/512000000000000000) (251342716626169464401/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1452565/262144) (1454571/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (2839/512) (1003/262144) (by norm_num) hx9
  have hc9r : (7370579669/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3711067009/5000000000) := cos_encl2 _ (2839/512) (isub (7370579669/10000000000) (3711067009/5000000000) (imul_nn (7396329773/10000000000) (3698191957/5000000000) pt96.1 hd9.1 (by norm_num)) (imul_nx (-3218763/1250000000) (3218763/1250000000) pt96.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-84479307/125000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-268067843/400000000) := sin_encl2 _ (2839/512) (iadd (-84479307/125000000) (-268067843/400000000) (imul_py (-6730044949/10000000000) (-3364997843/5000000000) pt96.2 hd9.1 (by norm_num)) (imul_px (-28299611/10000000000) (28299611/10000000000) pt96.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7370579669/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3711067009/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-84479307/125000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-268067843/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2415044751/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (245290209/1000000000) := imul_nn (2415044751/10000000000) (245290209/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2233529799/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2195878297/10000000000) := imul_px (-2233529799/10000000000) (-2195878297/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (5348493/156250000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (608945677/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-605849643/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-952173529/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp100 rp101 h1 h2
  have hx10r : (6583321039376600801/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131697505686391976379/4096000000000000000) := imul_nn (6583321039376600801/204800000000000000) (131697505686391976379/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (382221/524288) (386291/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1501/2048) (2035/524288) (by norm_num) hx10
  have hc10r : (7406281257/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7458273853/10000000000) := cos_encl2 _ (1501/2048) (isub (7406281257/10000000000) (7458273853/10000000000) (imul_nn (7432249561/10000000000) (7432305549/10000000000) pt99.1 hd10.1 (by norm_num)) (imul_px (-1623019/625000000) (1623019/625000000) pt99.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3330727633/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6719201977/10000000000) := sin_encl2 _ (1501/2048) (iadd (3330727633/5000000000) (6719201977/10000000000) (imul_nn (3345151711/5000000000) (6690353821/10000000000) pt99.2 hd10.1 (by norm_num)) (imul_px (-7212039/2500000000) (7212039/2500000000) pt99.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7406281257/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7458273853/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3330727633/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6719201977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (287539473/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2337396133/10000000000) := imul_nn (287539473/1250000000) (2337396133/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (2068980391/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (263221709/1250000000) := imul_nn (2068980391/10000000000) (263221709/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (330327417/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (294634181/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (171456221/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1153600143/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp103 rp104 h1 h2
  have hx11r : (34279111872275717747/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274297638150780493833/8192000000000000000) := imul_nn (34279111872275717747/1024000000000000000) (274297638150780493833/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (539955/262144) (542157/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4227/2048) (1101/262144) (by norm_num) hx11
  have hc11r : (-4771187081/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1174288829/2500000000) := cos_encl2 _ (4227/2048) (isub (-4771187081/10000000000) (-1174288829/2500000000) (imul_py (-4734192077/10000000000) (-59176879/125000000) pt102.1 hd11.1 (by norm_num)) (imul_px (-9248751/2500000000) (9248751/2500000000) pt102.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (549275703/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8828255981/10000000000) := sin_encl2 _ (4227/2048) (iadd (549275703/625000000) (8828255981/10000000000) (imul_nn (8808294769/10000000000) (440418623/500000000) pt102.2 hd11.1 (by norm_num)) (imul_nx (-19883521/10000000000) (19883521/10000000000) pt102.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4771187081/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1174288829/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (549275703/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8828255981/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-712578011/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-138996043/1000000000) := imul_px (-712578011/5000000000) (-138996043/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (650156481/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2637004577/10000000000) := imul_nn (650156481/2500000000) (2637004577/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (608731657/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (77819069/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3457907029/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (47382559/125000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp106 rp107 h1 h2
  have hx12r : (71045966024061918233/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284250956576001259163/8192000000000000000) := imul_nn (71045966024061918233/2048000000000000000) (284250956576001259163/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (429193/131072) (430327/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (6715/2048) (567/131072) (by norm_num) hx12
  have hc12r : (-2477980929/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-618749793/625000000) := cos_encl2 _ (6715/2048) (isub (-2477980929/2500000000) (-618749793/625000000) (imul_py (-4953003273/5000000000) (-4952956929/5000000000) pt105.1 hd12.1 (by norm_num)) (imul_nx (-591717/1000000000) (591717/1000000000) pt105.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1410709633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-264998541/2000000000) := sin_encl2 _ (6715/2048) (iadd (-1410709633/10000000000) (-264998541/2000000000) (imul_py (-1367857569/10000000000) (-1367844769/10000000000) pt105.2 hd12.1 (by norm_num)) (imul_nx (-1339127/312500000) (1339127/312500000) pt105.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2477980929/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-618749793/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1410709633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-264998541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1416843901/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-175183451/625000000) := imul_px (-1416843901/5000000000) (-175183451/625000000) hp12 hc12 (by norm_num)
  have hi12 : (-403303213/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-375138379/10000000000) := imul_px (-403303213/10000000000) (-375138379/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-202028061/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-311638459/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (381825477/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3415466341/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp109 rp110 h1 h2
  have hx13r : (73334467079155986009/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29340712194948483013/819200000000000000) := imul_nn (73334467079155986009/2048000000000000000) (29340712194948483013/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1151235/262144) (1153533/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (9003/2048) (1149/262144) (by norm_num) hx13
  have hc13r : (-1576530249/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3069720051/10000000000) := cos_encl2 _ (9003/2048) (isub (-1576530249/5000000000) (-3069720051/10000000000) (imul_py (-3111405219/10000000000) (-311137533/1000000000) pt108.1 hd13.1 (by norm_num)) (imul_nx (-41655279/10000000000) (41655279/10000000000) pt108.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-148707449/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9489910323/10000000000) := sin_encl2 _ (9003/2048) (iadd (-148707449/156250000) (-9489910323/10000000000) (imul_py (-380145567/400000000) (-2375886971/2500000000) pt108.2 hd13.1 (by norm_num)) (imul_nx (-13637561/10000000000) (13637561/10000000000) pt108.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1576530249/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3069720051/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-148707449/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9489910323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-108222987/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-834495863/10000000000) := imul_px (-108222987/1250000000) (-834495863/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-326662973/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1289904417/5000000000) := imul_px (-326662973/1250000000) (-1289904417/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-38781381/156250000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2081049699/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (6895313/156250000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (835657507/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp112 rp113 h1 h2
  have hx14r : (943166101387537789/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37735550874015155429/1024000000000000000) := imul_nn (943166101387537789/25600000000000000) (37735550874015155429/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5689703/1048576) (5699225/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5561/1024) (4761/1048576) (by norm_num) hx14
  have hc14r : (51145423/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (413440987/625000000) := cos_encl2 _ (5561/1024) (isub (51145423/78125000) (413440987/625000000) (imul_nn (131616021/200000000) (3290434443/5000000000) pt111.1 hd14.1 (by norm_num)) (imul_nx (-17093453/5000000000) (17093453/5000000000) pt111.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7559300009/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-749946227/1000000000) := sin_encl2 _ (5561/1024) (iadd (-7559300009/10000000000) (-749946227/1000000000) (imul_py (-3764709973/5000000000) (-7529342333/10000000000) pt111.2 hd14.1 (by norm_num)) (imul_px (-29880063/10000000000) (29880063/10000000000) pt111.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (51145423/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (413440987/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7559300009/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-749946227/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (85697537/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1749817249/10000000000) := imul_nn (85697537/500000000) (1749817249/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1999589113/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1963413243/10000000000) := imul_px (-1999589113/10000000000) (-1963413243/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-192014411/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-6624649/200000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1558289081/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-140969467/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp115 rp116 h1 h2
  have hx15r : (77425863299686439161/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1210064728728067069/32000000000000000) := imul_nn (77425863299686439161/2048000000000000000) (1210064728728067069/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (55711/524288) (60513/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (227/2048) (2401/524288) (by norm_num) hx15
  have hc15r : (9933465717/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4971850541/5000000000) := cos_encl2 _ (227/2048) (isub (9933465717/10000000000) (4971850541/5000000000) (imul_nn (993853129/1000000000) (9938635509/10000000000) pt114.1 hd15.1 (by norm_num)) (imul_px (-5065573/10000000000) (5065573/10000000000) pt114.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (530302139/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1151644719/10000000000) := sin_encl2 _ (227/2048) (iadd (530302139/5000000000) (1151644719/10000000000) (imul_nn (553059349/5000000000) (1106130299/10000000000) pt114.2 hd15.1 (by norm_num)) (imul_px (-2275721/500000000) (2275721/500000000) pt114.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9933465717/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4971850541/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (530302139/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1151644719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (100444619/400000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (508087601/2000000000) := imul_nn (100444619/400000000) (508087601/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (268113857/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (58844931/2000000000) := imul_nn (268113857/10000000000) (58844931/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (1743057831/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (441841111/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-161271903/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-833531081/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp118 rp119 h1 h2
  have hx16r : (39635542078765365811/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79289799131458292079/2048000000000000000) := imul_nn (39635542078765365811/1024000000000000000) (79289799131458292079/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (528203/524288) (533173/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2073/2048) (2485/524288) (by norm_num) hx16
  have hc16r : (5259651551/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5340097781/10000000000) := cos_encl2 _ (2073/2048) (isub (5259651551/10000000000) (5340097781/10000000000) (imul_nn (5299844899/10000000000) (5299904433/10000000000) pt117.1 hd16.1 (by norm_num)) (imul_px (-10048337/2500000000) (10048337/2500000000) pt117.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8454820607/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2126289107/2500000000) := sin_encl2 _ (2073/2048) (iadd (8454820607/10000000000) (2126289107/2500000000) (imul_nn (847994089/1000000000) (1696007229/2000000000) pt117.2 hd16.1 (by norm_num)) (imul_px (-25120283/10000000000) (25120283/10000000000) pt117.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5259651551/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5340097781/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8454820607/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2126289107/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (257347233/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1320644531/10000000000) := imul_nn (257347233/2000000000) (1320644531/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (2068411441/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (262923283/1250000000) := imul_nn (2068411441/10000000000) (262923283/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (757448499/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1764925043/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (778236217/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1269855183/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp121 rp122 h1 h2
  have hx17r : (20251100679971099029/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324094107640036984401/8192000000000000000) := imul_nn (20251100679971099029/512000000000000000) (324094107640036984401/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1943673/1048576) (1953671/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1903/1024) (4999/1048576) (by norm_num) hx17
  have hc17r : (-1441126237/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-139539407/500000000) := cos_encl2 _ (1903/1024) (isub (-1441126237/5000000000) (-139539407/500000000) (imul_py (-113461457/400000000) (-2836504189/10000000000) pt120.1 hd17.1 (by norm_num)) (imul_px (-45716049/10000000000) (45716049/10000000000) pt120.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1196954511/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9602790973/10000000000) := sin_encl2 _ (1903/1024) (iadd (1196954511/1250000000) (9602790973/10000000000) (imul_nn (9589159043/10000000000) (4794634009/5000000000) pt120.2 hd17.1 (by norm_num)) (imul_nx (-2704591/2000000000) (2704591/2000000000) pt120.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1441126237/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-139539407/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1196954511/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9602790973/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-10802429/156250000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-662047699/10000000000) := imul_px (-10802429/156250000) (-662047699/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2271590507/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (230338667/1000000000) := imul_nn (2271590507/10000000000) (230338667/1000000000) hp17 hs17 (by norm_num)
  have hS17 : (116921927/500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2867802387/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (762456681/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3573241853/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp124 rp125 h1 h2
  have hx18r : (10329827366247793673/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16531625787880129523/409600000000000000) := imul_nn (10329827366247793673/256000000000000000) (16531625787880129523/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (347573/131072) (348875/131072) hx18r (by norm_num)
  have hd18 := dtrig _ (5441/2048) (651/131072) (by norm_num) hx18
  have hc18r : (-1774115453/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8824170259/10000000000) := cos_encl2 _ (5441/2048) (isub (-1774115453/2000000000) (-8824170259/10000000000) (imul_py (-4423714163/5000000000) (-4423659599/5000000000) pt123.1 hd18.1 (by norm_num)) (imul_px (-23148939/10000000000) (23148939/10000000000) pt123.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (923358977/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2352369027/5000000000) := sin_encl2 _ (5441/2048) (iadd (923358977/2000000000) (2352369027/5000000000) (imul_nn (186429509/400000000) (2330397607/5000000000) pt123.2 hd18.1 (by norm_num)) (imul_nx (-1098571/250000000) (1098571/250000000) pt123.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1774115453/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8824170259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (923358977/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2352369027/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-51683573/250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-203343619/1000000000) := imul_px (-51683573/250000000) (-203343619/1000000000) hp18 hc18 (by norm_num)
  have hi18 : (1063891281/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (219293663/2000000000) := imul_nn (1063891281/10000000000) (219293663/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (13554781/500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (834366197/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (822743601/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (583713771/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp127 rp128 h1 h2
  have hx19r : (84184454853320781909/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42102164908241341547/1024000000000000000) := imul_nn (84184454853320781909/2048000000000000000) (42102164908241341547/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (893013/262144) (895659/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6987/2048) (1323/262144) (by norm_num) hx19
  have hc19r : (-4825548003/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-300751483/312500000) := cos_encl2 _ (6987/2048) (isub (-4825548003/5000000000) (-300751483/312500000) (imul_py (-9637633101/10000000000) (-9637510361/10000000000) pt126.1 hd19.1 (by norm_num)) (imul_nx (-2692581/2000000000) (2692581/2000000000) pt126.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-27162281/100000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1309457427/5000000000) := sin_encl2 _ (6987/2048) (iadd (-27162281/100000000) (-1309457427/5000000000) (imul_py (-166724279/625000000) (-266755449/1000000000) pt126.2 hd19.1 (by norm_num)) (imul_nx (-12159909/2500000000) (12159909/2500000000) pt126.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4825548003/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-300751483/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-27162281/100000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1309457427/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-547198651/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-134856039/625000000) := imul_px (-547198651/2500000000) (-134856039/625000000) hp19 hc19 (by norm_num)
  have hi19 : (-123203943/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-293578339/5000000000) := imul_px (-123203943/2000000000) (-293578339/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-239712373/1250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1323330427/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (349769829/1000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (408255349/1000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp130 rp131 h1 h2
  have hx20r : (85650981433155223959/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (342684810504217078817/8192000000000000000) := imul_nn (85650981433155223959/2048000000000000000) (342684810504217078817/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4322591/1048576) (4333281/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8453/2048) (5345/1048576) (by norm_num) hx20
  have hc20r : (-5564055761/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5478985973/10000000000) := cos_encl2 _ (8453/2048) (isub (-5564055761/10000000000) (-5478985973/10000000000) (imul_py (-1104311347/2000000000) (-5521484999/10000000000) pt129.1 hd20.1 (by norm_num)) (imul_nx (-21249513/5000000000) (21249513/5000000000) pt129.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8365555867/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16618313/20000000) := sin_encl2 _ (8453/2048) (iadd (-8365555867/10000000000) (-16618313/20000000) (imul_py (-8337410343/10000000000) (-1042162753/1250000000) pt129.2 hd20.1 (by norm_num)) (imul_nx (-7036381/2500000000) (7036381/2500000000) pt129.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5564055761/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5478985973/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8365555867/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-16618313/20000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-614843627/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-37399917/312500000) := imul_px (-614843627/5000000000) (-37399917/312500000) hp20 hc20 (by norm_num)
  have hi20 : (-1848834351/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1815003083/10000000000) := imul_px (-1848834351/10000000000) (-1815003083/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1573693119/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2520127771/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1648863939/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2267550407/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp133 rp134 h1 h2
  have hx21r : (87045941016923454271/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2176662288585766807/51200000000000000) := imul_nn (87045941016923454271/2048000000000000000) (2176662288585766807/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1259171/262144) (1261917/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (1231/256) (1373/262144) (by norm_num) hx21
  have hc21r : (227104397/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1012697969/10000000000) := cos_encl2 _ (1231/256) (isub (227104397/2500000000) (1012697969/10000000000) (imul_nn (96055119/1000000000) (960564367/10000000000) pt132.1 hd21.1 (by norm_num)) (imul_nx (-26066801/5000000000) (26066801/5000000000) pt132.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4979394963/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2487147833/2500000000) := sin_encl2 _ (1231/256) (iadd (-4979394963/5000000000) (-2487147833/2500000000) (imul_py (-9953758893/10000000000) (-1990724473/2000000000) pt132.2 hd21.1 (by norm_num)) (imul_px (-5031033/10000000000) (5031033/10000000000) pt132.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (227104397/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1012697969/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4979394963/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2487147833/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (96786703/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (54594097/2500000000) := imul_nn (96786703/5000000000) (54594097/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-2147495737/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-26499139/125000000) := imul_px (-2147495737/10000000000) (-26499139/125000000) hp21 hs21 (by norm_num)
  have hS21 : (-92306651/312500000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2301751383/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-249315899/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (147619287/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp136 rp137 h1 h2
  have hx22r : (88375994783940651443/2048000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353587437282213734283/8192000000000000000) := imul_nn (88375994783940651443/2048000000000000000) (353587437282213734283/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5718121/1048576) (5729175/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11179/2048) (5527/1048576) (by norm_num) hx22
  have hc22r : (3374525661/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6826558793/10000000000) := cos_encl2 _ (11179/2048) (isub (3374525661/5000000000) (6826558793/10000000000) (imul_nn (678775791/1000000000) (1357570441/2000000000) pt135.1 hd22.1 (by norm_num)) (imul_nx (-9676647/2500000000) (9676647/2500000000) pt135.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-461196693/625000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1826872027/2500000000) := sin_encl2 _ (11179/2048) (iadd (-461196693/625000000) (-1826872027/2500000000) (imul_py (-1835842151/2500000000) (-229477081/312500000) pt135.2 hd22.1 (by norm_num)) (imul_px (-8944621/2500000000) (8944621/2500000000) pt135.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3374525661/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6826558793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-461196693/625000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1826872027/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (351142561/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (359490169/2500000000) := imul_nn (351142561/2500000000) (359490169/2500000000) hp22 hc22 (by norm_num)
  have hi22 : (-310871807/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-760394303/5000000000) := imul_px (-310871807/2000000000) (-760394303/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-387310647/2500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-863790707/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2052990833/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1373169319/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (863927/4194304) := rpow_mid 23 (by norm_num) rp139 rp140 h1 h2
  have hx23r : (44823457563801668873/1024000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (358672318854454006377/8192000000000000000) := imul_nn (44823457563801668873/1024000000000000000) (358672318854454006377/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (99513/16384) (99687/16384) hx23r (by norm_num)
  have hd23 := dtrig _ (6225/1024) (87/16384) (by norm_num) hx23
  have hc23r : (391262839/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2450808207/2500000000) := cos_encl2 _ (6225/1024) (isub (391262839/400000000) (2450808207/2500000000) (imul_nn (1224041609/1250000000) (9792470931/10000000000) pt138.1 hd23.1 (by norm_num)) (imul_nx (-10761897/10000000000) (10761897/10000000000) pt138.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2078698643/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-987336439/5000000000) := sin_encl2 _ (6225/1024) (iadd (-2078698643/10000000000) (-987336439/5000000000) (imul_py (-126668753/625000000) (-2026671473/10000000000) pt138.2 hd23.1 (by norm_num)) (imul_px (-10399719/2000000000) (10399719/2000000000) pt138.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (391262839/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2450808207/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2078698643/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-987336439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (497560543/2500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (403846623/2000000000) := imul_nn (497560543/2500000000) (403846623/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-428162547/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-401783849/10000000000) := imul_px (-428162547/10000000000) (-401783849/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (13781237/312500000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (144430301/1250000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-124057669/500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-110934573/625000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1691193/8388608) := rpow_mid 24 (by norm_num) rp142 rp143 h1 h2
  have hx24r : (90863737063451105591/2048000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (363540755707434499613/8192000000000000000) := imul_nn (90863737063451105591/2048000000000000000) (363540755707434499613/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (403447/1048576) (414729/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (799/2048) (5641/1048576) (by norm_num) hx24
  have hc24r : (461398859/500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1853806087/2000000000) := cos_encl2 _ (799/2048) (isub (461398859/500000000) (1853806087/2000000000) (imul_nn (9248436891/10000000000) (2312142681/2500000000) pt141.1 hd24.1 (by norm_num)) (imul_px (-20459711/10000000000) (20459711/10000000000) pt141.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (3753339283/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1926451481/5000000000) := sin_encl2 _ (799/2048) (iadd (3753339283/10000000000) (1926451481/5000000000) (imul_nn (760618721/2000000000) (23769679/62500000) pt141.2 hd24.1 (by norm_num)) (imul_px (-24877161/5000000000) (24877161/5000000000) pt141.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (461398859/500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1853806087/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (3753339283/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1926451481/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1837459277/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (467172843/2500000000) := imul_nn (1837459277/10000000000) (467172843/2500000000) hp24 hc24 (by norm_num)
  have hi24 : (373679299/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (24274001/312500000) := imul_nn (373679299/5000000000) (24274001/312500000) hp24 hs24 (by norm_num)
  have hS24 : (2278458861/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (151206689/500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-866897391/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-62386571/625000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3313519/16777216) := rpow_mid 25 (by norm_num) rp145 rp146 h1 h2
  have hx25r : (11503859838597464537/256000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368210424482601103709/8192000000000000000) := imul_nn (11503859838597464537/256000000000000000) (368210424482601103709/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1001021/1048576) (1012163/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (983/1024) (5571/1048576) (by norm_num) hx25
  have hc25r : (355744819/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2889520827/5000000000) := cos_encl2 _ (983/1024) (isub (355744819/625000000) (2889520827/5000000000) (imul_nn (716929863/1250000000) (2867759927/5000000000) pt144.1 hd25.1 (by norm_num)) (imul_px (-217609/50000000) (217609/50000000) pt144.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (326444147/400000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4111082001/5000000000) := sin_encl2 _ (983/1024) (iadd (326444147/400000000) (4111082001/5000000000) (imul_nn (8191576031/10000000000) (4095845823/5000000000) pt144.2 hd25.1 (by norm_num)) (imul_px (-7618089/2500000000) (7618089/2500000000) pt144.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (355744819/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (2889520827/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (326444147/400000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (4111082001/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (555056043/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (1141367217/10000000000) := imul_nn (555056043/5000000000) (1141367217/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (397921283/2500000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (50746457/312500000) := imul_nn (397921283/2500000000) (50746457/312500000) hp25 hs25 (by norm_num)
  have hS25 : (3388570947/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4165500997/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-2842193/200000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (39106343/625000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3248675/16777216) := rpow_mid 26 (by norm_num) rp148 rp149 h1 h2
  have hx26r : (93152238118545173367/2048000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (372696921080918184971/8192000000000000000) := imul_nn (93152238118545173367/2048000000000000000) (372696921080918184971/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1574653/1048576) (1586435/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3087/2048) (5891/1048576) (by norm_num) hx26
  have hc26r : (289108573/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (345181403/5000000000) := cos_encl2 _ (3087/2048) (isub (289108573/5000000000) (345181403/5000000000) (imul_nn (63428497/1000000000) (317147491/5000000000) pt147.1 hd26.1 (by norm_num)) (imul_px (-3504239/625000000) (3504239/625000000) pt147.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9976142191/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (39933707/40000000) := sin_encl2 _ (3087/2048) (iadd (9976142191/10000000000) (39933707/40000000) (imul_nn (9979705721/10000000000) (498993161/500000000) pt147.2 hd26.1 (by norm_num)) (imul_px (-356353/1000000000) (356353/1000000000) pt147.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (289108573/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (345181403/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9976142191/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (39933707/40000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (110547649/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (5347167/400000000) := imul_nn (110547649/10000000000) (5347167/400000000) hp26 hc26 (by norm_num)
  have hi26 : (476827383/2500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (966576007/5000000000) := imul_nn (476827383/2500000000) (966576007/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (874779649/2500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (1074795043/2500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (882599941/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1279426751/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-1066398207/5000000000) (-1722222433/10000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (24642983313/10000000000) (7146235619/2000000000) hT hI26 (by norm_num)
  have e3 := icmul (1437119437/5000000000) (69513171/200000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (25384425773/10000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (9371153553/2500000000) := iadd (25384425773/10000000000) (9371153553/2500000000) (iadd (22510186899/10000000000) (17004477831/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (48849267469/10000000000) (12006531227/2000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-126943123/1000000000) (-217202329/2500000000) hM hI26 (by norm_num)
  have f3 := icmul (6198755979/1250000000) (12565488091/2500000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (-543875579/10000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (11712039533/10000000000) := isub (-543875579/10000000000) (11712039533/10000000000) (isub (9943615357/2000000000) (12260417473/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (129/256) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (1/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-16579351/2500000000) (-5441017/1000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (5325379573/2000000000) (26994041997/10000000000) hT hi26 (by norm_num)
  have hY := iadd (26560580461/10000000000) (26939631827/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (38582371/250000000) (233332741/1250000000) hT hr26 (by norm_num)
  have v2 := imul_py (-119878079/1250000000) (-93875391/1000000000) hM hi26 (by norm_num)
  have hYI := isub (1985639/8000000) (17660541/62500000) v1 v2 (by norm_num)
  have hm := imul_py (-100769043/400000000) (-1240081787/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1952381003053/10000000000) (-975710793733/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (218132019/2000000000) (87273407/400000000) hT h2s (by norm_num)
  have g1 := imul_py (-13049634089/5000000000) (-2157250687/1000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (208022639/10000000000) (421781907/10000000000) hwi hi26 (by norm_num)
  have hZ := iadd (-25891245539/10000000000) (-21150724963/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1205699/1000000000) (29166593/10000000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-75484985363/2000000000) (-23262281217/625000000) hw hi26 (by norm_num)
  have hZI := isub (186104278231/5000000000) (11795440419/312500000) g3 g4 (by norm_num)
  have hPR2 : (11831625097/10000000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (24136533197/10000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-763742717/10000000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (11680803919/10000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11831625097/10000000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 26 σ t (129/256) (65/128) (114391/8192) (3248675/16777216) (11831625097/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (114391/8192) ≤ t) (h4 : t ≤ (57209/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114391/8192) ≤ t ∧ t ≤ (57209/4096) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp76 rp77 h1 h2
  have hx2r : (39644899565663085237/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19827128526352376153/2048000000000000000) := imul_nn (39644899565663085237/4096000000000000000) (19827128526352376153/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (445087/131072) (445409/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6957/2048) (161/131072) (by norm_num) hx2
  have hc2r : (-1209847081/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9672563489/10000000000) := cos_encl2 _ (6957/2048) (isub (-1209847081/1250000000) (-9672563489/10000000000) (imul_py (-9675673719/10000000000) (-4837833209/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-3102929/10000000000) (3102929/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-634503999/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2514244199/10000000000) := sin_encl2 _ (6957/2048) (iadd (-634503999/2500000000) (-2514244199/10000000000) (imul_py (-2526131051/10000000000) (-315766143/1250000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-2376989/2000000000) (2376989/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1209847081/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9672563489/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-634503999/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2514244199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-213294513/312500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3401298141/5000000000) := imul_px (-213294513/312500000) (-3401298141/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-55931127/312500000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1768237371/10000000000) := imul_px (-55931127/312500000) (-1768237371/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (99205487/312500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1598701859/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-55931127/312500000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1768237371/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp79 rp80 h1 h2
  have hx3r : (62835679156463579299/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62850510422464763791/4096000000000000000) := imul_nn (62835679156463579299/4096000000000000000) (62850510422464763791/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2909137/1048576) (2913327/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2843/1024) (2095/1048576) (by norm_num) hx3
  have hc3r : (-9347568443/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9333278063/10000000000) := cos_encl2 _ (2843/1024) (isub (-9347568443/10000000000) (-9333278063/10000000000) (imul_py (-373617303/400000000) (-9340413931/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-1783967/2500000000) (1783967/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3552930161/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3590260683/10000000000) := sin_encl2 _ (2843/1024) (iadd (3552930161/10000000000) (3590260683/10000000000) (imul_nn (3571591857/10000000000) (3571598987/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-291589/156250000) (291589/156250000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9347568443/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9333278063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3552930161/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3590260683/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2686855899/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1068503553/2000000000) := imul_px (-2686855899/5000000000) (-1068503553/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2033754097/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1031981007/5000000000) := imul_nn (2033754097/10000000000) (1031981007/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1099568107/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-2145114047/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (243958033/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (295724643/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp82 rp83 h1 h2
  have hx4r : (79289799131379362289/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3965425705267935151/204800000000000000) := imul_nn (79289799131379362289/4096000000000000000) (3965425705267935151/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (266497/524288) (269055/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (523/1024) (1279/524288) (by norm_num) hx4
  have hc4r : (4355934323/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (218393609/250000000) := cos_encl2 _ (523/1024) (isub (4355934323/5000000000) (218393609/250000000) (imul_nn (8723793523/10000000000) (8723819483/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-11924877/10000000000) (11924877/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4866952229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2454765137/5000000000) := sin_encl2 _ (523/1024) (iadd (4866952229/10000000000) (2454765137/5000000000) (imul_nn (2444116989/5000000000) (195529941/400000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-21281749/10000000000) (21281749/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4355934323/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (218393609/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4866952229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2454765137/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1077252801/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (108607109/250000000) := imul_nn (1077252801/2500000000) (108607109/250000000) hp4 hc4 (by norm_num)
  have hi4 : (1203631077/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2441508669/10000000000) := imul_nn (1203631077/5000000000) (2441508669/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (210987499/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2199170313/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2651220187/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (85538541/312500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp85 rp86 h1 h2
  have hx5r : (184105212241142406297/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9207433353249334291/409600000000000000) := imul_nn (184105212241142406297/8192000000000000000) (9207433353249334291/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3800273/1048576) (3805999/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1857/512) (2863/1048576) (by norm_num) hx5
  have hc5r : (-8857806287/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-220807437/250000000) := cos_encl2 _ (1857/512) (isub (-8857806287/10000000000) (-220807437/250000000) (imul_py (-8845068369/10000000000) (-4422517699/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-6368959/5000000000) (6368959/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2344711299/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-928220919/2000000000) := sin_encl2 _ (1857/512) (iadd (-2344711299/5000000000) (-928220919/2000000000) (imul_py (-1166318073/2500000000) (-4665254901/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-12075153/5000000000) (12075153/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8857806287/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-220807437/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2344711299/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-928220919/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3936506371/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-487571013/1250000000) := imul_px (-3936506371/10000000000) (-487571013/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-521007723/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1024815151/5000000000) := imul_px (-521007723/2500000000) (-1024815151/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1826631381/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1701397791/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (113437859/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (68760301/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp88 rp89 h1 h2
  have hx6r : (204961157444359598311/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20500953495023742901/819200000000000000) := imul_nn (204961157444359598311/8192000000000000000) (20500953495023742901/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6469375/1048576) (6476033/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6321/1024) (3329/1048576) (by norm_num) hx6
  have hc6r : (9935648203/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (49713449/50000000) := cos_encl2 _ (6321/1024) (isub (9935648203/10000000000) (49713449/50000000) (imul_nn (2484785989/2500000000) (9939194047/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-3495753/10000000000) (3495753/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-283163749/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1069539899/10000000000) := sin_encl2 _ (6321/1024) (iadd (-283163749/2500000000) (-1069539899/10000000000) (imul_py (-1101100223/10000000000) (-68818417/625000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-31554773/10000000000) (31554773/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9935648203/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (49713449/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-283163749/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1069539899/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (249989123/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (62980889/156250000) := imul_nn (249989123/625000000) (62980889/156250000) hp6 hc6 (by norm_num)
  have hi6 : (-229589763/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-430568129/10000000000) := imul_px (-229589763/5000000000) (-430568129/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2173194587/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (465875821/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (108009769/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (257034881/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp91 rp92 h1 h2
  have hx7r : (222594607860479468189/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27830893429339093659/1024000000000000000) := imul_nn (222594607860479468189/8192000000000000000) (27830893429339093659/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (534535/262144) (536313/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4183/2048) (889/262144) (by norm_num) hx7
  have hc7r : (-4574081243/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4513636027/10000000000) := cos_encl2 _ (4183/2048) (isub (-4574081243/10000000000) (-4513636027/10000000000) (imul_py (-45438717/100000000) (-454384557/1000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-30209543/10000000000) (30209543/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (889258229/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115431559/1250000000) := sin_encl2 _ (4183/2048) (iadd (889258229/1000000000) (1115431559/1250000000) (imul_nn (1113498971/1250000000) (4454021497/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-7704739/5000000000) (7704739/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4574081243/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4513636027/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (889258229/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1115431559/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1715749401/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-420063593/2500000000) := imul_px (-1715749401/10000000000) (-420063593/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (3310368887/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (334720951/1000000000) := imul_nn (3310368887/10000000000) (334720951/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (228722593/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (649124733/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (106824333/312500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3604244391/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp94 rp95 h1 h2
  have hx8r : (237869397394191164291/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118962771158012710943/4096000000000000000) := imul_nn (237869397394191164291/8192000000000000000) (118962771158012710943/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2046845/524288) (2050691/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8003/2048) (1923/524288) (by norm_num) hx8
  have hc8r : (-3615739109/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7180568213/10000000000) := cos_encl2 _ (8003/2048) (isub (-3615739109/5000000000) (-7180568213/10000000000) (imul_py (-1801511863/2500000000) (-7205998979/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-12715383/5000000000) (12715383/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3479945737/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6906983699/10000000000) := sin_encl2 _ (8003/2048) (iadd (-3479945737/5000000000) (-6906983699/10000000000) (imul_py (-3466730453/5000000000) (-6933414267/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-3303821/1250000000) (3303821/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3615739109/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7180568213/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3479945737/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6906983699/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2536031287/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2497803201/10000000000) := imul_px (-2536031287/10000000000) (-2497803201/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2440787623/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2402635207/10000000000) := imul_px (-2440787623/10000000000) (-2402635207/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-2078586101/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-462169617/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (977591033/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (37550287/312500000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp97 rp98 h1 h2
  have hx9r : (62835679156490118011/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125701020844878783199/4096000000000000000) := imul_nn (62835679156490118011/2048000000000000000) (125701020844878783199/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2909013/524288) (2912939/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11371/2048) (1963/524288) (by norm_num) hx9
  have hc9r : (7420430591/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3735236019/5000000000) := cos_encl2 _ (11371/2048) (isub (7420430591/10000000000) (3735236019/5000000000) (imul_nn (372271261/500000000) (7445477409/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-24994629/10000000000) (24994629/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6703568987/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-415485537/625000000) := sin_encl2 _ (11371/2048) (iadd (-6703568987/10000000000) (-415485537/625000000) (imul_py (-3337846093/5000000000) (-6675645393/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-27876801/10000000000) (27876801/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7420430591/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3735236019/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6703568987/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-415485537/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2431378909/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2468877069/10000000000) := imul_nn (2431378909/10000000000) (2468877069/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2215427307/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2178208413/10000000000) := imul_px (-2215427307/10000000000) (-2178208413/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (44099101/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (620198601/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-618918137/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-976599229/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp100 rp101 h1 h2
  have hx10r : (26339501137257484601/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65864295292573704021/2048000000000000000) := imul_nn (26339501137257484601/819200000000000000) (65864295292573704021/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (772571/1048576) (780837/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1517/2048) (4133/1048576) (by norm_num) hx10
  have hc10r : (7353155221/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1851602301/2500000000) := cos_encl2 _ (1517/2048) (isub (7353155221/10000000000) (1851602301/2500000000) (imul_nn (7379753549/10000000000) (1844952719/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-3324791/1250000000) (3324791/1250000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3359536867/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1355460347/2000000000) := sin_encl2 _ (1517/2048) (iadd (3359536867/5000000000) (1355460347/2000000000) (imul_nn (1687040381/2500000000) (1349642789/2000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-2908779/1000000000) (2908779/1000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7353155221/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1851602301/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3359536867/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1355460347/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (142738461/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2321141939/10000000000) := imul_nn (142738461/625000000) (2321141939/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1043438051/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2123981927/10000000000) := imul_nn (1043438051/5000000000) (2123981927/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (329576023/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (147067027/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (212259957/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (573691349/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp103 rp104 h1 h2
  have hx11r : (137148819075285636347/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137181190661573036967/4096000000000000000) := imul_nn (137148819075285636347/4096000000000000000) (137181190661573036967/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2168107/1048576) (2176725/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4243/2048) (4309/1048576) (by norm_num) hx11
  have hc11r : (-4838906193/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1191694469/2500000000) := cos_encl2 _ (4243/2048) (isub (-4838906193/10000000000) (-1191694469/2500000000) (imul_py (-600357789/1250000000) (-4802821757/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-36043881/10000000000) (36043881/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8751307291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (175817099/200000000) := sin_encl2 _ (4243/2048) (iadd (8751307291/10000000000) (175817099/200000000) (imul_nn (877104409/1000000000) (8771118151/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-19736799/10000000000) (19736799/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4838906193/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1191694469/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8751307291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (175817099/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-289076751/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-5510011/39062500) := imul_px (-289076751/2000000000) (-5510011/39062500) hp11 hc11 (by norm_num)
  have hi11 : (2589646293/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (262583287/1000000000) := imul_nn (2589646293/10000000000) (262583287/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (1191224429/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (382694431/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3438686121/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (235825973/625000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp106 rp107 h1 h2
  have hx12r : (284250956575791923633/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142159024527772779637/4096000000000000000) := imul_nn (284250956575791923633/8192000000000000000) (142159024527772779637/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3441813/1048576) (3450731/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6731/2048) (4459/1048576) (by norm_num) hx12
  have hc12r : (-9901163603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9888782851/10000000000) := cos_encl2 _ (6731/2048) (isub (-9901163603/10000000000) (-9888782851/10000000000) (imul_py (-9895017961/10000000000) (-9894928493/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-3072821/5000000000) (3072821/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1487283623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1403114737/10000000000) := sin_encl2 _ (6731/2048) (iadd (-1487283623/10000000000) (-1403114737/10000000000) (imul_py (-722602857/5000000000) (-722596323/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-42077909/10000000000) (42077909/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9901163603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9888782851/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1487283623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1403114737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-707652907/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-27997603/100000000) := imul_px (-707652907/2500000000) (-27997603/100000000) hp12 hc12 (by norm_num)
  have hi12 : (-425194703/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-397256669/10000000000) := imul_px (-425194703/10000000000) (-397256669/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1639387199/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-79311411/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1506745709/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3375958899/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp109 rp110 h1 h2
  have hx13r : (293407121949275380209/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14673818779106815787/409600000000000000) := imul_nn (293407121949275380209/8192000000000000000) (14673818779106815787/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4614121/1048576) (4623383/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9021/2048) (4631/1048576) (by norm_num) hx13
  have hc13r : (-3069849691/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2985636863/10000000000) := cos_encl2 _ (9021/2048) (isub (-3069849691/10000000000) (-2985636863/10000000000) (imul_py (-1513879021/5000000000) (-23654129/78125000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-42091649/10000000000) (42091649/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2385997521/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4758576577/5000000000) := sin_encl2 _ (9021/2048) (iadd (-2385997521/2500000000) (-4758576577/5000000000) (imul_py (-4765309047/5000000000) (-1191315643/1250000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-1337199/1000000000) (1337199/1000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3069849691/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2985636863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2385997521/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4758576577/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-210733859/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-405819027/5000000000) := imul_px (-210733859/2500000000) (-405819027/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-20965111/80000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-258721473/1000000000) := imul_px (-20965111/80000000) (-258721473/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-496464527/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-208062063/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (392852543/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (788744169/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp112 rp113 h1 h2
  have hx14r : (3773555087398895989/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18872228846251304971/512000000000000000) := imul_nn (3773555087398895989/102400000000000000) (18872228846251304971/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5699015/1048576) (5708345/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2785/512) (4665/1048576) (by norm_num) hx14
  have hc14r : (3306742833/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3340014677/5000000000) := cos_encl2 _ (2785/512) (isub (3306742833/5000000000) (3340014677/5000000000) (imul_nn (332336231/500000000) (1038561/1562500) pt36.1 hd14.1 (by norm_num)) (imul_nx (-16619477/5000000000) (16619477/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3750430527/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3720822713/5000000000) := sin_encl2 _ (2785/512) (iadd (-3750430527/5000000000) (-3720822713/5000000000) (imul_py (-747129021/1000000000) (-747121627/1000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-7392711/2500000000) (7392711/2500000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3306742833/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3340014677/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3750430527/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3720822713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (865729093/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (883502041/5000000000) := imul_nn (865729093/5000000000) (883502041/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1984130817/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-243534547/1250000000) := imul_px (-1984130817/10000000000) (-243534547/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-750864449/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-78404137/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-795639137/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1159532207/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp115 rp116 h1 h2
  have hx15r : (309776570554175490961/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605175171698857331/16000000000000000) := imul_nn (309776570554175490961/8192000000000000000) (605175171698857331/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (30253/262144) (32723/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (123/1024) (1235/262144) (by norm_num) hx15
  have hc15r : (9922190521/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2483397827/2500000000) := cos_encl2 _ (123/1024) (isub (9922190521/10000000000) (2483397827/2500000000) (imul_nn (4963917913/5000000000) (9927946003/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-1129061/2000000000) (1129061/2000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1799219/15625000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1245057567/10000000000) := sin_encl2 _ (123/1024) (iadd (1799219/15625000) (1245057567/10000000000) (imul_nn (599136107/5000000000) (1198285513/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-23386027/5000000000) (23386027/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9922190521/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2483397827/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1799219/15625000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1245057567/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2508265179/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1268927569/5000000000) := imul_nn (2508265179/10000000000) (1268927569/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (58218349/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (318089969/10000000000) := imul_nn (58218349/2000000000) (318089969/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (175740073/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (222423859/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1300186529/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-420721119/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp118 rp119 h1 h2
  have hx16r : (158579598262811687611/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39654257052666708321/1024000000000000000) := imul_nn (158579598262811687611/4096000000000000000) (39654257052666708321/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (8325/8192) (8403/8192) hx16r (by norm_num)
  have hd16 := dtrig _ (2091/2048) (39/8192) (by norm_num) hx16
  have hc16r : (5184518443/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1316440147/2500000000) := cos_encl2 _ (2091/2048) (isub (5184518443/10000000000) (1316440147/2500000000) (imul_nn (1306277477/2500000000) (5225169123/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-8118293/2000000000) (8118293/2000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8501316899/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8551164891/10000000000) := sin_encl2 _ (2091/2048) (iadd (8501316899/10000000000) (8551164891/10000000000) (imul_nn (8526192583/10000000000) (8526289207/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-6218921/2500000000) (6218921/2500000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5184518443/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1316440147/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8501316899/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8551164891/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1268355387/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1302260409/10000000000) := imul_nn (1268355387/10000000000) (1302260409/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1039893213/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2114764487/10000000000) := imul_nn (1039893213/5000000000) (2114764487/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (3025756117/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3526498999/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (779599897/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1273322249/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp121 rp122 h1 h2
  have hx17r : (81023526909956769229/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162085302200163263199/4096000000000000000) := imul_nn (81023526909956769229/2048000000000000000) (162085302200163263199/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (976669/524288) (981731/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3825/2048) (2531/524288) (by norm_num) hx17
  have hc17r : (-118861567/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-287917877/1000000000) := cos_encl2 _ (3825/2048) (isub (-118861567/400000000) (-287917877/1000000000) (imul_py (-2925376017/10000000000) (-365667741/1250000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-23081579/5000000000) (23081579/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4774153263/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1197082807/1250000000) := sin_encl2 _ (3825/2048) (iadd (4774153263/5000000000) (1197082807/1250000000) (imul_nn (9562428777/10000000000) (1912508041/2000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-14122251/10000000000) (14122251/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-118861567/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-287917877/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4774153263/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1197082807/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-712772333/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-683016261/10000000000) := imul_px (-712772333/10000000000) (-683016261/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1132553611/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2297119317/10000000000) := imul_nn (1132553611/5000000000) (2297119317/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (289122973/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1421741369/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (3044707119/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1785220783/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp124 rp125 h1 h2
  have hx18r : (41329064469674071073/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8267763894876645277/204800000000000000) := imul_nn (41329064469674071073/1024000000000000000) (8267763894876645277/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (43601/16384) (43759/16384) hx18r (by norm_num)
  have hd18 := dtrig _ (1365/512) (79/16384) (by norm_num) hx18
  have hc18r : (-557022709/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8868106833/10000000000) := cos_encl2 _ (1365/512) (isub (-557022709/625000000) (-8868106833/10000000000) (imul_py (-8890286763/10000000000) (-4445091707/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-22076581/10000000000) (22076581/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (2267797487/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (577672771/1250000000) := sin_encl2 _ (1365/512) (iadd (2267797487/5000000000) (577672771/1250000000) (imul_nn (2289230979/5000000000) (286157199/625000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-5358373/1250000000) (5358373/1250000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-557022709/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8868106833/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (2267797487/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (577672771/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-129817589/625000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1021780453/5000000000) := imul_px (-129817589/625000000) (-1021780453/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (8361437/80000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (107704171/1000000000) := imul_nn (8361437/80000000) (107704171/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (5897559/250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (99990229/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (511235843/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1161870819/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp127 rp128 h1 h2
  have hx19r : (336817319265720596109/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21056051194898015653/512000000000000000) := imul_nn (336817319265720596109/8192000000000000000) (21056051194898015653/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1790863/524288) (1796209/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3503/1024) (2673/524288) (by norm_num) hx19
  have hc19r : (-4813263057/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4799145051/5000000000) := cos_encl2 _ (3503/1024) (isub (-4813263057/5000000000) (-4799145051/5000000000) (imul_py (-9612470573/10000000000) (-9612345643/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-14055541/10000000000) (14055541/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2805891691/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-676960129/2500000000) := sin_encl2 _ (3503/1024) (iadd (-2805891691/10000000000) (-676960129/2500000000) (imul_py (-2756884019/10000000000) (-689212047/2500000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-6125959/1250000000) (6125959/1250000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4813263057/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4799145051/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2805891691/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-676960129/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2183222341/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-430384373/2000000000) := imul_px (-2183222341/10000000000) (-430384373/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-63635473/1000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-24283747/400000000) := imul_px (-63635473/1000000000) (-24283747/400000000) hp19 hs19 (by norm_num)
  have hS19 : (-1947319981/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1352000033/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1726766007/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4040389601/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp130 rp131 h1 h2
  have hx20r : (342684810504006828159/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171382847637801530383/4096000000000000000) := imul_nn (342684810504006828159/8192000000000000000) (171382847637801530383/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4333267/1048576) (4344109/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4237/1024) (5421/1048576) (by norm_num) hx20
  have hc20r : (-2739585343/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-337019409/625000000) := cos_encl2 _ (4237/1024) (isub (-2739585343/5000000000) (-337019409/625000000) (imul_py (-5435776937/10000000000) (-5435704293/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-43393749/10000000000) (43393749/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1052711353/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8365374149/10000000000) := sin_encl2 _ (4237/1024) (iadd (-1052711353/1250000000) (-8365374149/10000000000) (imul_py (-2098397143/2500000000) (-8393476401/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-7025563/2500000000) (7025563/2500000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2739585343/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-337019409/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1052711353/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8365374149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1210927181/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-47114579/400000000) := imul_px (-1210927181/10000000000) (-47114579/400000000) hp20 hc20 (by norm_num)
  have hi20 : (-1861240489/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-913641467/5000000000) := imul_px (-1861240489/10000000000) (-913641467/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1579123581/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-632466127/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (63691661/400000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2213106667/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp133 rp134 h1 h2
  have hx21r : (348265966173512324071/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1088588025873566393/25600000000000000) := imul_nn (348265966173512324071/8192000000000000000) (1088588025873566393/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5047655/1048576) (5058201/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9869/2048) (5273/1048576) (by norm_num) hx21
  have hc21r : (1012561003/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (139072443/1250000000) := cos_encl2 _ (9869/2048) (isub (1012561003/10000000000) (139072443/1250000000) (imul_nn (212512711/2000000000) (33205531/312500000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-6250319/1250000000) (6250319/1250000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-497436483/500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4968958559/5000000000) := sin_encl2 _ (9869/2048) (iadd (-497436483/500000000) (-4968958559/5000000000) (imul_py (-2485846563/2500000000) (-4971630263/5000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-333963/625000000) (333963/625000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1012561003/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (139072443/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-497436483/500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4968958559/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (107882589/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (239914673/10000000000) := imul_nn (107882589/5000000000) (239914673/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2145326359/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2117656567/10000000000) := imul_px (-2145326359/10000000000) (-2117656567/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-45976281/156250000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-457989967/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-276517417/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (954501/100000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp136 rp137 h1 h2
  have hx22r : (353587437282003254843/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176835447714227216517/4096000000000000000) := imul_nn (353587437282003254843/8192000000000000000) (176835447714227216517/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5728803/1048576) (5739997/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (175/32) (5597/1048576) (by norm_num) hx22
  have hc22r : (6823871249/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6901615497/10000000000) := cos_encl2 _ (175/32) (isub (6823871249/10000000000) (6901615497/10000000000) (imul_nn (686269449/1000000000) (107231129/156250000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-38823241/10000000000) (38823241/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-228437919/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7236646531/10000000000) := sin_encl2 _ (175/32) (iadd (-228437919/312500000) (-7236646531/10000000000) (imul_py (-7273381777/10000000000) (-3636639081/5000000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-36631631/10000000000) (36631631/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6823871249/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6901615497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-228437919/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7236646531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (710070649/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (726885389/5000000000) := imul_nn (710070649/5000000000) (726885389/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1539796571/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1506045501/10000000000) := imul_px (-1539796571/10000000000) (-1506045501/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-761170343/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-836179057/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-418566281/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1410595401/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (863927/4194304) := rpow_mid 23 (by norm_num) rp139 rp140 h1 h2
  have hx23r : (179336159427121706273/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179378488599142058823/4096000000000000000) := imul_nn (179336159427121706273/4096000000000000000) (179378488599142058823/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1594917/262144) (1597659/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12471/2048) (1371/262144) (by norm_num) hx23
  have hc23r : (9802529311/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9822811207/10000000000) := cos_encl2 _ (12471/2048) (isub (9802529311/10000000000) (9822811207/10000000000) (imul_nn (4906301579/5000000000) (122659217/125000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-10073847/10000000000) (10073847/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1977504309/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1874837713/10000000000) := sin_encl2 _ (12471/2048) (iadd (-1977504309/10000000000) (-1874837713/10000000000) (imul_py (-1926184183/10000000000) (-1926157839/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-25660063/5000000000) (25660063/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9802529311/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9822811207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1977504309/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1874837713/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (997253267/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (505816449/2500000000) := imul_nn (997253267/5000000000) (505816449/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-203659459/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-381470531/10000000000) := imul_px (-203659459/5000000000) (-381470531/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (59020731/1250000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1187086739/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2500150323/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-448016483/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1691193/8388608) := rpow_mid 24 (by norm_num) rp142 rp143 h1 h2
  have hx24r : (363540755707223791391/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181813281580426959187/4096000000000000000) := imul_nn (363540755707223791391/8192000000000000000) (181813281580426959187/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (414251/1048576) (425429/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (205/512) (5589/1048576) (by norm_num) hx24
  have hc24r : (2297045437/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (461493179/500000000) := cos_encl2 _ (205/512) (isub (2297045437/2500000000) (461493179/500000000) (imul_nn (1151119657/1250000000) (1151136009/1250000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-5193877/2500000000) (5193877/2500000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1924320211/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3946866251/10000000000) := sin_encl2 _ (205/512) (iadd (1924320211/5000000000) (3946866251/10000000000) (imul_nn (974431413/2500000000) (3897781021/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-4908523/1000000000) (4908523/1000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (2297045437/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (461493179/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1924320211/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (3946866251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (914767639/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (930397551/5000000000) := imul_nn (914767639/5000000000) (930397551/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (1915837/25000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (397855793/5000000000) := imul_nn (1915837/25000000) (397855793/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (1150850563/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3047881841/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1733815523/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-498177173/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3313519/16777216) := rpow_mid 25 (by norm_num) rp145 rp146 h1 h2
  have hx25r : (46026303060298785137/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (184148667064936284691/4096000000000000000) := imul_nn (46026303060298785137/1024000000000000000) (184148667064936284691/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (253037/262144) (255891/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (497/512) (1427/262144) (by norm_num) hx25
  have hc25r : (700273173/1250000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (284605941/500000000) := cos_encl2 _ (497/512) (isub (700273173/1250000000) (284605941/500000000) (imul_nn (2823555133/5000000000) (2823596969/5000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-22462441/5000000000) (22462441/5000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8221966667/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (828357077/1000000000) := sin_encl2 _ (497/512) (iadd (8221966667/10000000000) (828357077/1000000000) (imul_nn (412635379/500000000) (8252829857/10000000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-30740913/10000000000) (30740913/10000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (700273173/1250000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (284605941/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8221966667/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (828357077/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (1092611433/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (1124199859/10000000000) := imul_nn (1092611433/10000000000) (1124199859/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (400888857/2500000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (163601453/1000000000) := imul_nn (400888857/2500000000) (163601453/1000000000) hp25 hs25 (by norm_num)
  have hS25 : (3394312559/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (41720817/100000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-26052019/2000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (79957523/1250000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3248675/16777216) := rpow_mid 26 (by norm_num) rp148 rp149 h1 h2
  have hx26r : (372696921080707247967/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (186392444843722394629/4096000000000000000) := imul_nn (372696921080707247967/8192000000000000000) (186392444843722394629/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1585921/1048576) (1597695/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3109/2048) (5887/1048576) (by norm_num) hx26
  have hc26r : (470981803/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (583119661/10000000000) := cos_encl2 _ (3109/2048) (isub (470981803/10000000000) (583119661/10000000000) (imul_nn (263523289/5000000000) (263527443/5000000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-2242591/400000000) (2242591/400000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9982984581/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4994530017/5000000000) := sin_encl2 _ (3109/2048) (iadd (9982984581/10000000000) (4994530017/5000000000) (imul_nn (156030369/156250000) (9986100999/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_px (-591807/2000000000) (591807/2000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (470981803/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (583119661/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9982984581/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (4994530017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (90045637/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (112913029/10000000000) := imul_nn (90045637/10000000000) (112913029/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (477154427/2500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (967121411/5000000000) := imul_nn (477154427/2500000000) (967121411/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (871089549/2500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4284994729/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1778357613/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1286951503/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-16607493/78125000) (-1714957549/10000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (4966506487/2000000000) (4493726107/1250000000) hT hI26 (by norm_num)
  have e3 := icmul (1170593281/5000000000) (1467869377/5000000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (25047959893/10000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (37170590061/10000000000) := iadd (25047959893/10000000000) (37170590061/10000000000) (iadd (22706773331/10000000000) (34234851307/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9730937949/2000000000) (14962174283/2500000000) hT hS26 (by norm_num)
  have f2 := imul_py (-255379439/2000000000) (-875285387/10000000000) hM hI26 (by norm_num)
  have f3 := icmul (6203007551/1250000000) (12572578343/2500000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (-2376057/31250000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (11501533919/10000000000) := isub (-2376057/31250000) (11501533919/10000000000) (isub (12382493783/2500000000) (61125594327/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (129/256) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (1/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-7001931/1250000000) (-5539917/1250000000) hM hr26 (by norm_num)
  have u2 := imul_nn (16657157/6250000) (2701564883/1000000000) hT hi26 (by norm_num)
  have hY := iadd (3324429469/1250000000) (13485664747/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1257374323/10000000000) (394265227/2500000000) hT hr26 (by norm_num)
  have v2 := imul_py (-38382631/400000000) (-469698889/5000000000) hM hi26 (by norm_num)
  have hYI := isub (2196772101/10000000000) (2536626683/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-100769043/400000000) (-1240081787/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1953301573397/10000000000) (-1952341940551/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1090917587/10000000000) (2182350159/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-22055319721/10000000000) (-17579987367/10000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (104107231/5000000000) (211059757/5000000000) hwi hi26 (by norm_num)
  have hZ := iadd (-21847105259/10000000000) (-17157867853/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2455809/2500000000) (24641577/10000000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-75563190951/2000000000) (-18631371999/500000000) hw hi26 (by norm_num)
  have hZI := isub (23289828951/625000000) (94460149083/2500000000) g3 g4 (by norm_num)
  have hPR2 : (2873068093/2500000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (23817879019/10000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-41715069/500000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (5807087711/5000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2873068093/2500000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 26 σ t (129/256) (65/128) (57209/4096) (3248675/16777216) (2873068093/2500000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (57209/4096) ≤ t) (h4 : t ≤ (114445/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57209/4096) ≤ t ∧ t ≤ (114445/8192) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19827128526300315963/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (7932722907928464713/819200000000000000) := imul_nn (19827128526300315963/2048000000000000000) (7932722907928464713/819200000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3563091/1048576) (3565997/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3481/1024) (1453/1048576) (by norm_num) hx2
  have hc2r : (-9673010733/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4832967569/5000000000) := cos_encl2 _ (3481/1024) (isub (-9673010733/10000000000) (-4832967569/5000000000) (imul_py (-4834738789/5000000000) (-9669468293/10000000000) pt150.1 hd2.1 (by norm_num)) (imul_nx (-706631/2000000000) (706631/2000000000) pt150.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-640786159/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2536344413/10000000000) := sin_encl2 _ (3481/1024) (iadd (-640786159/2500000000) (-2536344413/10000000000) (imul_py (-2549745749/10000000000) (-25497433/100000000) pt150.2 hd2.1 (by norm_num)) (imul_nx (-13398887/10000000000) (13398887/10000000000) pt150.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9673010733/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4832967569/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-640786159/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2536344413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6839853097/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3408182883/5000000000) := imul_px (-6839853097/10000000000) (-3408182883/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1812417381/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-357723303/2000000000) := imul_px (-1812417381/10000000000) (-357723303/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3160146903/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1591817117/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1812417381/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-357723303/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31425255211180293101/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (25146136675344718111/1638400000000000000) := imul_nn (31425255211180293101/2048000000000000000) (25146136675344718111/1638400000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (22757/8192) (22787/8192) hx3r (by norm_num)
  have hd3 := dtrig _ (5693/2048) (15/8192) (by norm_num) hx3
  have hc3r : (-9359066903/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9346088627/10000000000) := cos_encl2 _ (5693/2048) (isub (-9359066903/10000000000) (-9346088627/10000000000) (imul_py (-1870517121/2000000000) (-374102797/400000000) pt151.1 hd3.1 (by norm_num)) (imul_px (-3240649/5000000000) (3240649/5000000000) pt151.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3522521849/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (444597247/1250000000) := sin_encl2 _ (5693/2048) (iadd (3522521849/10000000000) (444597247/1250000000) (imul_nn (707929389/2000000000) (44245661/125000000) pt151.2 hd3.1 (by norm_num)) (imul_nx (-2140637/1250000000) (2140637/1250000000) pt151.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9359066903/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9346088627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3522521849/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (444597247/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5403461373/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5372858297/10000000000) := imul_px (-5403461373/10000000000) (-5372858297/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (405003879/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1026753661/5000000000) := imul_nn (405003879/2000000000) (1026753661/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-224331447/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-2189224063/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (106301007/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (264890807/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39654257052627234111/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1586544581584676671/81920000000000000) := imul_nn (39654257052627234111/2048000000000000000) (1586544581584676671/81920000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (537737/1048576) (542583/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1055/2048) (2423/1048576) (by norm_num) hx4
  have hc4r : (8690846507/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1089204721/1250000000) := cos_encl2 _ (1055/2048) (isub (8690846507/10000000000) (1089204721/1250000000) (imul_nn (217555763/250000000) (1740450751/2000000000) pt152.1 hd4.1 (by norm_num)) (imul_px (-11384013/10000000000) (11384013/10000000000) pt152.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2453208193/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (309165441/625000000) := sin_encl2 _ (1055/2048) (iadd (2453208193/5000000000) (309165441/625000000) (imul_nn (615815643/1250000000) (2463269149/5000000000) pt152.2 hd4.1 (by norm_num)) (imul_px (-10054379/5000000000) (10054379/5000000000) pt152.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8690846507/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1089204721/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2453208193/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (309165441/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2160977037/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4356819923/10000000000) := imul_nn (2160977037/5000000000) (4356819923/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (243995867/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1236662059/5000000000) := imul_nn (243995867/1000000000) (1236662059/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (519659901/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (108379793/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (663140171/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (109528597/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (92074333532389050903/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (3683842437772448611/163840000000000000) := imul_nn (92074333532389050903/4096000000000000000) (3683842437772448611/163840000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3805835/1048576) (3811701/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7439/2048) (2933/1048576) (by norm_num) hx5
  have hc5r : (-4416532673/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8806666731/10000000000) := cos_encl2 _ (7439/2048) (isub (-4416532673/5000000000) (-8806666731/10000000000) (imul_py (-8819883291/10000000000) (-4409924393/5000000000) pt153.1 hd5.1 (by norm_num)) (imul_nx (-2636411/2000000000) (2636411/2000000000) pt153.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2368691397/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4688023693/10000000000) := sin_encl2 _ (7439/2048) (iadd (-2368691397/5000000000) (-4688023693/10000000000) (imul_py (-2356356231/5000000000) (-188507761/400000000) pt153.2 hd5.1 (by norm_num)) (imul_nx (-6167583/2500000000) (6167583/2500000000) pt153.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4416532673/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8806666731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2368691397/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4688023693/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-790053689/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-782755353/2000000000) := imul_px (-790053689/2000000000) (-782755353/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-423724563/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-416681561/2000000000) := imul_px (-423724563/2000000000) (-416681561/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1871628841/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-349236181/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (533937869/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (8185089/125000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102504767475014365289/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (8202316498236264421/327680000000000000) := imul_nn (102504767475014365289/4096000000000000000) (8202316498236264421/327680000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3238013/524288) (3241347/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12655/2048) (1667/524288) (by norm_num) hx6
  have hc6r : (9942632557/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9949283503/10000000000) := cos_encl2 _ (12655/2048) (isub (9942632557/10000000000) (9949283503/10000000000) (imul_nn (2486483223/2500000000) (155405987/156250000) pt154.1 hd6.1 (by norm_num)) (imul_nx (-660067/2000000000) (660067/2000000000) pt154.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-106961163/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-251589719/2500000000) := sin_encl2 _ (12655/2048) (iadd (-106961163/1000000000) (-251589719/2500000000) (imul_py (-1037987877/10000000000) (-1037982629/10000000000) pt154.2 hd6.1 (by norm_num)) (imul_px (-31623753/10000000000) (31623753/10000000000) pt154.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9942632557/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9949283503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-106961163/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-251589719/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (161230029/400000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1015444829/2500000000) := imul_nn (161230029/400000000) (1015444829/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-436667263/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-203989323/5000000000) := imul_px (-436667263/10000000000) (-203989323/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (539780471/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2315598411/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (48635303/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (123414237/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (111323573717251968211/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (11134984350436863339/409600000000000000) := imul_nn (111323573717251968211/4096000000000000000) (11134984350436863339/409600000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1072621/524288) (1076243/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4197/2048) (1811/524288) (by norm_num) hx7
  have hc7r : (-463532211/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2286985093/5000000000) := cos_encl2 _ (4197/2048) (isub (-463532211/1000000000) (-2286985093/5000000000) (imul_py (-1151164971/2500000000) (-1151158103/2500000000) pt155.1 hd7.1 (by norm_num)) (imul_px (-15331113/5000000000) (15331113/5000000000) pt155.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1107601883/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2223169733/2500000000) := sin_encl2 _ (4197/2048) (iadd (1107601883/1250000000) (2223169733/2500000000) (imul_nn (8876720519/10000000000) (8876773477/10000000000) pt155.2 hd7.1 (by norm_num)) (imul_nx (-3181091/2000000000) (3181091/2000000000) pt155.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-463532211/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2286985093/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1107601883/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2223169733/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1751987741/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1715706379/10000000000) := imul_px (-1751987741/10000000000) (-1715706379/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1661855709/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3361117977/10000000000) := imul_nn (1661855709/5000000000) (3361117977/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (407134143/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (9373313/156250000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (427622753/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3607946451/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (118962771157908247309/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (47596337447530160303/1638400000000000000) := imul_nn (118962771157908247309/4096000000000000000) (47596337447530160303/1638400000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4100877/1048576) (4108531/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8017/2048) (3827/1048576) (by norm_num) hx8
  have hc8r : (-7183967073/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7132950743/10000000000) := cos_encl2 _ (8017/2048) (isub (-7183967073/10000000000) (-7132950743/10000000000) (imul_py (-7158482747/10000000000) (-7158435069/10000000000) pt156.1 hd8.1 (by norm_num)) (imul_nx (-12742163/5000000000) (12742163/5000000000) pt156.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-700868501/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6956385707/10000000000) := sin_encl2 _ (8017/2048) (iadd (-700868501/1000000000) (-6956385707/10000000000) (imul_py (-1745639653/2500000000) (-1396502421/2000000000) pt156.2 hd8.1 (by norm_num)) (imul_nx (-13063199/5000000000) (13063199/5000000000) pt156.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7183967073/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7132950743/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-700868501/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6956385707/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-158744809/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-250147623/1000000000) := imul_px (-158744809/625000000) (-250147623/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2477945351/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-24395561/100000000) := imul_px (-2477945351/10000000000) (-24395561/100000000) hp8 hs8 (by norm_num)
  have hS8 : (-2132782801/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-950792099/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (943036673/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1168390351/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31425255211193565589/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (50292273350669133679/1638400000000000000) := imul_nn (31425255211193565589/1024000000000000000) (50292273350669133679/1638400000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (22757/4096) (22787/4096) hx9r (by norm_num)
  have hd9 := dtrig _ (5693/1024) (15/4096) (by norm_num) hx9
  have hc9r : (7469874487/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7518418257/10000000000) := cos_encl2 _ (5693/1024) (isub (7469874487/10000000000) (7518418257/10000000000) (imul_nn (1498824249/2000000000) (7494171499/10000000000) pt157.1 hd9.1 (by norm_num)) (imul_nx (-12123379/5000000000) (12123379/5000000000) pt157.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6648425789/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3296746219/5000000000) := sin_encl2 _ (5693/1024) (iadd (-6648425789/10000000000) (-3296746219/5000000000) (imul_py (-6620981313/10000000000) (-3310468457/5000000000) pt157.2 hd9.1 (by norm_num)) (imul_px (-6861119/2500000000) (6861119/2500000000) pt157.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7469874487/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7518418257/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6648425789/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3296746219/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (30858467/125000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (501228123/2000000000) := imul_nn (30858467/125000000) (501228123/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2216142987/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2179046721/10000000000) := imul_px (-2216142987/10000000000) (-2179046721/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (335894559/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (604556417/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-636553157/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-101065637/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13172859058504282999/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (26351935096780567941/819200000000000000) := imul_nn (13172859058504282999/409600000000000000) (26351935096780567941/819200000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (390135/524288) (394249/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (383/512) (2057/524288) (by norm_num) hx10
  have hc10r : (7303444157/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1839218847/2500000000) := cos_encl2 _ (383/512) (isub (7303444157/10000000000) (1839218847/2500000000) (imul_nn (7330131563/10000000000) (3665093991/5000000000) pt158.1 hd10.1 (by norm_num)) (imul_px (-13343703/5000000000) (13343703/5000000000) pt158.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3386636039/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1707710797/2500000000) := sin_encl2 _ (383/512) (iadd (3386636039/5000000000) (1707710797/2500000000) (imul_nn (212563483/312500000) (680208381/1000000000) pt158.2 hd10.1 (by norm_num)) (imul_px (-14379689/5000000000) (14379689/5000000000) pt158.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7303444157/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1839218847/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3386636039/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1707710797/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2288870887/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (46528987/200000000) := imul_nn (2288870887/10000000000) (46528987/200000000) hp10 hc10 (by norm_num)
  have hi10 : (2122717027/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (432020657/2000000000) := imul_nn (2122717027/10000000000) (432020657/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (1312382723/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2931005767/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (849610713/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (229889383/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68590595330734200853/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (54885424899102330807/1638400000000000000) := imul_nn (68590595330734200853/2048000000000000000) (54885424899102330807/1638400000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1088197/524288) (1092411/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4259/2048) (2107/524288) (by norm_num) hx11
  have hc11r : (-2453168381/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1209025677/2500000000) := cos_encl2 _ (4259/2048) (isub (-2453168381/5000000000) (-1209025677/2500000000) (imul_py (-1217809851/2500000000) (-2435600033/5000000000) pt159.1 hd11.1 (by norm_num)) (imul_px (-17548679/5000000000) (17548679/5000000000) pt159.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2178420379/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2188226239/2500000000) := sin_encl2 _ (4259/2048) (iadd (2178420379/2500000000) (2188226239/2500000000) (imul_nn (8733257973/10000000000) (8733328499/10000000000) pt159.2 hd11.1 (by norm_num)) (imul_nx (-19576457/10000000000) (19576457/10000000000) pt159.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2453168381/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1209025677/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2178420379/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2188226239/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1479316793/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1444544911/10000000000) := imul_px (-1479316793/10000000000) (-1444544911/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (81336829/312500000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (263910121/1000000000) := imul_nn (81336829/312500000) (263910121/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (1145448653/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (185807607/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3452389241/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (6061677/16000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (142159024527668087167/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (56877028307017971877/1638400000000000000) := imul_nn (142159024527668087167/4096000000000000000) (56877028307017971877/1638400000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3450633/1048576) (3459319/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1687/512) (4343/1048576) (by norm_num) hx12
  have hc12r : (-4944503307/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-617266897/625000000) := cos_encl2 _ (1687/512) (isub (-4944503307/5000000000) (-617266897/625000000) (imul_py (-9882680867/10000000000) (-9882596099/10000000000) pt160.1 hd12.1 (by norm_num)) (imul_nx (-6325747/10000000000) (6325747/10000000000) pt160.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-392055881/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-92896631/625000000) := sin_encl2 _ (1687/512) (iadd (-392055881/2500000000) (-92896631/625000000) (imul_py (-1527291361/10000000000) (-1527278259/10000000000) pt160.2 hd12.1 (by norm_num)) (imul_nx (-40932163/10000000000) (40932163/10000000000) pt160.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4944503307/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-617266897/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-392055881/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-92896631/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2854712033/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2823492033/10000000000) := imul_px (-2854712033/10000000000) (-2823492033/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-45270741/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-424926233/10000000000) := imul_px (-45270741/1000000000) (-424926233/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-85463169/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1337031177/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2999681831/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (840905473/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (146738187790963408191/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (5870912584295756027/163840000000000000) := imul_nn (146738187790963408191/4096000000000000000) (5870912584295756027/163840000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4622985/1048576) (4631927/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4519/1024) (4471/1048576) (by norm_num) hx13
  have hc13r : (-1494643109/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-581554621/2000000000) := cos_encl2 _ (4519/1024) (isub (-1494643109/5000000000) (-581554621/2000000000) (imul_py (-368567883/1250000000) (-2948516259/10000000000) pt161.1 hd13.1 (by norm_num)) (imul_nx (-20371577/5000000000) (20371577/5000000000) pt161.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-597999653/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9542763129/10000000000) := sin_encl2 _ (4519/1024) (iadd (-597999653/625000000) (-9542763129/10000000000) (imul_py (-477771111/500000000) (-9555335357/10000000000) pt161.2 hd13.1 (by norm_num)) (imul_nx (-3143057/2500000000) (3143057/2500000000) pt161.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1494643109/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-581554621/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-597999653/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9542763129/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-829079271/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-798430729/10000000000) := imul_px (-829079271/10000000000) (-798430729/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2653685623/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2620299127/10000000000) := imul_px (-2653685623/10000000000) (-2620299127/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2538342651/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1067730953/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (21624763/625000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (148664553/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1887222884623820411/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (7550672902198012891/204800000000000000) := imul_nn (1887222884623820411/51200000000000000) (7550672902198012891/204800000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2854163/524288) (2858733/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5579/1024) (2285/524288) (by norm_num) hx14
  have hc14r : (3339914259/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1686126167/2500000000) := cos_encl2 _ (5579/1024) (isub (3339914259/5000000000) (1686126167/2500000000) (imul_nn (3356067359/5000000000) (1678049617/2500000000) pt162.1 hd14.1 (by norm_num)) (imul_nx (-161531/50000000) (161531/50000000) pt162.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7441837057/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3691629609/5000000000) := sin_encl2 _ (5579/1024) (iadd (-7441837057/10000000000) (-3691629609/5000000000) (imul_py (-3706291669/5000000000) (-7412512937/10000000000) pt162.2 hd14.1 (by norm_num)) (imul_px (-29253719/10000000000) (29253719/10000000000) pt162.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3339914259/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1686126167/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7441837057/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3691629609/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (353389793/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (360509133/2000000000) := imul_nn (353389793/2000000000) (360509133/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-994457843/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-195302053/1000000000) := imul_px (-994457843/5000000000) (-195302053/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-385696843/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-332916241/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-821459739/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-241939553/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (154924843954802612639/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (242127191613472451/6400000000000000) := imul_nn (154924843954802612639/4096000000000000000) (242127191613472451/6400000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (130371/1048576) (139965/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (33/256) (4797/1048576) (by norm_num) hx15
  have hc15r : (7928837/8000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4961455867/5000000000) := cos_encl2 _ (33/256) (isub (7928837/8000000) (4961455867/5000000000) (imul_nn (77475993/78125000) (61981443/62500000) pt163.1 hd15.1 (by norm_num)) (imul_px (-2940427/5000000000) (2940427/5000000000) pt163.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (6200569/50000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1330863637/10000000000) := sin_encl2 _ (33/256) (iadd (6200569/50000000) (1330863637/10000000000) (imul_nn (160685249/1250000000) (257099089/2000000000) pt163.2 hd15.1 (by norm_num)) (imul_px (-354439/78125000) (354439/78125000) pt163.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (7928837/8000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4961455867/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (6200569/50000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1330863637/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (633023081/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1281043123/5000000000) := imul_nn (633023081/2500000000) (1281043123/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (158413277/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (343627709/10000000000) := imul_nn (158413277/5000000000) (343627709/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (880349319/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (445834001/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-331523231/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-108258757/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79308514105280955989/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (15865445815841708241/409600000000000000) := imul_nn (79308514105280955989/2048000000000000000) (15865445815841708241/409600000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (537737/524288) (542583/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1055/1024) (2423/524288) (by norm_num) hx16
  have hc16r : (5106162499/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1296367677/2500000000) := cos_encl2 _ (1055/1024) (isub (5106162499/10000000000) (1296367677/2500000000) (imul_nn (2572894563/5000000000) (5145844081/10000000000) pt164.1 hd16.1 (by norm_num)) (imul_px (-39626627/10000000000) (39626627/10000000000) pt164.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8550524163/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2149544707/2500000000) := sin_encl2 _ (1055/1024) (iadd (8550524163/10000000000) (2149544707/2500000000) (imul_nn (8574305711/10000000000) (53589983/62500000) pt164.2 hd16.1 (by norm_num)) (imul_px (-5945387/2500000000) (5945387/2500000000) pt164.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5106162499/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1296367677/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8550524163/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2149544707/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1262789133/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (162046037/1250000000) := imul_nn (1262789133/10000000000) (162046037/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (2114603481/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (537386433/2500000000) := imul_nn (2114603481/10000000000) (537386433/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (3023487771/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3525538301/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (788510557/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (320868919/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40521325550014571171/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (64849420232123213679/1638400000000000000) := imul_nn (40521325550014571171/1024000000000000000) (64849420232123213679/1638400000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (981501/524288) (986627/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (961/512) (2563/524288) (by norm_num) hx17
  have hc17r : (-61211519/200000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-593463137/2000000000) := cos_encl2 _ (961/512) (isub (-61211519/200000000) (-593463137/2000000000) (imul_py (-120558553/400000000) (-301392781/1000000000) pt165.1 hd17.1 (by norm_num)) (imul_px (-372897/80000000) (372897/80000000) pt165.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4760070779/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4774861613/5000000000) := sin_encl2 _ (961/512) (iadd (4760070779/5000000000) (4774861613/5000000000) (imul_nn (381395017/400000000) (9534989359/10000000000) pt165.2 hd17.1 (by norm_num)) (imul_nx (-14733867/10000000000) (14733867/10000000000) pt165.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-61211519/200000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-593463137/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4760070779/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4774861613/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-148459829/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-5694067/80000000) := imul_px (-148459829/2000000000) (-5694067/80000000) hp17 hc17 (by norm_num)
  have hi17 : (285444877/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (579037369/2500000000) := imul_nn (285444877/1250000000) (579037369/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (1140594313/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1406889963/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (3072069573/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (56244143/156250000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20669409737178483727/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3307885958325290317/81920000000000000) := imul_nn (20669409737178483727/512000000000000000) (3307885958325290317/81920000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1400281/524288) (1405479/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (685/256) (2599/524288) (by norm_num) hx18
  have hc18r : (-1119604919/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-445609963/500000000) := cos_encl2 _ (685/256) (isub (-1119604919/1250000000) (-445609963/500000000) (imul_py (-2233643549/2500000000) (-279202013/312500000) pt166.1 hd18.1 (by norm_num)) (imul_px (-5566289/2500000000) (5566289/2500000000) pt166.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (2223566693/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2267884751/5000000000) := sin_encl2 _ (685/256) (iadd (2223566693/5000000000) (2267884751/5000000000) (imul_nn (89828477/200000000) (2245739519/5000000000) pt166.2 hd18.1 (by norm_num)) (imul_nx (-1384077/312500000) (1384077/312500000) pt166.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1119604919/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-445609963/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (2223566693/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2267884751/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-2111148491/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1038520263/5000000000) := imul_px (-2111148491/10000000000) (-1038520263/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (1036430627/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1069091737/10000000000) := imul_nn (1036430627/10000000000) (1069091737/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (34008027/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (3683697/50000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (20542501/50000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4668716889/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (168448409559079032291/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (8424407974270144213/204800000000000000) := imul_nn (168448409559079032291/4096000000000000000) (8424407974270144213/204800000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1796015/524288) (1801297/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3513/1024) (2641/524288) (by norm_num) hx19
  have hc19r : (-1199931177/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2392652219/2500000000) := cos_encl2 _ (3513/1024) (isub (-1199931177/1250000000) (-2392652219/2500000000) (imul_py (-9585089951/10000000000) (-9584968341/10000000000) pt167.1 hd19.1 (by norm_num)) (imul_nx (-2871893/2000000000) (2871893/2000000000) pt167.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2898905901/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2802303637/10000000000) := sin_encl2 _ (3513/1024) (iadd (-2898905901/10000000000) (-2802303637/10000000000) (imul_py (-2850622853/10000000000) (-570117337/2000000000) pt167.2 hd19.1 (by norm_num)) (imul_nx (-6035381/1250000000) (6035381/1250000000) pt167.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1199931177/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2392652219/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2898905901/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2802303637/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1101133133/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1085268943/5000000000) := imul_px (-1101133133/5000000000) (-1085268943/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-41565943/625000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-635540151/10000000000) := imul_px (-41565943/625000000) (-635540151/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-2032226131/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-716899243/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (430430639/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2016588369/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (171382847637696380241/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (68569316009397808543/1638400000000000000) := imul_nn (171382847637696380241/4096000000000000000) (68569316009397808543/1638400000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1085905/262144) (1088559/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (4247/1024) (1327/262144) (by norm_num) hx20
  have hc20r : (-5396306303/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5310725913/10000000000) := cos_encl2 _ (4247/1024) (isub (-5396306303/10000000000) (-5310725913/10000000000) (imul_py (-1070710081/2000000000) (-5353481811/10000000000) pt168.1 hd20.1 (by norm_num)) (imul_nx (-21377949/5000000000) (21377949/5000000000) pt168.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8473371479/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1052382851/1250000000) := sin_encl2 _ (4247/1024) (iadd (-8473371479/10000000000) (-1052382851/1250000000) (imul_py (-8446271253/10000000000) (-4223081517/5000000000) pt168.2 hd20.1 (by norm_num)) (imul_nx (-13550113/5000000000) (13550113/5000000000) pt168.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5396306303/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5310725913/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8473371479/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1052382851/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-603325781/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-586849183/5000000000) := imul_px (-603325781/5000000000) (-586849183/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1894704703/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-465164293/2500000000) := imul_px (-1894704703/10000000000) (-465164293/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-3238877693/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-651874213/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1548740409/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1086259783/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (174174084139665415529/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (435537962981699753/10240000000000000) := imul_nn (174174084139665415529/4096000000000000000) (435537962981699753/10240000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5058177/1048576) (5069183/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4945/1024) (5503/1048576) (by norm_num) hx21
  have hc21r : (222467639/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1216601557/10000000000) := cos_encl2 _ (4945/1024) (isub (222467639/2000000000) (1216601557/10000000000) (imul_nn (1164461857/10000000000) (232895579/2000000000) pt169.1 hd21.1 (by norm_num)) (imul_nx (-26061831/5000000000) (26061831/5000000000) pt169.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-621129963/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2481430027/2500000000) := sin_encl2 _ (4945/1024) (iadd (-621129963/625000000) (-2481430027/2500000000) (imul_py (-4965984073/5000000000) (-993183137/1000000000) pt169.2 hd21.1 (by norm_num)) (imul_px (-3055631/5000000000) (3055631/5000000000) pt169.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (222467639/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1216601557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-621129963/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2481430027/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (239862297/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (132742197/5000000000) := imul_nn (239862297/10000000000) (132742197/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-33885439/156250000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2140361661/10000000000) := imul_px (-33885439/156250000) (-2140361661/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-749753849/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1171006229/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-619927687/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (6431581/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (176835447714121951957/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (70750870714939026357/1638400000000000000) := imul_nn (176835447714121951957/4096000000000000000) (70750870714939026357/1638400000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2869549/524288) (2875091/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (2805/512) (2771/524288) (by norm_num) hx22
  have hc22r : (6895310469/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6971578699/10000000000) := cos_encl2 _ (2805/512) (isub (6895310469/10000000000) (6971578699/10000000000) (imul_nn (6933396163/10000000000) (1386698601/2000000000) pt170.1 hd22.1 (by norm_num)) (imul_nx (-19042847/5000000000) (19042847/5000000000) pt170.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3621330951/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-896158823/1250000000) := sin_encl2 _ (2805/512) (iadd (-3621330951/5000000000) (-896158823/1250000000) (imul_py (-7206016567/10000000000) (-7205915919/10000000000) pt170.2 hd22.1 (by norm_num)) (imul_px (-7329067/2000000000) (7329067/2000000000) pt170.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6895310469/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6971578699/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3621330951/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-896158823/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (726220309/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (11890773/80000000) := imul_nn (726220309/5000000000) (11890773/80000000) hp22 hc22 (by norm_num)
  have hi22 : (-1544141799/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-151014807/1000000000) := imul_px (-1544141799/10000000000) (-151014807/1000000000) hp22 hs22 (by norm_num)
  have hS22 : (-773287389/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-855665833/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1082034743/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-295598033/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (89689244299518368527/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (71768327108422845783/1638400000000000000) := imul_nn (89689244299518368527/2048000000000000000) (71768327108422845783/1638400000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3195227/524288) (3200677/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (3123/512) (2725/524288) (by norm_num) hx23
  have hc23r : (4911175677/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9841459967/10000000000) := cos_encl2 _ (3123/512) (isub (4911175677/5000000000) (9841459967/10000000000) (imul_nn (9831839259/10000000000) (4915986031/5000000000) pt171.1 hd23.1 (by norm_num)) (imul_nx (-1897581/2000000000) (1897581/2000000000) pt171.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1876567717/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1774339217/10000000000) := sin_encl2 _ (3123/512) (iadd (-1876567717/10000000000) (-1774339217/10000000000) (imul_py (-456366449/2500000000) (-912720569/5000000000) pt171.2 hd23.1 (by norm_num)) (imul_px (-51101921/10000000000) (51101921/10000000000) pt171.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4911175677/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9841459967/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1876567717/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1774339217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (2023168149/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (410417561/2000000000) := imul_nn (2023168149/10000000000) (410417561/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-391291713/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-73094241/2000000000) := imul_px (-391291713/10000000000) (-73094241/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (476593371/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (299105493/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2555361199/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-184346137/1000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (181813281580321580209/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (72742474122854667427/1638400000000000000) := imul_nn (181813281580321580209/4096000000000000000) (72742474122854667427/1638400000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (425413/1048576) (436795/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (421/1024) (5691/1048576) (by norm_num) hx24
  have hc24r : (9144861501/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9188377187/10000000000) := cos_encl2 _ (421/1024) (isub (9144861501/10000000000) (9188377187/10000000000) (imul_nn (9166551839/10000000000) (9166686849/10000000000) pt172.1 hd24.1 (by norm_num)) (imul_px (-10845169/5000000000) (10845169/5000000000) pt172.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (3946670203/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (809246179/2000000000) := sin_encl2 _ (421/1024) (iadd (3946670203/10000000000) (809246179/2000000000) (imul_nn (1998210559/5000000000) (199823999/500000000) pt172.2 hd24.1 (by norm_num)) (imul_px (-9950183/2000000000) (9950183/2000000000) pt172.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9144861501/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9188377187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (3946670203/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (809246179/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (921827727/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1875570803/10000000000) := imul_nn (921827727/5000000000) (1875570803/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (159134177/2000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (51620871/625000000) := imul_nn (159134177/2000000000) (51620871/625000000) hp24 hs24 (by norm_num)
  have hS24 : (92809953/400000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (122879711/400000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-879845157/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-508763717/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (23018583383103856063/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (73676848755428807011/1638400000000000000) := imul_nn (23018583383103856063/512000000000000000) (73676848755428807011/1638400000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (255701/262144) (258603/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (2009/2048) (1451/262144) (by norm_num) hx25
  have hc25r : (551619103/1000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5608273359/10000000000) := cos_encl2 _ (2009/2048) (isub (551619103/1000000000) (5608273359/10000000000) (imul_nn (556218959/1000000000) (5562274799/10000000000) pt173.1 hd25.1 (by norm_num)) (imul_px (-287491/62500000) (287491/62500000) pt173.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1655877117/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (260659021/312500000) := sin_encl2 _ (2009/2048) (iadd (1655877117/2000000000) (260659021/312500000) (imul_nn (2077543369/2500000000) (8310300781/10000000000) pt173.2 hd25.1 (by norm_num)) (imul_px (-30787891/10000000000) (30787891/10000000000) pt173.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (551619103/1000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5608273359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1655877117/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (260659021/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (544726139/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (140206951/1250000000) := imul_nn (544726139/5000000000) (140206951/1250000000) hp25 hc25 (by norm_num)
  have hi25 : (817592741/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1668219127/10000000000) := imul_nn (817592741/5000000000) (1668219127/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (3409701103/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4193648383/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-486347/39062500) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (650691693/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26r : (186392444843616901233/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (74574571658794278709/1638400000000000000) := imul_nn (186392444843616901233/4096000000000000000) (74574571658794278709/1638400000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1597189/1048576) (1608955/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3131/2048) (5883/1048576) (by norm_num) hx26
  have hc26r : (7273843/200000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (237904591/5000000000) := cos_encl2 _ (3131/2048) (isub (7273843/200000000) (237904591/5000000000) (imul_nn (209873681/5000000000) (41975397/1000000000) pt174.1 hd26.1 (by norm_num)) (imul_px (-14013803/2500000000) (14013803/2500000000) pt174.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4994337091/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9993541463/10000000000) := sin_encl2 _ (3131/2048) (iadd (4994337091/5000000000) (9993541463/10000000000) (imul_nn (4995514599/5000000000) (9991186447/10000000000) pt174.2 hd26.1 (by norm_num)) (imul_px (-294377/1250000000) (294377/1250000000) pt174.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (7273843/200000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (237904591/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4994337091/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9993541463/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (17605957/2500000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (46656961/5000000000) := imul_nn (17605957/2500000000) (46656961/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (1934165129/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1959896063/10000000000) := imul_nn (1934165129/10000000000) (1959896063/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (3480124931/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (857392461/2000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1809660297/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (652646939/2500000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp176 rp177 h1 h2
  have hx27r : (23568941408398449407/512000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (75438410025993686581/1638400000000000000) := imul_nn (23568941408398449407/512000000000000000) (75438410025993686581/1638400000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2150253/1048576) (2161811/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (4211/2048) (5779/1048576) (by norm_num) hx27
  have hc27r : (-471398069/1000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4616414241/10000000000) := cos_encl2 _ (4211/2048) (isub (-471398069/1000000000) (-4616414241/10000000000) (imul_py (-1166308223/2500000000) (-4665162039/10000000000) pt175.1 hd27.1 (by norm_num)) (imul_px (-24373899/5000000000) (24373899/5000000000) pt175.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (4409621697/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8870800573/10000000000) := sin_encl2 _ (4211/2048) (iadd (4409621697/5000000000) (8870800573/10000000000) (imul_nn (8844954817/10000000000) (176901783/200000000) pt175.2 hd27.1 (by norm_num)) (imul_nx (-25711423/10000000000) (25711423/10000000000) pt175.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-471398069/1000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-4616414241/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (4409621697/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (8870800573/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-907206647/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-877063937/10000000000) := imul_px (-907206647/10000000000) (-877063937/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (335110323/2000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (170718757/1000000000) := imul_nn (335110323/2000000000) (170718757/1000000000) hp27 hs27 (by norm_num)
  have hS27 : (643229571/2500000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (26639831/78125000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (435651489/1250000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (2158887663/5000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp179 rp180 h1 h2
  have hx28r : (95316043911279562961/2048000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (9533853629177605557/204800000000000000) := imul_nn (95316043911279562961/2048000000000000000) (9533853629177605557/204800000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (670757/262144) (673755/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (1313/512) (1499/262144) (by norm_num) hx28
  have hc28r : (-4205734327/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1669786197/2000000000) := cos_encl2 _ (1313/512) (isub (-4205734327/5000000000) (-1669786197/2000000000) (imul_py (-335210733/400000000) (-4190065657/5000000000) pt178.1 hd28.1 (by norm_num)) (imul_px (-31200329/10000000000) (31200329/10000000000) pt178.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (5408280687/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2752105259/5000000000) := sin_encl2 _ (1313/512) (iadd (5408280687/10000000000) (2752105259/5000000000) (imul_nn (5456200999/10000000000) (2728145103/5000000000) pt178.2 hd28.1 (by norm_num)) (imul_nx (-5990039/1250000000) (5990039/1250000000) pt178.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-4205734327/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1669786197/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (5408280687/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (2752105259/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-1589619261/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-778697111/5000000000) := imul_px (-1589619261/10000000000) (-778697111/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (1008850727/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (208039747/2000000000) := imul_nn (1008850727/10000000000) (208039747/2000000000) hp28 hs28 (by norm_num)
  have hS28 : (983299023/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (926252073/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (4494062639/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (5357974061/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have e1 := imul_py (-926252073/10000000000) (-487808499/10000000000) hM hS28 (by norm_num)
  have e2 := imul_nn (12553751441/2000000000) (74852702809/10000000000) hT hI28 (by norm_num)
  have e3 := icmul (-11127334827/2500000000) (-5450879777/1250000000) (((28:ℕ)):ℝ) (by positivity) hr28 (by norm_num)
  have hPR : (67707679/39062500) ≤ PRe 28 σ t ∧ PRe 28 σ t ≤ (15378928047/5000000000) := iadd (67707679/39062500) (15378928047/5000000000) (iadd (15460626283/2500000000) (7436489431/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1716722223/1250000000) (5176021411/2000000000) hT hS28 (by norm_num)
  have f2 := imul_py (-2678987031/10000000000) (-2229476387/10000000000) hM hI28 (by norm_num)
  have f3 := icmul (7061955089/2500000000) (1456278229/500000000) (((28:ℕ)):ℝ) (by positivity) hi28 (by norm_num)
  have hPI : (-13162310409/10000000000) ≤ PIm 28 σ t ∧ PIm 28 σ t ≤ (31127373/1000000000) := isub (-13162310409/10000000000) (31127373/1000000000) (isub (15963254171/10000000000) (14279547043/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (129/256) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (772613539/10000000000) (794809631/10000000000) hM hr28 (by norm_num)
  have u2 := imul_nn (7045329741/5000000000) (7265963393/5000000000) hT hi28 (by norm_num)
  have hY := iadd (14863273021/10000000000) (15326736417/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-11103758321/5000000000) (-1359511811/625000000) hT hr28 (by norm_num)
  have v2 := imul_py (-65012421/1250000000) (-25024227/500000000) hM hi28 (by norm_num)
  have hYI := isub (-10853516051/5000000000) (-2654011201/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-129/512) (-127/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-78168906647/400000000) (-1953262816071/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (272858143/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (304200022379/10000000000) (77661749761/2500000000) hw hr28 (by norm_num)
  have g2 := imul_nn (0) (113530679/10000000000) hwi hi28 (by norm_num)
  have hZ := iadd (304200022379/10000000000) (310760529723/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5421757/312500000) (0) hwi hr28 (by norm_num)
  have g4 := imul_py (-203277994527/10000000000) (-197055061201/10000000000) hw hi28 (by norm_num)
  have hZI := isub (196881564977/10000000000) (203277994527/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1321894353/1250000000) ≤ PRe2 28 σ t ∧ PRe2 28 σ t ≤ (24251102113/10000000000) := PRe2_encl 28 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-1960308567/10000000000) ≤ PIm2 28 σ t ∧ PIm2 28 σ t ≤ (11769783813/10000000000) := PIm2_encl 28 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1321894353/1250000000)^2 ≤ PRe2 28 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 28 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 28 σ t (1/2) (129/256) (114445/8192) (1585299/8388608) (1321894353/1250000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp28.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (114445/8192) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114445/8192) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (7932722907907635723/819200000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (7932722907907635723/819200000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3565299/1048576) (3567885/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3483/1024) (1293/1048576) (by norm_num) hx2
  have hc2r : (-4833823271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9661304441/10000000000) := cos_encl2 _ (3483/1024) (isub (-4833823271/5000000000) (-9661304441/10000000000) (imul_py (-4832239583/5000000000) (-9664471817/10000000000) pt181.1 hd2.1 (by norm_num)) (imul_nx (-197961/625000000) (197961/625000000) pt181.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-51610877/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-127835367/500000000) := sin_encl2 _ (3483/1024) (iadd (-51610877/200000000) (-127835367/500000000) (imul_py (-642156643/2500000000) (-1284312309/5000000000) pt181.2 hd2.1 (by norm_num)) (imul_nx (-5958639/5000000000) (5958639/5000000000) pt181.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4833823271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9661304441/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-51610877/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-127835367/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-170901501/250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6813100223/10000000000) := imul_px (-170901501/250000000) (-6813100223/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-912360243/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1802976343/10000000000) := imul_px (-912360243/5000000000) (-1802976343/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (79098499/250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3186899777/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-912360243/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1802976343/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (12573068337651518621/819200000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (12573068337651518621/819200000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2916267/1048576) (2920533/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1425/512) (2133/1048576) (by norm_num) hx3
  have hc3r : (-9371764623/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2339368687/2500000000) := cos_encl2 _ (1425/512) (isub (-9371764623/10000000000) (-2339368687/2500000000) (imul_py (-4682314687/5000000000) (-9364609997/10000000000) pt182.1 hd3.1 (by norm_num)) (imul_px (-7135249/10000000000) (7135249/10000000000) pt182.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3488608751/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (220419677/625000000) := sin_encl2 _ (1425/512) (iadd (3488608751/10000000000) (220419677/625000000) (imul_nn (1753829081/5000000000) (3507665421/10000000000) pt182.2 hd3.1 (by norm_num)) (imul_nx (-19049411/10000000000) (19049411/10000000000) pt182.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9371764623/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2339368687/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3488608751/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (220419677/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5410792407/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-215176157/400000000) := imul_px (-5410792407/10000000000) (-215176157/400000000) hp3 hc3 (by norm_num)
  have hi3 : (200552351/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (127259397/625000000) := imul_nn (200552351/1000000000) (127259397/625000000) hp3 hs3 (by norm_num)
  have hS3 : (-2246852447/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-548126037/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (11300189/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (233174009/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (15865445815825914831/819200000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (15865445815825914831/819200000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (271081/524288) (273687/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (133/256) (1303/524288) (by norm_num) hx4
  have hc4r : (8668154431/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8692858697/10000000000) := cos_encl2 _ (133/256) (isub (8668154431/10000000000) (8692858697/10000000000) (imul_nn (8680493159/10000000000) (8680519969/10000000000) pt183.1 hd4.1 (by norm_num)) (imul_px (-1542341/1250000000) (1542341/1250000000) pt183.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (988628823/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4986306413/10000000000) := sin_encl2 _ (133/256) (iadd (988628823/2000000000) (4986306413/10000000000) (imul_nn (4964717597/10000000000) (4964732931/10000000000) pt183.2 hd4.1 (by norm_num)) (imul_px (-10786741/5000000000) (10786741/5000000000) pt183.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8668154431/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8692858697/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (988628823/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4986306413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2155334657/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (869286077/2000000000) := imul_nn (2155334657/5000000000) (869286077/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (2458223353/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2493153801/10000000000) := imul_nn (2458223353/10000000000) (2493153801/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2063816867/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2153926237/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2639026377/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (272632781/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (36838424377682759463/1638400000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (36838424377682759463/1638400000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3811397/1048576) (3817403/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3725/1024) (3003/1048576) (by norm_num) hx5
  have hc5r : (-2202018977/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8780775569/10000000000) := cos_encl2 _ (3725/1024) (isub (-2202018977/2500000000) (-8780775569/10000000000) (imul_py (-2198610943/2500000000) (-1758881541/2000000000) pt184.1 hd5.1 (by norm_num)) (imul_nx (-1704017/1250000000) (1704017/1250000000) pt184.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-18692199/39062500) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-591851361/1250000000) := sin_encl2 _ (3725/1024) (iadd (-18692199/39062500) (-591851361/1250000000) (imul_py (-4760016677/10000000000) (-951999431/2000000000) pt184.2 hd5.1 (by norm_num)) (imul_nx (-25186267/10000000000) (25186267/10000000000) pt184.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2202018977/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8780775569/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-18692199/39062500) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-591851361/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-157563713/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-487783807/1250000000) := imul_px (-157563713/400000000) (-487783807/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-535002161/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1052100267/5000000000) := imul_px (-535002161/2500000000) (-1052100267/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-937637979/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1748344219/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (499017733/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (155531819/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (41011582491139572569/1638400000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (41011582491139572569/1638400000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3241109/524288) (3244395/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12667/2048) (1643/524288) (by norm_num) hx6
  have hc6r : (1989755071/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9954964497/10000000000) := cos_encl2 _ (12667/2048) (isub (1989755071/2000000000) (9954964497/10000000000) (imul_nn (2487961373/2500000000) (248797359/250000000) pt185.1 hd6.1 (by norm_num)) (imul_nx (-3070137/10000000000) (3070137/10000000000) pt185.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1010880133/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-948501349/10000000000) := sin_encl2 _ (12667/2048) (iadd (-1010880133/10000000000) (-948501349/10000000000) (imul_py (-979693147/10000000000) (-195937667/2000000000) pt185.2 hd6.1 (by norm_num)) (imul_px (-15593493/5000000000) (15593493/5000000000) pt185.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1989755071/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9954964497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1010880133/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-948501349/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (201662051/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (4064098573/10000000000) := imul_nn (201662051/500000000) (4064098573/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-206345111/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-384523161/10000000000) := imul_px (-206345111/5000000000) (-384523161/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1078982531/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1157877177/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (86327511/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (47520823/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (44539937401705680931/1638400000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (44539937401705680931/1638400000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2151967/1048576) (2159073/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2105/1024) (3553/1048576) (by norm_num) hx7
  have hc7r : (-4690891903/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4630908229/10000000000) := cos_encl2 _ (2105/1024) (isub (-4690891903/10000000000) (-4630908229/10000000000) (imul_py (-932182689/2000000000) (-4660886687/10000000000) pt186.1 hd7.1 (by norm_num)) (imul_px (-14989229/5000000000) (14989229/5000000000) pt186.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2207880547/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8863159103/10000000000) := sin_encl2 _ (2105/1024) (iadd (2207880547/2500000000) (8863159103/10000000000) (imul_nn (35389261/40000000) (8847366041/10000000000) pt186.2 hd7.1 (by norm_num)) (imul_nx (-7896531/5000000000) (7896531/5000000000) pt186.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4690891903/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4630908229/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2207880547/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8863159103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-443247789/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-868531983/5000000000) := imul_px (-443247789/2500000000) (-868531983/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (828180899/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1674980263/5000000000) := imul_nn (828180899/2500000000) (1674980263/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (192486953/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (144672597/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3399051107/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3587564641/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (47596337447488364989/1638400000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (47596337447488364989/1638400000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4108063/1048576) (4115681/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8031/2048) (3809/1048576) (by norm_num) hx8
  have hc8r : (-3568062577/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1416998997/2000000000) := cos_encl2 _ (8031/2048) (isub (-3568062577/5000000000) (-1416998997/2000000000) (imul_py (-7110583527/10000000000) (-1777634153/2500000000) pt187.1 hd8.1 (by norm_num)) (imul_nx (-25541627/10000000000) (25541627/10000000000) pt187.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7057159543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1401090823/2000000000) := sin_encl2 _ (8031/2048) (iadd (-7057159543/10000000000) (-1401090823/2000000000) (imul_py (-281253201/400000000) (-7031283633/10000000000) pt187.2 hd8.1 (by norm_num)) (imul_nx (-12914759/5000000000) (12914759/5000000000) pt187.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3568062577/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1416998997/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7057159543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1401090823/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-504600453/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2484658479/10000000000) := imul_px (-504600453/2000000000) (-2484658479/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1247541847/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2456764049/10000000000) := imul_px (-1247541847/5000000000) (-2456764049/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-2138028359/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1905968091/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (903967413/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (70675037/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (12573068337656828869/409600000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (12573068337656828869/409600000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2916731/524288) (2920581/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11401/2048) (1925/524288) (by norm_num) hx9
  have hc9r : (3759152507/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7566571291/10000000000) := cos_encl2 _ (11401/2048) (isub (3759152507/5000000000) (7566571291/10000000000) (imul_nn (1885603183/2500000000) (7542463573/10000000000) pt188.1 hd9.1 (by norm_num)) (imul_nx (-12053859/5000000000) (12053859/5000000000) pt188.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6593608523/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1634544437/2500000000) := sin_encl2 _ (11401/2048) (iadd (-6593608523/10000000000) (-1634544437/2500000000) (imul_py (-1313183053/2000000000) (-3282935503/5000000000) pt188.2 hd9.1 (by norm_num)) (imul_px (-13846629/5000000000) (13846629/5000000000) pt188.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3759152507/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7566571291/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6593608523/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1634544437/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (155292681/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1261095817/5000000000) := imul_nn (155292681/625000000) (1261095817/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-549467639/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-540191519/2500000000) := imul_px (-549467639/2500000000) (-540191519/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (346654537/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (616223543/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1293903143/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-257491371/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (5270387019351929479/163840000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (5270387019351929479/163840000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (394243/524288) (398333/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (387/512) (2045/524288) (by norm_num) hx10
  have hc10r : (7250013909/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3651788911/5000000000) := cos_encl2 _ (387/512) (isub (7250013909/10000000000) (3651788911/5000000000) (imul_nn (7276768187/10000000000) (909602943/1250000000) pt189.1 hd10.1 (by norm_num)) (imul_px (-13377139/5000000000) (13377139/5000000000) pt189.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3415353553/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6887526193/10000000000) := sin_encl2 _ (387/512) (iadd (3415353553/5000000000) (6887526193/10000000000) (imul_nn (10717329/15625000) (6859142739/10000000000) pt189.2 hd10.1 (by norm_num)) (imul_px (-14191727/5000000000) (14191727/5000000000) pt189.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7250013909/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3651788911/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3415353553/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6887526193/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (284015757/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (577398793/2500000000) := imul_nn (284015757/1250000000) (577398793/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (2140716941/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1089014017/5000000000) := imul_nn (2140716941/10000000000) (1089014017/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2618780593/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (585163743/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (423406899/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (22961251/200000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (27442712449530233413/819200000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (27442712449530233413/819200000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (546155/262144) (548245/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4275/2048) (1045/262144) (by norm_num) hx11
  have hc11r : (-2486990297/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4904618523/10000000000) := cos_encl2 _ (4275/2048) (isub (-2486990297/5000000000) (-4904618523/10000000000) (imul_py (-2469659591/5000000000) (-987855987/2000000000) pt190.1 hd11.1 (by norm_num)) (imul_px (-8665353/2500000000) (8665353/2500000000) pt190.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1084405853/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2178673927/2500000000) := sin_encl2 _ (4275/2048) (iadd (1084405853/1250000000) (2178673927/2500000000) (imul_nn (4347468361/5000000000) (869500581/1000000000) pt190.2 hd11.1 (by norm_num)) (imul_nx (-9844949/5000000000) (9844949/5000000000) pt190.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2486990297/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4904618523/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1084405853/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2178673927/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-187464023/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1465010599/10000000000) := imul_px (-187464023/1250000000) (-1465010599/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2591298077/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (656895171/2500000000) := imul_nn (2591298077/10000000000) (656895171/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1119068409/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (365202029/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (5500979/16000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1887821617/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (56877028306976085007/1638400000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35556529251829269937/1024000000000000000) := imul_nn (56877028306976085007/1638400000000000000) (35556529251829269937/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3459307/1048576) (3468053/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6765/2048) (4373/1048576) (by norm_num) hx12
  have hc12r : (-4938187083/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-38526819/39062500) := cos_encl2 _ (6765/2048) (isub (-4938187083/5000000000) (-38526819/39062500) (imul_py (-986966283/1000000000) (-9869577/10000000) pt191.1 hd12.1 (by norm_num)) (imul_nx (-838917/1250000000) (838917/1250000000) pt191.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-206304049/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-39202429/250000000) := sin_encl2 _ (6765/2048) (iadd (-206304049/1250000000) (-39202429/250000000) (imul_py (-804635887/5000000000) (-804628889/5000000000) pt191.2 hd12.1 (by norm_num)) (imul_nx (-20580309/5000000000) (20580309/5000000000) pt191.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4938187083/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-38526819/39062500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-206304049/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-39202429/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2851065357/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1409829907/5000000000) := imul_px (-2851065357/10000000000) (-1409829907/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-11910977/250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-112074439/2500000000) := imul_px (-11910977/250000000) (-112074439/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-432999237/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-679425849/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (592334559/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1663672739/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (58709125842915650511/1638400000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3670186035592991087/102400000000000000) := imul_nn (58709125842915650511/1638400000000000000) (3670186035592991087/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2315797/524288) (2320363/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9055/2048) (2283/524288) (by norm_num) hx13
  have hc13r : (-727709733/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2827383713/10000000000) := cos_encl2 _ (9055/2048) (isub (-727709733/2500000000) (-2827383713/10000000000) (imul_py (-717281231/2500000000) (-2869097721/10000000000) pt192.1 hd13.1 (by norm_num)) (imul_nx (-5214251/1250000000) (5214251/1250000000) pt192.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9592061493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1195872949/1250000000) := sin_encl2 _ (9055/2048) (iadd (-9592061493/10000000000) (-1195872949/1250000000) (imul_py (-4789783977/5000000000) (-9579477131/10000000000) pt192.2 hd13.1 (by norm_num)) (imul_nx (-12493539/10000000000) (12493539/10000000000) pt192.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-727709733/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2827383713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9592061493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1195872949/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-807321897/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-194089253/2500000000) := imul_px (-807321897/10000000000) (-194089253/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-166272539/625000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2626949701/10000000000) := imul_px (-166272539/625000000) (-2626949701/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-507863769/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-213520871/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (301312171/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (700395777/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (755067290219277131/20480000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4720283916184689871/128000000000000000) := imul_nn (755067290219277131/20480000000000000) (4720283916184689871/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5717455/1048576) (5726769/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (1397/256) (4657/1048576) (by norm_num) hx14
  have hc14r : (1348872651/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6809745983/10000000000) := cos_encl2 _ (1397/256) (isub (1348872651/2000000000) (6809745983/10000000000) (imul_nn (6777021199/10000000000) (6777088039/10000000000) pt193.1 hd14.1 (by norm_num)) (imul_nx (-4082243/1250000000) (4082243/1250000000) pt193.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1845850671/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7323132523/10000000000) := sin_encl2 _ (1397/256) (iadd (-1845850671/2500000000) (-7323132523/10000000000) (imul_py (-1470660773/2000000000) (-3676615671/5000000000) pt193.2 hd14.1 (by norm_num)) (imul_px (-30098819/10000000000) (30098819/10000000000) pt193.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1348872651/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6809745983/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1845850671/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7323132523/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1784019701/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (36399643/200000000) := imul_nn (1784019701/10000000000) (36399643/200000000) hp14 hc14 (by norm_num)
  have hi14 : (-394659687/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1937115811/10000000000) := imul_px (-394659687/2000000000) (-1937115811/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-94412393/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-985083/31250000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-208998283/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-618360017/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (61984561053006991919/1638400000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (151365196592126231/4000000000000000) := imul_nn (61984561053006991919/1638400000000000000) (151365196592126231/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (139665/1048576) (149103/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (141/1024) (4719/1048576) (by norm_num) hx15
  have hc15r : (9899072121/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2477881739/2500000000) := cos_encl2 _ (141/1024) (isub (9899072121/10000000000) (2477881739/2500000000) (imul_nn (9905249383/10000000000) (4952674847/5000000000) pt194.1 hd15.1 (by norm_num)) (imul_px (-3088631/5000000000) (3088631/5000000000) pt194.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1328014247/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (283436801/2000000000) := sin_encl2 _ (141/1024) (iadd (1328014247/10000000000) (283436801/2000000000) (imul_nn (54903687/400000000) (1372606077/10000000000) pt194.2 hd15.1 (by norm_num)) (imul_px (-5572241/1250000000) (5572241/1250000000) pt194.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9899072121/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2477881739/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1328014247/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (283436801/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2529033151/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2559146707/10000000000) := imul_nn (2529033151/10000000000) (2559146707/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (169641761/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (73183109/2000000000) := imul_nn (169641761/5000000000) (73183109/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (1773734007/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2243920147/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-666351371/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-870804489/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (31730891631662427269/819200000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9918243006635458221/256000000000000000) := imul_nn (31730891631662427269/819200000000000000) (9918243006635458221/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1085153/1048576) (1094943/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2129/2048) (4895/1048576) (by norm_num) hx16
  have hc16r : (5025772497/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2553162293/5000000000) := cos_encl2 _ (2129/2048) (isub (5025772497/10000000000) (2553162293/5000000000) (imul_nn (253301047/500000000) (5066076143/10000000000) pt195.1 hd16.1 (by norm_num)) (imul_px (-40248443/10000000000) (40248443/10000000000) pt195.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8598023783/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1729083401/2000000000) := sin_encl2 _ (2129/2048) (iadd (8598023783/10000000000) (1729083401/2000000000) (imul_nn (8621673421/10000000000) (8621767367/10000000000) pt195.2 hd16.1 (by norm_num)) (imul_px (-11824819/5000000000) (11824819/5000000000) pt195.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5025772497/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2553162293/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8598023783/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1729083401/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (310727033/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (319145439/2500000000) := imul_nn (310727033/2500000000) (319145439/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (16612113/78125000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1080677641/5000000000) := imul_nn (16612113/78125000) (1080677641/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (3016642139/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3520501903/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (396823861/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1290550793/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (16212355058020303091/409600000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40540449740113201299/1024000000000000000) := imul_nn (16212355058020303091/409600000000000000) (40540449740113201299/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (246655/131072) (247937/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (483/256) (641/131072) (by norm_num) hx17
  have hc17r : (-3153417909/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-382551557/1250000000) := cos_encl2 _ (483/256) (isub (-3153417909/10000000000) (-382551557/1250000000) (imul_py (-606823/1953125) (-621379321/2000000000) pt196.1 hd17.1 (by norm_num)) (imul_px (-46484149/10000000000) (46484149/10000000000) pt196.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (474489699/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4760148103/5000000000) := sin_encl2 _ (483/256) (iadd (474489699/500000000) (4760148103/5000000000) (imul_nn (475249413/500000000) (4752550963/5000000000) pt196.2 hd17.1 (by norm_num)) (imul_nx (-379857/250000000) (379857/250000000) pt196.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3153417909/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-382551557/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (474489699/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4760148103/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-764816641/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-183522283/2500000000) := imul_px (-764816641/10000000000) (-183522283/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (1138139831/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2309012371/10000000000) := imul_nn (1138139831/5000000000) (2309012371/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1125912749/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2786412771/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (383740923/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (899890791/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (8269714895807972767/204800000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2067916474187451577/51200000000000000) := imul_nn (8269714895807972767/204800000000000000) (2067916474187451577/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1405211/524288) (1410277/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5499/2048) (2533/524288) (by norm_num) hx18
  have hc18r : (-1799431291/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2238613747/2500000000) := cos_encl2 _ (5499/2048) (isub (-1799431291/2000000000) (-2238613747/2500000000) (imul_py (-89758581/100000000) (-8975753343/10000000000) pt197.1 hd18.1 (by norm_num)) (imul_px (-4259671/2000000000) (4259671/2000000000) pt197.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4364981183/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2225881507/5000000000) := sin_encl2 _ (5499/2048) (iadd (4364981183/10000000000) (2225881507/5000000000) (imul_nn (4408346373/10000000000) (4305076/9765625) pt197.2 hd18.1 (by norm_num)) (imul_nx (-4336519/1000000000) (4336519/1000000000) pt197.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1799431291/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2238613747/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4364981183/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2225881507/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-2120651329/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2086888473/10000000000) := imul_px (-2120651329/10000000000) (-2086888473/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (254321143/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1049291207/10000000000) := imul_nn (254321143/2500000000) (1049291207/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (131174169/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (349762149/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1021802989/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4648854371/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (67395263794119106611/1638400000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5266497169113176353/128000000000000000) := imul_nn (67395263794119106611/1638400000000000000) (5266497169113176353/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1801167/524288) (1806385/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3523/1024) (2609/524288) (by norm_num) hx19
  have hc19r : (-149553841/156250000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4771013153/5000000000) := cos_encl2 _ (3523/1024) (isub (-149553841/156250000) (-4771013153/5000000000) (imul_py (-955679523/1000000000) (-95566769/100000000) pt198.1 hd19.1 (by norm_num)) (imul_nx (-7325297/5000000000) (7325297/5000000000) pt198.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2991647051/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2896496159/10000000000) := sin_encl2 _ (3523/1024) (iadd (-2991647051/10000000000) (-2896496159/10000000000) (imul_py (-368011229/1250000000) (-1472026689/5000000000) pt198.2 hd19.1 (by norm_num)) (imul_nx (-47557219/10000000000) (47557219/10000000000) pt198.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-149553841/156250000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4771013153/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2991647051/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2896496159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2195841797/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2164055587/10000000000) := imul_px (-2195841797/10000000000) (-2164055587/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-343165691/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-131380453/2000000000) := imul_px (-343165691/5000000000) (-131380453/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-516166907/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1464531289/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1700440287/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1995976053/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (68569316009355738561/1638400000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (42865933102296878083/1024000000000000000) := imul_nn (68569316009355738561/1638400000000000000) (42865933102296878083/1024000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4353973/1048576) (4364363/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4257/1024) (5195/1048576) (by norm_num) hx20
  have hc20r : (-664114503/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5228645933/10000000000) := cos_encl2 _ (4257/1024) (isub (-664114503/1250000000) (-5228645933/10000000000) (imul_py (-5270813323/10000000000) (-2635374317/5000000000) pt199.1 hd20.1 (by norm_num)) (imul_nx (-42102701/10000000000) (42102701/10000000000) pt199.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8524261833/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-66186959/78125000) := sin_encl2 _ (4257/1024) (iadd (-8524261833/10000000000) (-66186959/78125000) (imul_py (-8498148441/10000000000) (-531127759/625000000) pt199.2 hd20.1 (by norm_num)) (imul_nx (-1632087/625000000) (1632087/625000000) pt199.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-664114503/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5228645933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8524261833/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-66186959/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1188004917/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-577779129/5000000000) := imul_px (-1188004917/10000000000) (-577779129/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-95304207/500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-936170633/5000000000) := imul_px (-95304207/500000000) (-936170633/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-650534509/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2620089547/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (747398217/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (52990271/250000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (69686074077029867609/1638400000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (272275447258733093/6400000000000000) := imul_nn (69686074077029867609/1638400000000000000) (272275447258733093/6400000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2534303/524288) (2539617/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (4955/1024) (2657/524288) (by norm_num) hx21
  have hc21r : (1211123053/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1311686153/10000000000) := cos_encl2 _ (4955/1024) (isub (1211123053/10000000000) (1311686153/10000000000) (imul_nn (1261396503/10000000000) (1261412703/10000000000) pt200.1 hd21.1 (by norm_num)) (imul_nx (-1005469/200000000) (1005469/200000000) pt200.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4963257751/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239200359/1250000000) := sin_encl2 _ (4955/1024) (iadd (-4963257751/5000000000) (-1239200359/1250000000) (imul_py (-4960061441/5000000000) (-2479998873/2500000000) pt200.2 hd21.1 (by norm_num)) (imul_px (-319631/500000000) (319631/500000000) pt200.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1211123053/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1311686153/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4963257751/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1239200359/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (130582029/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (286233567/10000000000) := imul_nn (130582029/5000000000) (286233567/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-541536161/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-85509949/400000000) := imul_px (-541536161/2500000000) (-85509949/400000000) hp21 hs21 (by norm_num)
  have hS21 : (-2991508487/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-116692799/500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-67134821/1000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-3627577/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (70750870714896910597/1638400000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (44229726465116978817/1024000000000000000) := imul_nn (70750870714896910597/1638400000000000000) (44229726465116978817/1024000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5749919/1048576) (5760865/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11241/2048) (5473/1048576) (by norm_num) hx22
  have hc22r : (87121039/125000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7044255491/10000000000) := cos_encl2 _ (11241/2048) (isub (87121039/125000000) (7044255491/10000000000) (imul_nn (3503460791/5000000000) (7007017029/10000000000) pt201.1 hd22.1 (by norm_num)) (imul_nx (-18619231/5000000000) (18619231/5000000000) pt201.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3585558221/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3548936787/5000000000) := sin_encl2 _ (11241/2048) (iadd (-3585558221/5000000000) (-3548936787/5000000000) (imul_py (-17836359/25000000) (-445902901/625000000) pt201.2 hd22.1 (by norm_num)) (imul_px (-18286421/5000000000) (18286421/5000000000) pt201.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (87121039/125000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7044255491/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3585558221/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3548936787/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1468106607/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (75092069/500000000) := imul_nn (1468106607/10000000000) (75092069/500000000) hp22 hc22 (by norm_num)
  have hi22 : (-305777649/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-11960871/80000000) := imul_px (-305777649/2000000000) (-11960871/80000000) hp22 hs22 (by norm_num)
  have hS22 : (-38085047/250000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-4160073/50000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-440047291/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-37831169/250000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (35884163554190353567/819200000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (44865786735743042523/1024000000000000000) := imul_nn (35884163554190353567/819200000000000000) (44865786735743042523/1024000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3200561/524288) (3206095/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (12513/2048) (2767/524288) (by norm_num) hx23
  have hc23r : (492046713/500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2464818647/2500000000) := cos_encl2 _ (12513/2048) (isub (492046713/500000000) (2464818647/2500000000) (imul_nn (9850035833/10000000000) (1970034603/2000000000) pt202.1 hd23.1 (by norm_num)) (imul_nx (-9101573/10000000000) (9101573/10000000000) pt202.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-888270541/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1672545853/10000000000) := sin_encl2 _ (12513/2048) (iadd (-888270541/5000000000) (-1672545853/10000000000) (imul_py (-1724555477/10000000000) (-862265729/5000000000) pt202.2 hd23.1 (by norm_num)) (imul_px (-10397121/2000000000) (10397121/2000000000) pt202.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (492046713/500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2464818647/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-888270541/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1672545853/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (101349789/500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (2055802413/10000000000) := imul_nn (101349789/500000000) (2055802413/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-185217351/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-17225211/500000000) := imul_px (-185217351/5000000000) (-17225211/500000000) hp23 hs23 (by norm_num)
  have hS23 : (5035939/100000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1223787813/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2570671157/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-92887549/500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (72742474122812505889/1638400000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (45474772258461594487/1024000000000000000) := imul_nn (72742474122812505889/1638400000000000000) (45474772258461594487/1024000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (109079/262144) (111849/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (863/2048) (1385/262144) (by norm_num) hx24
  have hc24r : (455174423/500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (285838639/312500000) := cos_encl2 _ (863/2048) (isub (455174423/500000000) (285838639/312500000) (imul_nn (9125098773/10000000000) (1825045227/2000000000) pt203.1 hd24.1 (by norm_num)) (imul_px (-21610313/10000000000) (21610313/10000000000) pt203.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4041993677/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2069237199/5000000000) := sin_encl2 _ (863/2048) (iadd (4041993677/10000000000) (2069237199/5000000000) (imul_nn (4090205493/10000000000) (2045131291/5000000000) pt203.2 hd24.1 (by norm_num)) (imul_px (-6026477/1250000000) (6026477/1250000000) pt203.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (455174423/500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (285838639/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4041993677/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (2069237199/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (114707151/625000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (186709133/1000000000) := imul_nn (114707151/625000000) (186709133/1000000000) hp24 hc24 (by norm_num)
  have hi24 : (814888633/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (422381537/5000000000) := imul_nn (814888633/10000000000) (422381537/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (584727079/2500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3090879143/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-438945631/2500000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-506493953/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (9209606094423327823/204800000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (46058894178051937591/1024000000000000000) := imul_nn (9209606094423327823/204800000000000000) (46058894178051937591/1024000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1034207/1048576) (1045537/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (2031/2048) (5665/1048576) (by norm_num) hx25
  have hc25r : (67842347/125000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1103580387/2000000000) := cos_encl2 _ (2031/2048) (isub (67842347/125000000) (1103580387/2000000000) (imul_nn (5472604913/10000000000) (2736342391/5000000000) pt204.1 hd25.1 (by norm_num)) (imul_px (-45217153/10000000000) (45217153/10000000000) pt204.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1042485309/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (839913769/1000000000) := sin_encl2 _ (2031/2048) (iadd (1042485309/1250000000) (839913769/1000000000) (imul_nn (523090563/625000000) (4184785577/5000000000) pt204.2 hd25.1 (by norm_num)) (imul_px (-3695817/1250000000) (3695817/1250000000) pt204.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (67842347/125000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (1103580387/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1042485309/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (839913769/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (1071913559/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (275895327/2500000000) := imul_nn (1071913559/10000000000) (275895327/2500000000) hp25 hc25 (by norm_num)
  have hi25 : (411783417/2500000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (83991447/500000000) := imul_nn (411783417/2500000000) (83991447/500000000) hp25 hs25 (by norm_num)
  have hS25 : (1091463/3200000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4194460451/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-13581107/1250000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (333420517/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26r : (74574571658752071393/1638400000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (46620103362562249729/1024000000000000000) := imul_nn (74574571658752071393/1638400000000000000) (46620103362562249729/1024000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1608457/1048576) (1620215/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3153/2048) (5879/1048576) (by norm_num) hx26
  have hc26r : (256360559/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (73688753/2000000000) := cos_encl2 _ (3153/2048) (isub (256360559/10000000000) (73688753/2000000000) (imul_nn (156199853/5000000000) (156202309/5000000000) pt205.1 hd26.1 (by norm_num)) (imul_px (-56039147/10000000000) (56039147/10000000000) pt205.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (312287823/312500000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9996870521/10000000000) := sin_encl2 _ (3153/2048) (iadd (312287823/312500000) (9996870521/10000000000) (imul_nn (249874047/250000000) (9995118977/10000000000) pt205.2 hd26.1 (by norm_num)) (imul_px (-218943/1250000000) (218943/1250000000) pt205.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (256360559/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (73688753/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (312287823/312500000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9996870521/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (49640587/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (72257817/10000000000) := imul_nn (49640587/10000000000) (72257817/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (1935043491/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (392109789/2000000000) := imul_nn (1935043491/10000000000) (392109789/2000000000) hp26 hs26 (by norm_num)
  have hS26 : (1730231231/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (1066679567/2500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (365278927/2000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2627389979/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp176 rp177 h1 h2
  have hx27r : (9429801253243932047/204800000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (47160129715668821761/1024000000000000000) := imul_nn (9429801253243932047/204800000000000000) (47160129715668821761/1024000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (1080695/524288) (1086601/524288) hx27r (by norm_num)
  have hd27 := dtrig _ (4233/2048) (2953/524288) (by norm_num) hx27
  have hc27r : (-1202377863/2500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-294398003/625000000) := cos_encl2 _ (4233/2048) (isub (-1202377863/2500000000) (-294398003/625000000) (imul_py (-2379988751/5000000000) (-2379950999/5000000000) pt206.1 hd27.1 (by norm_num)) (imul_px (-990679/200000000) (990679/200000000) pt206.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (547969711/625000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (352851003/400000000) := sin_encl2 _ (4233/2048) (iadd (547969711/625000000) (352851003/400000000) (imul_nn (2198581369/2500000000) (351778599/400000000) pt206.2 hd27.1 (by norm_num)) (imul_nx (-268101/100000000) (268101/100000000) pt206.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-1202377863/2500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-294398003/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (547969711/625000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (352851003/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-925591563/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-447457023/5000000000) := imul_px (-925591563/10000000000) (-447457023/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (832861953/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1697656377/10000000000) := imul_nn (832861953/5000000000) (1697656377/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (2534870899/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (1685902111/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3492118541/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (1081261589/2500000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp179 rp180 h1 h2
  have hx28r : (38135414516689295681/819200000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (5960064292013734017/128000000000000000) := imul_nn (38135414516689295681/819200000000000000) (5960064292013734017/128000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (673625/262144) (676519/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (2637/1024) (1447/262144) (by norm_num) hx28
  have hc28r : (-8468015533/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8408648263/10000000000) := cos_encl2 _ (2637/1024) (isub (-8468015533/10000000000) (-8408648263/10000000000) (imul_py (-527399761/625000000) (-421913381/500000000) pt207.1 hd28.1 (by norm_num)) (imul_px (-29619357/10000000000) (29619357/10000000000) pt207.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (5319294139/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2706266769/5000000000) := sin_encl2 _ (2637/1024) (iadd (5319294139/10000000000) (2706266769/5000000000) (imul_nn (1341468241/2500000000) (5365954713/10000000000) pt207.2 hd28.1 (by norm_num)) (imul_nx (-1863153/400000000) (1863153/400000000) pt207.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-8468015533/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-8408648263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (5319294139/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (2706266769/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-200038203/1250000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1568533773/10000000000) := imul_px (-200038203/1250000000) (-1568533773/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (49612567/500000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (1022873403/10000000000) := imul_nn (49612567/500000000) (1022873403/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (37382611/400000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (1803270449/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (4484369881/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (5347919759/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have e1 := imul_py (-36065409/400000000) (-463631991/10000000000) hM hS28 (by norm_num)
  have e2 := imul_nn (15662039521/2500000000) (74729867023/10000000000) hT hI28 (by norm_num)
  have e3 := icmul (-1400267421/312500000) (-10979736411/2500000000) (((28:ℕ)):ℝ) (by positivity) hr28 (by norm_num)
  have hPR : (16937965387/10000000000) ≤ PRe 28 σ t ∧ PRe 28 σ t ≤ (7586822347/2500000000) := iadd (16937965387/10000000000) (7586822347/2500000000) (iadd (61746522859/10000000000) (9283279379/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (13056191759/10000000000) (6299559779/2500000000) hT hS28 (by norm_num)
  have f2 := imul_py (-66848997/250000000) (-222466787/1000000000) hM hI28 (by norm_num)
  have f3 := icmul (347287969/125000000) (7160113821/2500000000) (((28:ℕ)):ℝ) (by positivity) hi28 (by norm_num)
  have hPI : (-2671919131/2000000000) ≤ PIm 28 σ t ∧ PIm 28 σ t ≤ (22290369/2500000000) := isub (-2671919131/2000000000) (22290369/2500000000) (isub (15280859629/10000000000) (6968049749/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (129/256) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (778139801/10000000000) (200038203/2500000000) hM hr28 (by norm_num)
  have u2 := imul_nn (13862085523/10000000000) (3573314337/2500000000) hT hi28 (by norm_num)
  have hY := iadd (3660056331/2500000000) (188667627/125000000) u1 u2 (by norm_num)
  have v1 := imul_px (-11181041589/5000000000) (-21912945269/10000000000) hT hr28 (by norm_num)
  have v2 := imul_py (-255718351/5000000000) (-61531211/1250000000) hM hi28 (by norm_num)
  have hYI := isub (-2186983349/1000000000) (-21401508567/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-129/512) (-127/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-488785917759/2500000000) (-977091801837/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (68230629/625000000) hT h2s (by norm_num)
  have g1 := imul_nx (3065202981/100000000) (312882741249/10000000000) hw hr28 (by norm_num)
  have g2 := imul_nn (0) (55833037/5000000000) hwi hi28 (by norm_num)
  have hZ := iadd (3065202981/100000000) (312994407323/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-6988151/400000000) (0) hwi hr28 (by norm_num)
  have g4 := imul_py (-39997289203/2000000000) (-38780825987/2000000000) hw hi28 (by norm_num)
  have hZI := isub (2421617827/125000000) (39997289203/2000000000) g3 g4 (by norm_num)
  have hPR2 : (5151761549/5000000000) ≤ PRe2 28 σ t ∧ PRe2 28 σ t ≤ (23958707701/10000000000) := PRe2_encl 28 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-2082265699/10000000000) ≤ PIm2 28 σ t ∧ PIm2 28 σ t ≤ (11619275977/10000000000) := PIm2_encl 28 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5151761549/5000000000)^2 ≤ PRe2 28 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 28 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 28 σ t (1/2) (129/256) (14309/1024) (1585299/8388608) (5151761549/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp28.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (57209/4096) ≤ t) (h4 : t ≤ (114445/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57209/4096) ≤ t ∧ t ≤ (114445/8192) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp76 rp77 h1 h2
  have hx2r : (19827128526300315963/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (7932722907928464713/819200000000000000) := imul_nn (19827128526300315963/2048000000000000000) (7932722907928464713/819200000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3563091/1048576) (3565997/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3481/1024) (1453/1048576) (by norm_num) hx2
  have hc2r : (-9673010733/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4832967569/5000000000) := cos_encl2 _ (3481/1024) (isub (-9673010733/10000000000) (-4832967569/5000000000) (imul_py (-4834738789/5000000000) (-9669468293/10000000000) pt150.1 hd2.1 (by norm_num)) (imul_nx (-706631/2000000000) (706631/2000000000) pt150.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-640786159/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2536344413/10000000000) := sin_encl2 _ (3481/1024) (iadd (-640786159/2500000000) (-2536344413/10000000000) (imul_py (-2549745749/10000000000) (-25497433/100000000) pt150.2 hd2.1 (by norm_num)) (imul_nx (-13398887/10000000000) (13398887/10000000000) pt150.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9673010733/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4832967569/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-640786159/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2536344413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3410679161/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6797934643/10000000000) := imul_px (-3410679161/5000000000) (-6797934643/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-903758327/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1783780183/10000000000) := imul_px (-903758327/5000000000) (-1783780183/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1589320839/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3202065357/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-903758327/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1783780183/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp79 rp80 h1 h2
  have hx3r : (31425255211180293101/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (25146136675344718111/1638400000000000000) := imul_nn (31425255211180293101/2048000000000000000) (25146136675344718111/1638400000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (22757/8192) (22787/8192) hx3r (by norm_num)
  have hd3 := dtrig _ (5693/2048) (15/8192) (by norm_num) hx3
  have hc3r : (-9359066903/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9346088627/10000000000) := cos_encl2 _ (5693/2048) (isub (-9359066903/10000000000) (-9346088627/10000000000) (imul_py (-1870517121/2000000000) (-374102797/400000000) pt151.1 hd3.1 (by norm_num)) (imul_px (-3240649/5000000000) (3240649/5000000000) pt151.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3522521849/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (444597247/1250000000) := sin_encl2 _ (5693/2048) (iadd (3522521849/10000000000) (444597247/1250000000) (imul_nn (707929389/2000000000) (44245661/125000000) pt151.2 hd3.1 (by norm_num)) (imul_nx (-2140637/1250000000) (2140637/1250000000) pt151.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9359066903/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9346088627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3522521849/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (444597247/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-538032201/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5349850737/10000000000) := imul_px (-538032201/1000000000) (-5349850737/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2016347893/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2044713541/10000000000) := imul_nn (2016347893/10000000000) (2044713541/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-550420083/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-107389269/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (208831239/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (130466679/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp82 rp83 h1 h2
  have hx4r : (39654257052627234111/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1586544581584676671/81920000000000000) := imul_nn (39654257052627234111/2048000000000000000) (1586544581584676671/81920000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (537737/1048576) (542583/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1055/2048) (2423/1048576) (by norm_num) hx4
  have hc4r : (8690846507/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1089204721/1250000000) := cos_encl2 _ (1055/2048) (isub (8690846507/10000000000) (1089204721/1250000000) (imul_nn (217555763/250000000) (1740450751/2000000000) pt152.1 hd4.1 (by norm_num)) (imul_px (-11384013/10000000000) (11384013/10000000000) pt152.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2453208193/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (309165441/625000000) := sin_encl2 _ (1055/2048) (iadd (2453208193/5000000000) (309165441/625000000) (imul_nn (615815643/1250000000) (2463269149/5000000000) pt152.2 hd4.1 (by norm_num)) (imul_px (-10054379/5000000000) (10054379/5000000000) pt152.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8690846507/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1089204721/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2453208193/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (309165441/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2149306681/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (866658151/2000000000) := imul_nn (2149306681/5000000000) (866658151/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (1213390837/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2459966839/10000000000) := imul_nn (1213390837/5000000000) (2459966839/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (209693303/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17484043/80000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2635612913/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2720900197/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp85 rp86 h1 h2
  have hx5r : (92074333532389050903/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (3683842437772448611/163840000000000000) := imul_nn (92074333532389050903/4096000000000000000) (3683842437772448611/163840000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3805835/1048576) (3811701/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7439/2048) (2933/1048576) (by norm_num) hx5
  have hc5r : (-4416532673/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8806666731/10000000000) := cos_encl2 _ (7439/2048) (isub (-4416532673/5000000000) (-8806666731/10000000000) (imul_py (-8819883291/10000000000) (-4409924393/5000000000) pt153.1 hd5.1 (by norm_num)) (imul_nx (-2636411/2000000000) (2636411/2000000000) pt153.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2368691397/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4688023693/10000000000) := sin_encl2 _ (7439/2048) (iadd (-2368691397/5000000000) (-4688023693/10000000000) (imul_py (-2356356231/5000000000) (-188507761/400000000) pt153.2 hd5.1 (by norm_num)) (imul_nx (-6167583/2500000000) (6167583/2500000000) pt153.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4416532673/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8806666731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2368691397/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4688023693/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-157020449/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-388924891/1000000000) := imul_px (-157020449/400000000) (-388924891/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2105344929/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2070350973/10000000000) := imul_px (-2105344929/10000000000) (-2070350973/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-365715639/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-340748707/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (33141749/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (81318653/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp88 rp89 h1 h2
  have hx6r : (102504767475014365289/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (8202316498236264421/327680000000000000) := imul_nn (102504767475014365289/4096000000000000000) (8202316498236264421/327680000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3238013/524288) (3241347/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12655/2048) (1667/524288) (by norm_num) hx6
  have hc6r : (9942632557/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9949283503/10000000000) := cos_encl2 _ (12655/2048) (isub (9942632557/10000000000) (9949283503/10000000000) (imul_nn (2486483223/2500000000) (155405987/156250000) pt154.1 hd6.1 (by norm_num)) (imul_nx (-660067/2000000000) (660067/2000000000) pt154.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-106961163/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-251589719/2500000000) := sin_encl2 _ (12655/2048) (iadd (-106961163/1000000000) (-251589719/2500000000) (imul_py (-1037987877/10000000000) (-1037982629/10000000000) pt154.2 hd6.1 (by norm_num)) (imul_px (-31623753/10000000000) (31623753/10000000000) pt154.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9942632557/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9949283503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-106961163/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-251589719/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2001318841/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (403344999/1000000000) := imul_nn (2001318841/5000000000) (403344999/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-5420271/125000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-405133141/10000000000) := imul_px (-5420271/125000000) (-405133141/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2174059487/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (465941291/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (3020197/312500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (245416083/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp91 rp92 h1 h2
  have hx7r : (111323573717251968211/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (11134984350436863339/409600000000000000) := imul_nn (111323573717251968211/4096000000000000000) (11134984350436863339/409600000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1072621/524288) (1076243/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4197/2048) (1811/524288) (by norm_num) hx7
  have hc7r : (-463532211/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2286985093/5000000000) := cos_encl2 _ (4197/2048) (isub (-463532211/1000000000) (-2286985093/5000000000) (imul_py (-1151164971/2500000000) (-1151158103/2500000000) pt155.1 hd7.1 (by norm_num)) (imul_px (-15331113/5000000000) (15331113/5000000000) pt155.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1107601883/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2223169733/2500000000) := sin_encl2 _ (4197/2048) (iadd (1107601883/1250000000) (2223169733/2500000000) (imul_nn (8876720519/10000000000) (8876773477/10000000000) pt155.2 hd7.1 (by norm_num)) (imul_nx (-3181091/2000000000) (3181091/2000000000) pt155.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-463532211/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2286985093/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1107601883/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2223169733/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-347744201/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-425678619/2500000000) := imul_px (-347744201/2000000000) (-425678619/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (1649271581/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3335666277/10000000000) := imul_nn (1649271581/5000000000) (3335666277/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (217669241/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (626991979/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1697594733/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (89527059/250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp94 rp95 h1 h2
  have hx8r : (118962771157908247309/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (47596337447530160303/1638400000000000000) := imul_nn (118962771157908247309/4096000000000000000) (47596337447530160303/1638400000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4100877/1048576) (4108531/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8017/2048) (3827/1048576) (by norm_num) hx8
  have hc8r : (-7183967073/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7132950743/10000000000) := cos_encl2 _ (8017/2048) (isub (-7183967073/10000000000) (-7132950743/10000000000) (imul_py (-7158482747/10000000000) (-7158435069/10000000000) pt156.1 hd8.1 (by norm_num)) (imul_nx (-12742163/5000000000) (12742163/5000000000) pt156.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-700868501/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6956385707/10000000000) := sin_encl2 _ (8017/2048) (iadd (-700868501/1000000000) (-6956385707/10000000000) (imul_py (-1745639653/2500000000) (-1396502421/2000000000) pt156.2 hd8.1 (by norm_num)) (imul_nx (-13063199/5000000000) (13063199/5000000000) pt156.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7183967073/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7132950743/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-700868501/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6956385707/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-629842361/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1240619591/5000000000) := imul_px (-629842361/2500000000) (-1240619591/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2457899191/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-604954997/2500000000) := imul_px (-2457899191/10000000000) (-604954997/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-1042015481/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1854247203/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (37491611/400000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (290315593/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp97 rp98 h1 h2
  have hx9r : (31425255211193565589/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (50292273350669133679/1638400000000000000) := imul_nn (31425255211193565589/1024000000000000000) (50292273350669133679/1638400000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (22757/4096) (22787/4096) hx9r (by norm_num)
  have hd9 := dtrig _ (5693/1024) (15/4096) (by norm_num) hx9
  have hc9r : (7469874487/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7518418257/10000000000) := cos_encl2 _ (5693/1024) (isub (7469874487/10000000000) (7518418257/10000000000) (imul_nn (1498824249/2000000000) (7494171499/10000000000) pt157.1 hd9.1 (by norm_num)) (imul_nx (-12123379/5000000000) (12123379/5000000000) pt157.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6648425789/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3296746219/5000000000) := sin_encl2 _ (5693/1024) (iadd (-6648425789/10000000000) (-3296746219/5000000000) (imul_py (-6620981313/10000000000) (-3310468457/5000000000) pt157.2 hd9.1 (by norm_num)) (imul_px (-6861119/2500000000) (6861119/2500000000) pt157.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7469874487/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7518418257/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6648425789/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3296746219/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (24475797/100000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2484722563/10000000000) := imul_nn (24475797/100000000) (2484722563/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2197203321/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-540106071/2500000000) := imul_px (-2197203321/10000000000) (-540106071/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (181774369/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3940471/62500000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-629956523/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-124895239/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp100 rp101 h1 h2
  have hx10r : (13172859058504282999/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (26351935096780567941/819200000000000000) := imul_nn (13172859058504282999/409600000000000000) (26351935096780567941/819200000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (390135/524288) (394249/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (383/512) (2057/524288) (by norm_num) hx10
  have hc10r : (7303444157/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1839218847/2500000000) := cos_encl2 _ (383/512) (isub (7303444157/10000000000) (1839218847/2500000000) (imul_nn (7330131563/10000000000) (3665093991/5000000000) pt158.1 hd10.1 (by norm_num)) (imul_px (-13343703/5000000000) (13343703/5000000000) pt158.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3386636039/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1707710797/2500000000) := sin_encl2 _ (383/512) (iadd (3386636039/5000000000) (1707710797/2500000000) (imul_nn (212563483/312500000) (680208381/1000000000) pt158.2 hd10.1 (by norm_num)) (imul_px (-14379689/5000000000) (14379689/5000000000) pt158.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7303444157/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1839218847/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3386636039/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1707710797/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (283546953/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (115280911/500000000) := imul_nn (283546953/1250000000) (115280911/500000000) hp10 hc10 (by norm_num)
  have hi10 : (1051854779/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (17126093/80000000) := imul_nn (1051854779/5000000000) (17126093/80000000) hp10 hs10 (by norm_num)
  have hS10 : (1315962181/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (146804679/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (26368641/312500000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1141599713/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp103 rp104 h1 h2
  have hx11r : (68590595330734200853/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (54885424899102330807/1638400000000000000) := imul_nn (68590595330734200853/2048000000000000000) (54885424899102330807/1638400000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1088197/524288) (1092411/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4259/2048) (2107/524288) (by norm_num) hx11
  have hc11r : (-2453168381/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1209025677/2500000000) := cos_encl2 _ (4259/2048) (isub (-2453168381/5000000000) (-1209025677/2500000000) (imul_py (-1217809851/2500000000) (-2435600033/5000000000) pt159.1 hd11.1 (by norm_num)) (imul_px (-17548679/5000000000) (17548679/5000000000) pt159.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2178420379/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2188226239/2500000000) := sin_encl2 _ (4259/2048) (iadd (2178420379/2500000000) (2188226239/2500000000) (imul_nn (8733257973/10000000000) (8733328499/10000000000) pt159.2 hd11.1 (by norm_num)) (imul_nx (-19576457/10000000000) (19576457/10000000000) pt159.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2453168381/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1209025677/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2178420379/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2188226239/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1465525301/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1431077099/10000000000) := imul_px (-1465525301/10000000000) (-1431077099/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (322314031/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (653624297/2500000000) := imul_nn (322314031/1250000000) (653624297/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1166399061/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1505016481/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (85557719/250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3756096901/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp106 rp107 h1 h2
  have hx12r : (142159024527668087167/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (56877028307017971877/1638400000000000000) := imul_nn (142159024527668087167/4096000000000000000) (56877028307017971877/1638400000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3450633/1048576) (3459319/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1687/512) (4343/1048576) (by norm_num) hx12
  have hc12r : (-4944503307/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-617266897/625000000) := cos_encl2 _ (1687/512) (isub (-4944503307/5000000000) (-617266897/625000000) (imul_py (-9882680867/10000000000) (-9882596099/10000000000) pt160.1 hd12.1 (by norm_num)) (imul_nx (-6325747/10000000000) (6325747/10000000000) pt160.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-392055881/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-92896631/625000000) := sin_encl2 _ (1687/512) (iadd (-392055881/2500000000) (-92896631/625000000) (imul_py (-1527291361/10000000000) (-1527278259/10000000000) pt160.2 hd12.1 (by norm_num)) (imul_nx (-40932163/10000000000) (40932163/10000000000) pt160.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4944503307/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-617266897/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-392055881/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-92896631/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1413568053/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2796217701/10000000000) := imul_px (-1413568053/5000000000) (-2796217701/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-8966687/200000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-13150673/312500000) := imul_px (-8966687/200000000) (-13150673/312500000) hp12 hs12 (by norm_num)
  have hS12 : (-332147409/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-64560061/500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (297397441/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (667055073/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp109 rp110 h1 h2
  have hx13r : (146738187790963408191/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (5870912584295756027/163840000000000000) := imul_nn (146738187790963408191/4096000000000000000) (5870912584295756027/163840000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4622985/1048576) (4631927/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4519/1024) (4471/1048576) (by norm_num) hx13
  have hc13r : (-1494643109/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-581554621/2000000000) := cos_encl2 _ (4519/1024) (isub (-1494643109/5000000000) (-581554621/2000000000) (imul_py (-368567883/1250000000) (-2948516259/10000000000) pt161.1 hd13.1 (by norm_num)) (imul_nx (-20371577/5000000000) (20371577/5000000000) pt161.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-597999653/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9542763129/10000000000) := sin_encl2 _ (4519/1024) (iadd (-597999653/625000000) (-9542763129/10000000000) (imul_py (-477771111/500000000) (-9555335357/10000000000) pt161.2 hd13.1 (by norm_num)) (imul_nx (-3143057/2500000000) (3143057/2500000000) pt161.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1494643109/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-581554621/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-597999653/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9542763129/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-164162779/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-790470983/10000000000) := imul_px (-164162779/2000000000) (-790470983/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-65680753/250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2594176739/10000000000) := imul_px (-65680753/250000000) (-2594176739/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-124077547/500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2081672203/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (34674429/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (370549313/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp112 rp113 h1 h2
  have hx14r : (1887222884623820411/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (7550672902198012891/204800000000000000) := imul_nn (1887222884623820411/51200000000000000) (7550672902198012891/204800000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2854163/524288) (2858733/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5579/1024) (2285/524288) (by norm_num) hx14
  have hc14r : (3339914259/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1686126167/2500000000) := cos_encl2 _ (5579/1024) (isub (3339914259/5000000000) (1686126167/2500000000) (imul_nn (3356067359/5000000000) (1678049617/2500000000) pt162.1 hd14.1 (by norm_num)) (imul_nx (-161531/50000000) (161531/50000000) pt162.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7441837057/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3691629609/5000000000) := sin_encl2 _ (5579/1024) (iadd (-7441837057/10000000000) (-3691629609/5000000000) (imul_py (-3706291669/5000000000) (-7412512937/10000000000) pt162.2 hd14.1 (by norm_num)) (imul_px (-29253719/10000000000) (29253719/10000000000) pt162.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3339914259/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1686126167/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7441837057/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3691629609/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (874413611/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (892029559/5000000000) := imul_nn (874413611/5000000000) (892029559/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-984258883/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1932990447/10000000000) := imul_px (-984258883/5000000000) (-1932990447/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-366361859/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-59522617/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-405443369/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1191891821/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp115 rp116 h1 h2
  have hx15r : (154924843954802612639/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (242127191613472451/6400000000000000) := imul_nn (154924843954802612639/4096000000000000000) (242127191613472451/6400000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (130371/1048576) (139965/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (33/256) (4797/1048576) (by norm_num) hx15
  have hc15r : (7928837/8000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4961455867/5000000000) := cos_encl2 _ (33/256) (isub (7928837/8000000) (4961455867/5000000000) (imul_nn (77475993/78125000) (61981443/62500000) pt163.1 hd15.1 (by norm_num)) (imul_px (-2940427/5000000000) (2940427/5000000000) pt163.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (6200569/50000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1330863637/10000000000) := sin_encl2 _ (33/256) (iadd (6200569/50000000) (1330863637/10000000000) (imul_nn (160685249/1250000000) (257099089/2000000000) pt163.2 hd15.1 (by norm_num)) (imul_px (-354439/78125000) (354439/78125000) pt163.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (7928837/8000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4961455867/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (6200569/50000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1330863637/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2505447979/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1267563349/5000000000) := imul_nn (2505447979/10000000000) (1267563349/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (39186587/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (340011887/10000000000) := imul_nn (39186587/1250000000) (340011887/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1772724261/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2237513613/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-65414039/500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-425939967/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp118 rp119 h1 h2
  have hx16r : (79308514105280955989/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (15865445815841708241/409600000000000000) := imul_nn (79308514105280955989/2048000000000000000) (15865445815841708241/409600000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (537737/524288) (542583/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1055/1024) (2423/524288) (by norm_num) hx16
  have hc16r : (5106162499/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1296367677/2500000000) := cos_encl2 _ (1055/1024) (isub (5106162499/10000000000) (1296367677/2500000000) (imul_nn (2572894563/5000000000) (5145844081/10000000000) pt164.1 hd16.1 (by norm_num)) (imul_px (-39626627/10000000000) (39626627/10000000000) pt164.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8550524163/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2149544707/2500000000) := sin_encl2 _ (1055/1024) (iadd (8550524163/10000000000) (2149544707/2500000000) (imul_nn (8574305711/10000000000) (53589983/62500000) pt164.2 hd16.1 (by norm_num)) (imul_px (-5945387/2500000000) (5945387/2500000000) pt164.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5106162499/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1296367677/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8550524163/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2149544707/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (249837233/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (256480829/2000000000) := imul_nn (249837233/2000000000) (256480829/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (261478079/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2126391371/10000000000) := imul_nn (261478079/1250000000) (2126391371/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1510955213/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1759958879/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (195885963/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1274511437/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp121 rp122 h1 h2
  have hx17r : (40521325550014571171/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (64849420232123213679/1638400000000000000) := imul_nn (40521325550014571171/1024000000000000000) (64849420232123213679/1638400000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (981501/524288) (986627/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (961/512) (2563/524288) (by norm_num) hx17
  have hc17r : (-61211519/200000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-593463137/2000000000) := cos_encl2 _ (961/512) (isub (-61211519/200000000) (-593463137/2000000000) (imul_py (-120558553/400000000) (-301392781/1000000000) pt165.1 hd17.1 (by norm_num)) (imul_px (-372897/80000000) (372897/80000000) pt165.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4760070779/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4774861613/5000000000) := sin_encl2 _ (961/512) (iadd (4760070779/5000000000) (4774861613/5000000000) (imul_nn (381395017/400000000) (9534989359/10000000000) pt165.2 hd17.1 (by norm_num)) (imul_nx (-14733867/10000000000) (14733867/10000000000) pt165.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-61211519/200000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-593463137/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4760070779/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4774861613/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-367064631/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-140784927/2000000000) := imul_px (-367064631/5000000000) (-140784927/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (2258425757/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1145328751/5000000000) := imul_nn (2258425757/10000000000) (1145328751/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (571945291/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2815993123/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (3041969609/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3565168939/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp124 rp125 h1 h2
  have hx18r : (20669409737178483727/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3307885958325290317/81920000000000000) := imul_nn (20669409737178483727/512000000000000000) (3307885958325290317/81920000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1400281/524288) (1405479/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (685/256) (2599/524288) (by norm_num) hx18
  have hc18r : (-1119604919/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-445609963/500000000) := cos_encl2 _ (685/256) (isub (-1119604919/1250000000) (-445609963/500000000) (imul_py (-2233643549/2500000000) (-279202013/312500000) pt166.1 hd18.1 (by norm_num)) (imul_px (-5566289/2500000000) (5566289/2500000000) pt166.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (2223566693/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2267884751/5000000000) := sin_encl2 _ (685/256) (iadd (2223566693/5000000000) (2267884751/5000000000) (imul_nn (89828477/200000000) (2245739519/5000000000) pt166.2 hd18.1 (by norm_num)) (imul_nx (-1384077/312500000) (1384077/312500000) pt166.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1119604919/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-445609963/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (2223566693/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2267884751/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-2087446833/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2053721537/10000000000) := imul_px (-2087446833/10000000000) (-2053721537/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1024794593/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1057089149/10000000000) := imul_nn (1024794593/10000000000) (1057089149/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (200334331/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (381135793/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2033382101/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (577782261/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp127 rp128 h1 h2
  have hx19r : (168448409559079032291/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (8424407974270144213/204800000000000000) := imul_nn (168448409559079032291/4096000000000000000) (8424407974270144213/204800000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1796015/524288) (1801297/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3513/1024) (2641/524288) (by norm_num) hx19
  have hc19r : (-1199931177/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2392652219/2500000000) := cos_encl2 _ (3513/1024) (isub (-1199931177/1250000000) (-2392652219/2500000000) (imul_py (-9585089951/10000000000) (-9584968341/10000000000) pt167.1 hd19.1 (by norm_num)) (imul_nx (-2871893/2000000000) (2871893/2000000000) pt167.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2898905901/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2802303637/10000000000) := sin_encl2 _ (3513/1024) (iadd (-2898905901/10000000000) (-2802303637/10000000000) (imul_py (-2850622853/10000000000) (-570117337/2000000000) pt167.2 hd19.1 (by norm_num)) (imul_nx (-6035381/1250000000) (6035381/1250000000) pt167.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1199931177/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2392652219/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2898905901/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2802303637/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2177081553/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-33526809/156250000) := imul_px (-2177081553/10000000000) (-33526809/156250000) hp19 hc19 (by norm_num)
  have hi19 : (-16436241/250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-628272161/10000000000) := imul_px (-16436241/250000000) (-628272161/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-988373611/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-138344419/1000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1704657281/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3993985927/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp130 rp131 h1 h2
  have hx20r : (171382847637696380241/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (68569316009397808543/1638400000000000000) := imul_nn (171382847637696380241/4096000000000000000) (68569316009397808543/1638400000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1085905/262144) (1088559/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (4247/1024) (1327/262144) (by norm_num) hx20
  have hc20r : (-5396306303/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5310725913/10000000000) := cos_encl2 _ (4247/1024) (isub (-5396306303/10000000000) (-5310725913/10000000000) (imul_py (-1070710081/2000000000) (-5353481811/10000000000) pt168.1 hd20.1 (by norm_num)) (imul_nx (-21377949/5000000000) (21377949/5000000000) pt168.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8473371479/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1052382851/1250000000) := sin_encl2 _ (4247/1024) (iadd (-8473371479/10000000000) (-1052382851/1250000000) (imul_py (-8446271253/10000000000) (-4223081517/5000000000) pt168.2 hd20.1 (by norm_num)) (imul_nx (-13550113/5000000000) (13550113/5000000000) pt168.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5396306303/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5310725913/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8473371479/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1052382851/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1192613691/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-116004361/1000000000) := imul_px (-1192613691/10000000000) (-116004361/1000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1872662201/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-28734537/156250000) := imul_px (-1872662201/10000000000) (-28734537/156250000) hp20 hs20 (by norm_num)
  have hS20 : (-3169360913/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-12717439/50000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1536652361/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2154975559/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp133 rp134 h1 h2
  have hx21r : (174174084139665415529/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (435537962981699753/10240000000000000) := imul_nn (174174084139665415529/4096000000000000000) (435537962981699753/10240000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5058177/1048576) (5069183/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4945/1024) (5503/1048576) (by norm_num) hx21
  have hc21r : (222467639/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1216601557/10000000000) := cos_encl2 _ (4945/1024) (isub (222467639/2000000000) (1216601557/10000000000) (imul_nn (1164461857/10000000000) (232895579/2000000000) pt169.1 hd21.1 (by norm_num)) (imul_nx (-26061831/5000000000) (26061831/5000000000) pt169.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-621129963/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2481430027/2500000000) := sin_encl2 _ (4945/1024) (iadd (-621129963/625000000) (-2481430027/2500000000) (imul_py (-4965984073/5000000000) (-993183137/1000000000) pt169.2 hd21.1 (by norm_num)) (imul_px (-3055631/5000000000) (3055631/5000000000) pt169.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (222467639/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1216601557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-621129963/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2481430027/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (237026557/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (52469159/2000000000) := imul_nn (237026557/10000000000) (52469159/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2143029757/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-528764381/2500000000) := imul_px (-2143029757/10000000000) (-528764381/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-733083589/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-456228401/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-151594349/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (7983607/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp136 rp137 h1 h2
  have hx22r : (176835447714121951957/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (70750870714939026357/1638400000000000000) := imul_nn (176835447714121951957/4096000000000000000) (70750870714939026357/1638400000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2869549/524288) (2875091/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (2805/512) (2771/524288) (by norm_num) hx22
  have hc22r : (6895310469/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6971578699/10000000000) := cos_encl2 _ (2805/512) (isub (6895310469/10000000000) (6971578699/10000000000) (imul_nn (6933396163/10000000000) (1386698601/2000000000) pt170.1 hd22.1 (by norm_num)) (imul_nx (-19042847/5000000000) (19042847/5000000000) pt170.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3621330951/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-896158823/1250000000) := sin_encl2 _ (2805/512) (iadd (-3621330951/5000000000) (-896158823/1250000000) (imul_py (-7206016567/10000000000) (-7205915919/10000000000) pt170.2 hd22.1 (by norm_num)) (imul_px (-7329067/2000000000) (7329067/2000000000) pt170.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6895310469/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6971578699/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3621330951/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-896158823/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (71750439/500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (734253987/5000000000) := imul_nn (71750439/500000000) (734253987/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1525609509/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-746011821/5000000000) := imul_px (-1525609509/10000000000) (-746011821/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-187165697/1250000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-812634031/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-426397381/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1452105607/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (863927/4194304) := rpow_mid 23 (by norm_num) rp139 rp140 h1 h2
  have hx23r : (89689244299518368527/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (71768327108422845783/1638400000000000000) := imul_nn (89689244299518368527/2048000000000000000) (71768327108422845783/1638400000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3195227/524288) (3200677/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (3123/512) (2725/524288) (by norm_num) hx23
  have hc23r : (4911175677/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9841459967/10000000000) := cos_encl2 _ (3123/512) (isub (4911175677/5000000000) (9841459967/10000000000) (imul_nn (9831839259/10000000000) (4915986031/5000000000) pt171.1 hd23.1 (by norm_num)) (imul_nx (-1897581/2000000000) (1897581/2000000000) pt171.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1876567717/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1774339217/10000000000) := sin_encl2 _ (3123/512) (iadd (-1876567717/10000000000) (-1774339217/10000000000) (imul_py (-456366449/2500000000) (-912720569/5000000000) pt171.2 hd23.1 (by norm_num)) (imul_px (-51101921/10000000000) (51101921/10000000000) pt171.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4911175677/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9841459967/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1876567717/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1774339217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1998539697/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (2027106997/10000000000) := imul_nn (1998539697/10000000000) (2027106997/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-193264189/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-361022247/10000000000) := imul_px (-193264189/5000000000) (-361022247/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (501214121/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (607236483/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2518515283/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-906563927/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1691193/8388608) := rpow_mid 24 (by norm_num) rp142 rp143 h1 h2
  have hx24r : (181813281580321580209/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (72742474122854667427/1638400000000000000) := imul_nn (181813281580321580209/4096000000000000000) (72742474122854667427/1638400000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (425413/1048576) (436795/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (421/1024) (5691/1048576) (by norm_num) hx24
  have hc24r : (9144861501/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9188377187/10000000000) := cos_encl2 _ (421/1024) (isub (9144861501/10000000000) (9188377187/10000000000) (imul_nn (9166551839/10000000000) (9166686849/10000000000) pt172.1 hd24.1 (by norm_num)) (imul_px (-10845169/5000000000) (10845169/5000000000) pt172.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (3946670203/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (809246179/2000000000) := sin_encl2 _ (421/1024) (iadd (3946670203/10000000000) (809246179/2000000000) (imul_nn (1998210559/5000000000) (199823999/500000000) pt172.2 hd24.1 (by norm_num)) (imul_px (-9950183/2000000000) (9950183/2000000000) pt172.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9144861501/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9188377187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (3946670203/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (809246179/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1820909423/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (2315539/12500000) := imul_nn (1820909423/10000000000) (2315539/12500000) hp24 hc24 (by norm_num)
  have hi24 : (31434173/400000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (815744087/10000000000) := imul_nn (31434173/400000000) (815744087/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (290265443/1250000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1533452083/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-866330479/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-997383767/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3313519/16777216) := rpow_mid 25 (by norm_num) rp145 rp146 h1 h2
  have hx25r : (23018583383103856063/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (73676848755428807011/1638400000000000000) := imul_nn (23018583383103856063/512000000000000000) (73676848755428807011/1638400000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (255701/262144) (258603/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (2009/2048) (1451/262144) (by norm_num) hx25
  have hc25r : (551619103/1000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5608273359/10000000000) := cos_encl2 _ (2009/2048) (isub (551619103/1000000000) (5608273359/10000000000) (imul_nn (556218959/1000000000) (5562274799/10000000000) pt173.1 hd25.1 (by norm_num)) (imul_px (-287491/62500000) (287491/62500000) pt173.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1655877117/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (260659021/312500000) := sin_encl2 _ (2009/2048) (iadd (1655877117/2000000000) (260659021/312500000) (imul_nn (2077543369/2500000000) (8310300781/10000000000) pt173.2 hd25.1 (by norm_num)) (imul_px (-30787891/10000000000) (30787891/10000000000) pt173.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (551619103/1000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5608273359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1655877117/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (260659021/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (107583969/1000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (1107640287/10000000000) := imul_nn (107583969/1000000000) (1107640287/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (50461063/312500000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (82368719/500000000) := imul_nn (50461063/312500000) (82368719/500000000) hp25 hs25 (by norm_num)
  have hS25 : (1698981617/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4174544453/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-58953471/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (649990613/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3248675/16777216) := rpow_mid 26 (by norm_num) rp148 rp149 h1 h2
  have hx26r : (186392444843616901233/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (74574571658794278709/1638400000000000000) := imul_nn (186392444843616901233/4096000000000000000) (74574571658794278709/1638400000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1597189/1048576) (1608955/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3131/2048) (5883/1048576) (by norm_num) hx26
  have hc26r : (7273843/200000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (237904591/5000000000) := cos_encl2 _ (3131/2048) (isub (7273843/200000000) (237904591/5000000000) (imul_nn (209873681/5000000000) (41975397/1000000000) pt174.1 hd26.1 (by norm_num)) (imul_px (-14013803/2500000000) (14013803/2500000000) pt174.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4994337091/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9993541463/10000000000) := sin_encl2 _ (3131/2048) (iadd (4994337091/5000000000) (9993541463/10000000000) (imul_nn (4995514599/5000000000) (9991186447/10000000000) pt174.2 hd26.1 (by norm_num)) (imul_px (-294377/1250000000) (294377/1250000000) pt174.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (7273843/200000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (237904591/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4994337091/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9993541463/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (69533241/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (23033461/2500000000) := imul_nn (69533241/10000000000) (23033461/2500000000) hp26 hc26 (by norm_num)
  have hi26 : (1909705487/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (483777647/2500000000) := imul_nn (1909705487/10000000000) (483777647/2500000000) hp26 hs26 (by norm_num)
  have hS26 : (138699859/400000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4266678297/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (358359709/2000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2585101201/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3187477/16777216) := rpow_mid 27 (by norm_num) rp208 rp209 h1 h2
  have hx27r : (23568941408398449407/512000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (75438410025993686581/1638400000000000000) := imul_nn (23568941408398449407/512000000000000000) (75438410025993686581/1638400000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2150253/1048576) (2161811/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (4211/2048) (5779/1048576) (by norm_num) hx27
  have hc27r : (-471398069/1000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4616414241/10000000000) := cos_encl2 _ (4211/2048) (isub (-471398069/1000000000) (-4616414241/10000000000) (imul_py (-1166308223/2500000000) (-4665162039/10000000000) pt175.1 hd27.1 (by norm_num)) (imul_px (-24373899/5000000000) (24373899/5000000000) pt175.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (4409621697/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8870800573/10000000000) := sin_encl2 _ (4211/2048) (iadd (4409621697/5000000000) (8870800573/10000000000) (imul_nn (8844954817/10000000000) (176901783/200000000) pt175.2 hd27.1 (by norm_num)) (imul_nx (-25711423/10000000000) (25711423/10000000000) pt175.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-471398069/1000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-4616414241/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (4409621697/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (8870800573/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-895601811/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-17316897/200000000) := imul_px (-895601811/10000000000) (-17316897/200000000) hp27 hc27 (by norm_num)
  have hi27 : (1654118559/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (210668689/1250000000) := imul_nn (1654118559/10000000000) (210668689/1250000000) hp27 hs27 (by norm_num)
  have hS27 : (321486833/1250000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3400833447/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (215369819/625000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4270450713/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have e1 := imul_py (-843566109/5000000000) (-316463601/2500000000) hM hS27 (by norm_num)
  have e2 := imul_nn (6016158191/1250000000) (14914908809/2500000000) hT hI27 (by norm_num)
  have e3 := icmul (-24181248897/10000000000) (-467556219/200000000) (((27:ℕ)):ℝ) (by positivity) hr27 (by norm_num)
  have hPR : (22260884413/10000000000) ≤ PRe 27 σ t ∧ PRe 27 σ t ≤ (17507984941/5000000000) := iadd (22260884413/10000000000) (17507984941/5000000000) (iadd (4644213331/1000000000) (1824805651/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (35921758259/10000000000) (11877697261/2500000000) hT hS27 (by norm_num)
  have f2 := imul_py (-2118543909/10000000000) (-424009331/2500000000) hM hI27 (by norm_num)
  have f3 := icmul (44661201093/10000000000) (5688054603/1250000000) (((27:ℕ)):ℝ) (by positivity) hi27 (by norm_num)
  have hPI : (-7886641241/10000000000) ≤ PIm 27 σ t ∧ PIm 27 σ t ≤ (248406593/500000000) := isub (-7886641241/10000000000) (248406593/500000000) (isub (37617795583/10000000000) (49629332953/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (129/256) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (1/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (106539503/2500000000) (444302461/10000000000) hM hr27 (by norm_num)
  have u2 := imul_nn (11551570879/5000000000) (23544900501/10000000000) hT hi27 (by norm_num)
  have hY := iadd (2352929977/1000000000) (11994601481/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-12511859041/10000000000) (-12093290533/10000000000) hT hr27 (by norm_num)
  have v2 := imul_py (-5225571/62500000) (-407068239/5000000000) hM hi27 (by norm_num)
  have hYI := isub (-11697722563/10000000000) (-11257199173/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-100769043/400000000) (-1240081787/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1954222361/10000000) (-390652502179/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1091175079/10000000000) (2182865143/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (6764889143/400000000) (175020508561/10000000000) hw hr27 (by norm_num)
  have g2 := imul_nn (90246647/5000000000) (367889071/10000000000) hwi hi27 (by norm_num)
  have hZ := iadd (169302721869/10000000000) (2740443713/156250000) g1 g2 (by norm_num)
  have g3 := imul_px (-97748899/5000000000) (-5904927/625000000) hwi hr27 (by norm_num)
  have g4 := imul_py (-164677385123/5000000000) (-323092776987/10000000000) hw hi27 (by norm_num)
  have hZI := isub (322897279189/10000000000) (164630145707/5000000000) g3 g4 (by norm_num)
  have hPR2 : (10788822197/10000000000) ≤ PRe2 27 σ t ∧ PRe2 27 σ t ≤ (5948160553/2500000000) := PRe2_encl 27 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-252289023/2000000000) ≤ PIm2 27 σ t ∧ PIm2 27 σ t ≤ (1183322861/1000000000) := PIm2_encl 27 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10788822197/10000000000)^2 ≤ PRe2 27 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 27 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 27 σ t (129/256) (65/128) (114445/8192) (3187477/16777216) (10788822197/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp27.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (114445/8192) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114445/8192) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp76 rp77 h1 h2
  have hx2r : (7932722907907635723/819200000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (7932722907907635723/819200000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3565299/1048576) (3567885/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3483/1024) (1293/1048576) (by norm_num) hx2
  have hc2r : (-4833823271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9661304441/10000000000) := cos_encl2 _ (3483/1024) (isub (-4833823271/5000000000) (-9661304441/10000000000) (imul_py (-4832239583/5000000000) (-9664471817/10000000000) pt181.1 hd2.1 (by norm_num)) (imul_nx (-197961/625000000) (197961/625000000) pt181.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-51610877/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-127835367/500000000) := sin_encl2 _ (3483/1024) (iadd (-51610877/200000000) (-127835367/500000000) (imul_py (-642156643/2500000000) (-1284312309/5000000000) pt181.2 hd2.1 (by norm_num)) (imul_nx (-5958639/5000000000) (5958639/5000000000) pt181.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4833823271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9661304441/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-51610877/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-127835367/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6817575521/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-679467793/1000000000) := imul_px (-6817575521/10000000000) (-679467793/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-454946623/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-899050591/5000000000) := imul_px (-454946623/2500000000) (-899050591/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3182424479/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (320532207/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-454946623/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-899050591/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp79 rp80 h1 h2
  have hx3r : (12573068337651518621/819200000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (12573068337651518621/819200000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2916267/1048576) (2920533/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1425/512) (2133/1048576) (by norm_num) hx3
  have hc3r : (-9371764623/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2339368687/2500000000) := cos_encl2 _ (1425/512) (isub (-9371764623/10000000000) (-2339368687/2500000000) (imul_py (-4682314687/5000000000) (-9364609997/10000000000) pt182.1 hd3.1 (by norm_num)) (imul_px (-7135249/10000000000) (7135249/10000000000) pt182.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3488608751/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (220419677/625000000) := sin_encl2 _ (1425/512) (iadd (3488608751/10000000000) (220419677/625000000) (imul_nn (1753829081/5000000000) (3507665421/10000000000) pt182.2 hd3.1 (by norm_num)) (imul_nx (-19049411/10000000000) (19049411/10000000000) pt182.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9371764623/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2339368687/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3488608751/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (220419677/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-107752433/200000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1071273667/2000000000) := imul_px (-107752433/200000000) (-1071273667/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1996935493/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (20274309/100000000) := imul_nn (1996935493/10000000000) (20274309/100000000) hp3 hs3 (by norm_num)
  have hS3 : (-2205197171/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-430209253/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (177149001/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (114664859/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp82 rp83 h1 h2
  have hx4r : (15865445815825914831/819200000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (15865445815825914831/819200000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (271081/524288) (273687/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (133/256) (1303/524288) (by norm_num) hx4
  have hc4r : (8668154431/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8692858697/10000000000) := cos_encl2 _ (133/256) (isub (8668154431/10000000000) (8692858697/10000000000) (imul_nn (8680493159/10000000000) (8680519969/10000000000) pt183.1 hd4.1 (by norm_num)) (imul_px (-1542341/1250000000) (1542341/1250000000) pt183.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (988628823/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4986306413/10000000000) := sin_encl2 _ (133/256) (iadd (988628823/2000000000) (4986306413/10000000000) (imul_nn (4964717597/10000000000) (4964732931/10000000000) pt183.2 hd4.1 (by norm_num)) (imul_px (-10786741/5000000000) (10786741/5000000000) pt183.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8668154431/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8692858697/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (988628823/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4986306413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2143694773/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2161478663/5000000000) := imul_nn (2143694773/5000000000) (2161478663/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2444947719/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (309961179/1250000000) := imul_nn (2444947719/10000000000) (309961179/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (16657539/80000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2171911061/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (32776209/125000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (54180383/200000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp85 rp86 h1 h2
  have hx5r : (36838424377682759463/1638400000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (36838424377682759463/1638400000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3811397/1048576) (3817403/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3725/1024) (3003/1048576) (by norm_num) hx5
  have hc5r : (-2202018977/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8780775569/10000000000) := cos_encl2 _ (3725/1024) (isub (-2202018977/2500000000) (-8780775569/10000000000) (imul_py (-2198610943/2500000000) (-1758881541/2000000000) pt184.1 hd5.1 (by norm_num)) (imul_nx (-1704017/1250000000) (1704017/1250000000) pt184.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-18692199/39062500) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-591851361/1250000000) := sin_encl2 _ (3725/1024) (iadd (-18692199/39062500) (-591851361/1250000000) (imul_py (-4760016677/10000000000) (-951999431/2000000000) pt184.2 hd5.1 (by norm_num)) (imul_nx (-25186267/10000000000) (25186267/10000000000) pt184.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2202018977/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8780775569/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-18692199/39062500) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-591851361/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-978601411/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-484726839/1250000000) := imul_px (-978601411/2500000000) (-484726839/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-2126596729/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2091013393/10000000000) := imul_px (-2126596729/10000000000) (-2091013393/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1832213269/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1705903651/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (495499991/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (618005757/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp88 rp89 h1 h2
  have hx6r : (41011582491139572569/1638400000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (41011582491139572569/1638400000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3241109/524288) (3244395/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12667/2048) (1643/524288) (by norm_num) hx6
  have hc6r : (1989755071/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9954964497/10000000000) := cos_encl2 _ (12667/2048) (isub (1989755071/2000000000) (9954964497/10000000000) (imul_nn (2487961373/2500000000) (248797359/250000000) pt185.1 hd6.1 (by norm_num)) (imul_nx (-3070137/10000000000) (3070137/10000000000) pt185.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1010880133/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-948501349/10000000000) := sin_encl2 _ (12667/2048) (iadd (-1010880133/10000000000) (-948501349/10000000000) (imul_py (-979693147/10000000000) (-195937667/2000000000) pt185.2 hd6.1 (by norm_num)) (imul_px (-15593493/5000000000) (15593493/5000000000) pt185.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1989755071/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9954964497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1010880133/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-948501349/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (250319413/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (4035753071/10000000000) := imul_nn (250319413/625000000) (4035753071/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-409811869/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-381841249/10000000000) := imul_px (-409811869/10000000000) (-381841249/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2172897339/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (116492471/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (42844061/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (59041127/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp91 rp92 h1 h2
  have hx7r : (44539937401705680931/1638400000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (44539937401705680931/1638400000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2151967/1048576) (2159073/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2105/1024) (3553/1048576) (by norm_num) hx7
  have hc7r : (-4690891903/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4630908229/10000000000) := cos_encl2 _ (2105/1024) (isub (-4690891903/10000000000) (-4630908229/10000000000) (imul_py (-932182689/2000000000) (-4660886687/10000000000) pt186.1 hd7.1 (by norm_num)) (imul_px (-14989229/5000000000) (14989229/5000000000) pt186.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2207880547/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8863159103/10000000000) := sin_encl2 _ (2105/1024) (iadd (2207880547/2500000000) (8863159103/10000000000) (imul_nn (35389261/40000000) (8847366041/10000000000) pt186.2 hd7.1 (by norm_num)) (imul_nx (-7896531/5000000000) (7896531/5000000000) pt186.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4690891903/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4630908229/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2207880547/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8863159103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-879782687/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-344782067/2000000000) := imul_px (-879782687/5000000000) (-344782067/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1643819271/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (664918663/2000000000) := imul_nn (1643819271/5000000000) (664918663/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (82666393/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (121187817/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (421665833/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3560757823/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp94 rp95 h1 h2
  have hx8r : (47596337447488364989/1638400000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (47596337447488364989/1638400000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4108063/1048576) (4115681/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8031/2048) (3809/1048576) (by norm_num) hx8
  have hc8r : (-3568062577/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1416998997/2000000000) := cos_encl2 _ (8031/2048) (isub (-3568062577/5000000000) (-1416998997/2000000000) (imul_py (-7110583527/10000000000) (-1777634153/2500000000) pt187.1 hd8.1 (by norm_num)) (imul_nx (-25541627/10000000000) (25541627/10000000000) pt187.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7057159543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1401090823/2000000000) := sin_encl2 _ (8031/2048) (iadd (-7057159543/10000000000) (-1401090823/2000000000) (imul_py (-281253201/400000000) (-7031283633/10000000000) pt187.2 hd8.1 (by norm_num)) (imul_nx (-12914759/5000000000) (12914759/5000000000) pt187.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3568062577/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1416998997/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7057159543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1401090823/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1251295801/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-154034843/625000000) := imul_px (-1251295801/5000000000) (-154034843/625000000) hp8 hc8 (by norm_num)
  have hi8 : (-2474898887/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-97475549/400000000) := imul_px (-2474898887/10000000000) (-97475549/400000000) hp8 hs8 (by norm_num)
  have hS8 : (-2089259637/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1858618403/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (898427777/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (561934549/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp97 rp98 h1 h2
  have hx9r : (12573068337656828869/409600000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (12573068337656828869/409600000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2916731/524288) (2920581/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11401/2048) (1925/524288) (by norm_num) hx9
  have hc9r : (3759152507/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7566571291/10000000000) := cos_encl2 _ (11401/2048) (isub (3759152507/5000000000) (7566571291/10000000000) (imul_nn (1885603183/2500000000) (7542463573/10000000000) pt188.1 hd9.1 (by norm_num)) (imul_nx (-12053859/5000000000) (12053859/5000000000) pt188.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6593608523/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1634544437/2500000000) := sin_encl2 _ (11401/2048) (iadd (-6593608523/10000000000) (-1634544437/2500000000) (imul_py (-1313183053/2000000000) (-3282935503/5000000000) pt188.2 hd9.1 (by norm_num)) (imul_px (-13846629/5000000000) (13846629/5000000000) pt188.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3759152507/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7566571291/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6593608523/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1634544437/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (49268969/200000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1250318203/5000000000) := imul_nn (49268969/200000000) (1250318203/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2179087051/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-535574967/2500000000) := imul_px (-2179087051/10000000000) (-535574967/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (374188813/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (642018003/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-640329637/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-101843077/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp100 rp101 h1 h2
  have hx10r : (5270387019351929479/163840000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (5270387019351929479/163840000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (394243/524288) (398333/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (387/512) (2045/524288) (by norm_num) hx10
  have hc10r : (7250013909/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3651788911/5000000000) := cos_encl2 _ (387/512) (isub (7250013909/10000000000) (3651788911/5000000000) (imul_nn (7276768187/10000000000) (909602943/1250000000) pt189.1 hd10.1 (by norm_num)) (imul_px (-13377139/5000000000) (13377139/5000000000) pt189.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3415353553/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6887526193/10000000000) := sin_encl2 _ (387/512) (iadd (3415353553/5000000000) (6887526193/10000000000) (imul_nn (10717329/15625000) (6859142739/10000000000) pt189.2 hd10.1 (by norm_num)) (imul_px (-14191727/5000000000) (14191727/5000000000) pt189.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7250013909/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3651788911/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3415353553/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6887526193/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (562945183/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (457782991/2000000000) := imul_nn (562945183/2500000000) (457782991/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (424309659/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (17268207/80000000) := imul_nn (424309659/2000000000) (17268207/80000000) hp10 hs10 (by norm_num)
  have hS10 : (525193909/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1465466479/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (840889021/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (228019021/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp103 rp104 h1 h2
  have hx11r : (27442712449530233413/819200000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (27442712449530233413/819200000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (546155/262144) (548245/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4275/2048) (1045/262144) (by norm_num) hx11
  have hc11r : (-2486990297/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4904618523/10000000000) := cos_encl2 _ (4275/2048) (isub (-2486990297/5000000000) (-4904618523/10000000000) (imul_py (-2469659591/5000000000) (-987855987/2000000000) pt190.1 hd11.1 (by norm_num)) (imul_px (-8665353/2500000000) (8665353/2500000000) pt190.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1084405853/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2178673927/2500000000) := sin_encl2 _ (4275/2048) (iadd (1084405853/1250000000) (2178673927/2500000000) (imul_nn (4347468361/5000000000) (869500581/1000000000) pt190.2 hd11.1 (by norm_num)) (imul_nx (-9844949/5000000000) (9844949/5000000000) pt190.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2486990297/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4904618523/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1084405853/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2178673927/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-371432637/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1451351981/10000000000) := imul_px (-371432637/2500000000) (-1451351981/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (160446177/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1301542033/5000000000) := imul_nn (160446177/625000000) (1301542033/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1140238997/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1479580977/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3408027853/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3743179171/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp106 rp107 h1 h2
  have hx12r : (56877028306976085007/1638400000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35556529251829269937/1024000000000000000) := imul_nn (56877028306976085007/1638400000000000000) (35556529251829269937/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3459307/1048576) (3468053/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6765/2048) (4373/1048576) (by norm_num) hx12
  have hc12r : (-4938187083/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-38526819/39062500) := cos_encl2 _ (6765/2048) (isub (-4938187083/5000000000) (-38526819/39062500) (imul_py (-986966283/1000000000) (-9869577/10000000) pt191.1 hd12.1 (by norm_num)) (imul_nx (-838917/1250000000) (838917/1250000000) pt191.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-206304049/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-39202429/250000000) := sin_encl2 _ (6765/2048) (iadd (-206304049/1250000000) (-39202429/250000000) (imul_py (-804635887/5000000000) (-804628889/5000000000) pt191.2 hd12.1 (by norm_num)) (imul_nx (-20580309/5000000000) (20580309/5000000000) pt191.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4938187083/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-38526819/39062500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-206304049/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-39202429/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-176470291/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1116969/4000000) := imul_px (-176470291/625000000) (-1116969/4000000) hp12 hc12 (by norm_num)
  have hi12 : (-471836777/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-88793459/2000000000) := imul_px (-471836777/10000000000) (-88793459/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1683285659/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1312841523/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (734047769/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (824802969/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp109 rp110 h1 h2
  have hx13r : (58709125842915650511/1638400000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3670186035592991087/102400000000000000) := imul_nn (58709125842915650511/1638400000000000000) (3670186035592991087/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2315797/524288) (2320363/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9055/2048) (2283/524288) (by norm_num) hx13
  have hc13r : (-727709733/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2827383713/10000000000) := cos_encl2 _ (9055/2048) (isub (-727709733/2500000000) (-2827383713/10000000000) (imul_py (-717281231/2500000000) (-2869097721/10000000000) pt192.1 hd13.1 (by norm_num)) (imul_nx (-5214251/1250000000) (5214251/1250000000) pt192.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9592061493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1195872949/1250000000) := sin_encl2 _ (9055/2048) (iadd (-9592061493/10000000000) (-1195872949/1250000000) (imul_py (-4789783977/5000000000) (-9579477131/10000000000) pt192.2 hd13.1 (by norm_num)) (imul_nx (-12493539/10000000000) (12493539/10000000000) pt192.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-727709733/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2827383713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9592061493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1195872949/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-199818357/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-192154331/2500000000) := imul_px (-199818357/2500000000) (-192154331/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-105353543/400000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2600761013/10000000000) := imul_px (-105353543/400000000) (-2600761013/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2482559087/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2081458847/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (302352501/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (698450863/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp112 rp113 h1 h2
  have hx14r : (755067290219277131/20480000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4720283916184689871/128000000000000000) := imul_nn (755067290219277131/20480000000000000) (4720283916184689871/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5717455/1048576) (5726769/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (1397/256) (4657/1048576) (by norm_num) hx14
  have hc14r : (1348872651/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6809745983/10000000000) := cos_encl2 _ (1397/256) (isub (1348872651/2000000000) (6809745983/10000000000) (imul_nn (6777021199/10000000000) (6777088039/10000000000) pt193.1 hd14.1 (by norm_num)) (imul_nx (-4082243/1250000000) (4082243/1250000000) pt193.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1845850671/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7323132523/10000000000) := sin_encl2 _ (1397/256) (iadd (-1845850671/2500000000) (-7323132523/10000000000) (imul_py (-1470660773/2000000000) (-3676615671/5000000000) pt193.2 hd14.1 (by norm_num)) (imul_px (-30098819/10000000000) (30098819/10000000000) pt193.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1348872651/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6809745983/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1845850671/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7323132523/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1765722881/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (900658389/5000000000) := imul_nn (1765722881/10000000000) (900658389/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1953060681/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-383449769/2000000000) := imul_px (-1953060681/10000000000) (-383449769/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-358418103/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-280142069/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-82535409/500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-609398991/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp115 rp116 h1 h2
  have hx15r : (61984561053006991919/1638400000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (151365196592126231/4000000000000000) := imul_nn (61984561053006991919/1638400000000000000) (151365196592126231/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (139665/1048576) (149103/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (141/1024) (4719/1048576) (by norm_num) hx15
  have hc15r : (9899072121/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2477881739/2500000000) := cos_encl2 _ (141/1024) (isub (9899072121/10000000000) (2477881739/2500000000) (imul_nn (9905249383/10000000000) (4952674847/5000000000) pt194.1 hd15.1 (by norm_num)) (imul_px (-3088631/5000000000) (3088631/5000000000) pt194.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1328014247/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (283436801/2000000000) := sin_encl2 _ (141/1024) (iadd (1328014247/10000000000) (283436801/2000000000) (imul_nn (54903687/400000000) (1372606077/10000000000) pt194.2 hd15.1 (by norm_num)) (imul_px (-5572241/1250000000) (5572241/1250000000) pt194.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9899072121/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2477881739/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1328014247/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (283436801/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1251210499/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (253221809/1000000000) := imul_nn (1251210499/5000000000) (253221809/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (335713357/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (362065199/10000000000) := imul_nn (335713357/10000000000) (362065199/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (223198099/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2252076021/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1314994823/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-856732783/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp118 rp119 h1 h2
  have hx16r : (31730891631662427269/819200000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9918243006635458221/256000000000000000) := imul_nn (31730891631662427269/819200000000000000) (9918243006635458221/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1085153/1048576) (1094943/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2129/2048) (4895/1048576) (by norm_num) hx16
  have hc16r : (5025772497/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2553162293/5000000000) := cos_encl2 _ (2129/2048) (isub (5025772497/10000000000) (2553162293/5000000000) (imul_nn (253301047/500000000) (5066076143/10000000000) pt195.1 hd16.1 (by norm_num)) (imul_px (-40248443/10000000000) (40248443/10000000000) pt195.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8598023783/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1729083401/2000000000) := sin_encl2 _ (2129/2048) (iadd (8598023783/10000000000) (1729083401/2000000000) (imul_nn (8621673421/10000000000) (8621767367/10000000000) pt195.2 hd16.1 (by norm_num)) (imul_px (-11824819/5000000000) (11824819/5000000000) pt195.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5025772497/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2553162293/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8598023783/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1729083401/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (49180773/400000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1262830741/10000000000) := imul_nn (49180773/400000000) (1262830741/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1051722537/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (133629607/625000000) := imul_nn (1051722537/5000000000) (133629607/625000000) hp16 hs16 (by norm_num)
  have hS16 : (3015104117/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1757453381/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (788450251/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1281340929/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp121 rp122 h1 h2
  have hx17r : (16212355058020303091/409600000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40540449740113201299/1024000000000000000) := imul_nn (16212355058020303091/409600000000000000) (40540449740113201299/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (246655/131072) (247937/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (483/256) (641/131072) (by norm_num) hx17
  have hc17r : (-3153417909/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-382551557/1250000000) := cos_encl2 _ (483/256) (isub (-3153417909/10000000000) (-382551557/1250000000) (imul_py (-606823/1953125) (-621379321/2000000000) pt196.1 hd17.1 (by norm_num)) (imul_px (-46484149/10000000000) (46484149/10000000000) pt196.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (474489699/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4760148103/5000000000) := sin_encl2 _ (483/256) (iadd (474489699/500000000) (4760148103/5000000000) (imul_nn (475249413/500000000) (4752550963/5000000000) pt196.2 hd17.1 (by norm_num)) (imul_nx (-379857/250000000) (379857/250000000) pt196.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3153417909/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-382551557/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (474489699/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4760148103/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-378199463/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-45375601/625000000) := imul_px (-378199463/5000000000) (-45375601/625000000) hp17 hc17 (by norm_num)
  have hi17 : (2251226521/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2283598949/10000000000) := imul_nn (2251226521/10000000000) (2283598949/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2258705191/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1394448573/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (759919193/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1782469939/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp124 rp125 h1 h2
  have hx18r : (8269714895807972767/204800000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2067916474187451577/51200000000000000) := imul_nn (8269714895807972767/204800000000000000) (2067916474187451577/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1405211/524288) (1410277/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5499/2048) (2533/524288) (by norm_num) hx18
  have hc18r : (-1799431291/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2238613747/2500000000) := cos_encl2 _ (5499/2048) (isub (-1799431291/2000000000) (-2238613747/2500000000) (imul_py (-89758581/100000000) (-8975753343/10000000000) pt197.1 hd18.1 (by norm_num)) (imul_px (-4259671/2000000000) (4259671/2000000000) pt197.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4364981183/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2225881507/5000000000) := sin_encl2 _ (5499/2048) (iadd (4364981183/10000000000) (2225881507/5000000000) (imul_nn (4408346373/10000000000) (4305076/9765625) pt197.2 hd18.1 (by norm_num)) (imul_nx (-4336519/1000000000) (4336519/1000000000) pt197.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1799431291/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2238613747/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4364981183/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2225881507/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-2096842983/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-51586473/250000000) := imul_px (-2096842983/10000000000) (-51586473/250000000) hp18 hc18 (by norm_num)
  have hi18 : (1005863491/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1037510917/10000000000) := imul_nn (1005863491/10000000000) (1037510917/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (2529097/156250000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (362719113/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4045540263/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (920490159/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp127 rp128 h1 h2
  have hx19r : (67395263794119106611/1638400000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5266497169113176353/128000000000000000) := imul_nn (67395263794119106611/1638400000000000000) (5266497169113176353/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1801167/524288) (1806385/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3523/1024) (2609/524288) (by norm_num) hx19
  have hc19r : (-149553841/156250000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4771013153/5000000000) := cos_encl2 _ (3523/1024) (isub (-149553841/156250000) (-4771013153/5000000000) (imul_py (-955679523/1000000000) (-95566769/100000000) pt198.1 hd19.1 (by norm_num)) (imul_nx (-7325297/5000000000) (7325297/5000000000) pt198.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2991647051/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2896496159/10000000000) := sin_encl2 _ (3523/1024) (iadd (-2991647051/10000000000) (-2896496159/10000000000) (imul_py (-368011229/1250000000) (-1472026689/5000000000) pt198.2 hd19.1 (by norm_num)) (imul_nx (-47557219/10000000000) (47557219/10000000000) pt198.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-149553841/156250000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4771013153/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2991647051/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2896496159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2170730553/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-267413451/1250000000) := imul_px (-2170730553/10000000000) (-267413451/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-339241311/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-649389979/10000000000) := imul_px (-339241311/5000000000) (-649389979/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-401773669/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-706934691/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3367057641/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (247066301/625000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp130 rp131 h1 h2
  have hx20r : (68569316009355738561/1638400000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (42865933102296878083/1024000000000000000) := imul_nn (68569316009355738561/1638400000000000000) (42865933102296878083/1024000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4353973/1048576) (4364363/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4257/1024) (5195/1048576) (by norm_num) hx20
  have hc20r : (-664114503/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5228645933/10000000000) := cos_encl2 _ (4257/1024) (isub (-664114503/1250000000) (-5228645933/10000000000) (imul_py (-5270813323/10000000000) (-2635374317/5000000000) pt199.1 hd20.1 (by norm_num)) (imul_nx (-42102701/10000000000) (42102701/10000000000) pt199.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8524261833/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-66186959/78125000) := sin_encl2 _ (4257/1024) (iadd (-8524261833/10000000000) (-66186959/78125000) (imul_py (-8498148441/10000000000) (-531127759/625000000) pt199.2 hd20.1 (by norm_num)) (imul_nx (-1632087/625000000) (1632087/625000000) pt199.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-664114503/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5228645933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8524261833/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-66186959/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-146772997/1250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-71382159/625000000) := imul_px (-146772997/1250000000) (-71382159/625000000) hp20 hc20 (by norm_num)
  have hi20 : (-470977313/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1850558529/10000000000) := imul_px (-470977313/2500000000) (-1850558529/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-3183052321/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1277991963/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1483148389/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2102502287/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp133 rp134 h1 h2
  have hx21r : (69686074077029867609/1638400000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (272275447258733093/6400000000000000) := imul_nn (69686074077029867609/1638400000000000000) (272275447258733093/6400000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2534303/524288) (2539617/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (4955/1024) (2657/524288) (by norm_num) hx21
  have hc21r : (1211123053/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1311686153/10000000000) := cos_encl2 _ (4955/1024) (isub (1211123053/10000000000) (1311686153/10000000000) (imul_nn (1261396503/10000000000) (1261412703/10000000000) pt200.1 hd21.1 (by norm_num)) (imul_nx (-1005469/200000000) (1005469/200000000) pt200.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4963257751/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239200359/1250000000) := sin_encl2 _ (4955/1024) (iadd (-4963257751/5000000000) (-1239200359/1250000000) (imul_py (-4960061441/5000000000) (-2479998873/2500000000) pt200.2 hd21.1 (by norm_num)) (imul_px (-319631/500000000) (319631/500000000) pt200.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1211123053/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1311686153/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4963257751/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1239200359/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (258076481/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (70712417/2500000000) := imul_nn (258076481/10000000000) (70712417/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-2140536137/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2112475479/10000000000) := imul_px (-2140536137/10000000000) (-2112475479/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-18281099/62500000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1136567129/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-164346937/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-1246649/1250000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp136 rp137 h1 h2
  have hx22r : (70750870714896910597/1638400000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (44229726465116978817/1024000000000000000) := imul_nn (70750870714896910597/1638400000000000000) (44229726465116978817/1024000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5749919/1048576) (5760865/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11241/2048) (5473/1048576) (by norm_num) hx22
  have hc22r : (87121039/125000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7044255491/10000000000) := cos_encl2 _ (11241/2048) (isub (87121039/125000000) (7044255491/10000000000) (imul_nn (3503460791/5000000000) (7007017029/10000000000) pt201.1 hd22.1 (by norm_num)) (imul_nx (-18619231/5000000000) (18619231/5000000000) pt201.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3585558221/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3548936787/5000000000) := sin_encl2 _ (11241/2048) (iadd (-3585558221/5000000000) (-3548936787/5000000000) (imul_py (-17836359/25000000) (-445902901/625000000) pt201.2 hd22.1 (by norm_num)) (imul_px (-18286421/5000000000) (18286421/5000000000) pt201.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (87121039/125000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7044255491/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3585558221/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3548936787/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (5801947/40000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (741908383/5000000000) := imul_nn (5801947/40000000) (741908383/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1510539023/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-92322809/625000000) := imul_px (-1510539023/10000000000) (-92322809/625000000) hp22 hs22 (by norm_num)
  have hS22 : (-147448909/1000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-197329373/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2167926771/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-185892267/1250000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (863927/4194304) := rpow_mid 23 (by norm_num) rp139 rp140 h1 h2
  have hx23r : (35884163554190353567/819200000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (44865786735743042523/1024000000000000000) := imul_nn (35884163554190353567/819200000000000000) (44865786735743042523/1024000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3200561/524288) (3206095/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (12513/2048) (2767/524288) (by norm_num) hx23
  have hc23r : (492046713/500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2464818647/2500000000) := cos_encl2 _ (12513/2048) (isub (492046713/500000000) (2464818647/2500000000) (imul_nn (9850035833/10000000000) (1970034603/2000000000) pt202.1 hd23.1 (by norm_num)) (imul_nx (-9101573/10000000000) (9101573/10000000000) pt202.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-888270541/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1672545853/10000000000) := sin_encl2 _ (12513/2048) (iadd (-888270541/5000000000) (-1672545853/10000000000) (imul_py (-1724555477/10000000000) (-862265729/5000000000) pt202.2 hd23.1 (by norm_num)) (imul_px (-10397121/2000000000) (10397121/2000000000) pt202.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (492046713/500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2464818647/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-888270541/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1672545853/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1001160367/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1015388193/5000000000) := imul_nn (1001160367/5000000000) (1015388193/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-365925267/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-170155249/5000000000) := imul_px (-365925267/10000000000) (-170155249/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (131957911/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (620729447/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1266926019/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-913724317/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1691193/8388608) := rpow_mid 24 (by norm_num) rp142 rp143 h1 h2
  have hx24r : (72742474122812505889/1638400000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (45474772258461594487/1024000000000000000) := imul_nn (72742474122812505889/1638400000000000000) (45474772258461594487/1024000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (109079/262144) (111849/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (863/2048) (1385/262144) (by norm_num) hx24
  have hc24r : (455174423/500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (285838639/312500000) := cos_encl2 _ (863/2048) (isub (455174423/500000000) (285838639/312500000) (imul_nn (9125098773/10000000000) (1825045227/2000000000) pt203.1 hd24.1 (by norm_num)) (imul_px (-21610313/10000000000) (21610313/10000000000) pt203.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4041993677/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2069237199/5000000000) := sin_encl2 _ (863/2048) (iadd (4041993677/10000000000) (2069237199/5000000000) (imul_nn (4090205493/10000000000) (2045131291/5000000000) pt203.2 hd24.1 (by norm_num)) (imul_px (-6026477/1250000000) (6026477/1250000000) pt203.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (455174423/500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (285838639/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4041993677/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (2069237199/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1812671293/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1844056341/10000000000) := imul_nn (1812671293/10000000000) (1844056341/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (402417487/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (417170461/5000000000) := imul_nn (402417487/5000000000) (417170461/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (2340502937/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (617103047/2000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-216127133/1250000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-3879327/39062500) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3313519/16777216) := rpow_mid 25 (by norm_num) rp145 rp146 h1 h2
  have hx25r : (9209606094423327823/204800000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (46058894178051937591/1024000000000000000) := imul_nn (9209606094423327823/204800000000000000) (46058894178051937591/1024000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1034207/1048576) (1045537/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (2031/2048) (5665/1048576) (by norm_num) hx25
  have hc25r : (67842347/125000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1103580387/2000000000) := cos_encl2 _ (2031/2048) (isub (67842347/125000000) (1103580387/2000000000) (imul_nn (5472604913/10000000000) (2736342391/5000000000) pt204.1 hd25.1 (by norm_num)) (imul_px (-45217153/10000000000) (45217153/10000000000) pt204.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1042485309/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (839913769/1000000000) := sin_encl2 _ (2031/2048) (iadd (1042485309/1250000000) (839913769/1000000000) (imul_nn (523090563/625000000) (4184785577/5000000000) pt204.2 hd25.1 (by norm_num)) (imul_px (-3695817/1250000000) (3695817/1250000000) pt204.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (67842347/125000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (1103580387/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1042485309/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (839913769/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (211704023/2000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (1089791829/10000000000) := imul_nn (211704023/2000000000) (1089791829/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (162655291/1000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (829419563/5000000000) := imul_nn (162655291/1000000000) (829419563/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (849755763/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (521913383/1250000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-51232077/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (332865707/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3248675/16777216) := rpow_mid 26 (by norm_num) rp148 rp149 h1 h2
  have hx26r : (74574571658752071393/1638400000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (46620103362562249729/1024000000000000000) := imul_nn (74574571658752071393/1638400000000000000) (46620103362562249729/1024000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1608457/1048576) (1620215/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3153/2048) (5879/1048576) (by norm_num) hx26
  have hc26r : (256360559/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (73688753/2000000000) := cos_encl2 _ (3153/2048) (isub (256360559/10000000000) (73688753/2000000000) (imul_nn (156199853/5000000000) (156202309/5000000000) pt205.1 hd26.1 (by norm_num)) (imul_px (-56039147/10000000000) (56039147/10000000000) pt205.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (312287823/312500000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9996870521/10000000000) := sin_encl2 _ (3153/2048) (iadd (312287823/312500000) (9996870521/10000000000) (imul_nn (249874047/250000000) (9995118977/10000000000) pt205.2 hd26.1 (by norm_num)) (imul_px (-218943/1250000000) (218943/1250000000) pt205.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (256360559/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (73688753/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (312287823/312500000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9996870521/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (49012827/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (71344021/10000000000) := imul_nn (49012827/10000000000) (71344021/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (1910572741/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (967877607/5000000000) := imul_nn (1910572741/10000000000) (967877607/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (3448035879/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (849330217/2000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1808108587/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (650371657/2500000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3187477/16777216) := rpow_mid 27 (by norm_num) rp208 rp209 h1 h2
  have hx27r : (9429801253243932047/204800000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (47160129715668821761/1024000000000000000) := imul_nn (9429801253243932047/204800000000000000) (47160129715668821761/1024000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (1080695/524288) (1086601/524288) hx27r (by norm_num)
  have hd27 := dtrig _ (4233/2048) (2953/524288) (by norm_num) hx27
  have hc27r : (-1202377863/2500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-294398003/625000000) := cos_encl2 _ (4233/2048) (isub (-1202377863/2500000000) (-294398003/625000000) (imul_py (-2379988751/5000000000) (-2379950999/5000000000) pt206.1 hd27.1 (by norm_num)) (imul_px (-990679/200000000) (990679/200000000) pt206.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (547969711/625000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (352851003/400000000) := sin_encl2 _ (4233/2048) (iadd (547969711/625000000) (352851003/400000000) (imul_nn (2198581369/2500000000) (351778599/400000000) pt206.2 hd27.1 (by norm_num)) (imul_nx (-268101/100000000) (268101/100000000) pt206.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-1202377863/2500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-294398003/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (547969711/625000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (352851003/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-913751551/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-441733313/5000000000) := imul_px (-913751551/10000000000) (-441733313/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (822208281/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1675940241/10000000000) := imul_nn (822208281/5000000000) (1675940241/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (316785541/1250000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3363184459/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3452525149/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4277426869/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (782399/4194304) := rpow_mid 28 (by norm_num) rp210 rp211 h1 h2
  have hx28r : (38135414516689295681/819200000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (5960064292013734017/128000000000000000) := imul_nn (38135414516689295681/819200000000000000) (5960064292013734017/128000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (673625/262144) (676519/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (2637/1024) (1447/262144) (by norm_num) hx28
  have hc28r : (-8468015533/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8408648263/10000000000) := cos_encl2 _ (2637/1024) (isub (-8468015533/10000000000) (-8408648263/10000000000) (imul_py (-527399761/625000000) (-421913381/500000000) pt207.1 hd28.1 (by norm_num)) (imul_px (-29619357/10000000000) (29619357/10000000000) pt207.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (5319294139/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2706266769/5000000000) := sin_encl2 _ (2637/1024) (iadd (5319294139/10000000000) (2706266769/5000000000) (imul_nn (1341468241/2500000000) (5365954713/10000000000) pt207.2 hd28.1 (by norm_num)) (imul_nx (-1863153/400000000) (1863153/400000000) pt207.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-8468015533/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-8408648263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (5319294139/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (2706266769/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-1579610559/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-154824943/1000000000) := imul_px (-1579610559/10000000000) (-154824943/1000000000) hp28 hc28 (by norm_num)
  have hi28 : (195883901/2000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (50482283/500000000) := imul_nn (195883901/2000000000) (50482283/500000000) hp28 hs28 (by norm_num)
  have hS28 : (954673769/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (1814935029/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (2215972327/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (5287072529/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have e1 := imul_py (-36015117/400000000) (-93975699/2000000000) hM hS28 (by norm_num)
  have e2 := imul_nn (773947/125000) (36939805087/5000000000) hT hI28 (by norm_num)
  have e3 := icmul (-11057273913/2500000000) (-1083774601/250000000) (((28:ℕ)):ℝ) (by positivity) hr28 (by norm_num)
  have hPR : (16786286423/10000000000) ≤ PRe 28 σ t ∧ PRe 28 σ t ≤ (30058747639/10000000000) := iadd (16786286423/10000000000) (30058747639/10000000000) (iadd (2440615283/400000000) (73409731679/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2667422839/2000000000) (12680617837/5000000000) hT hS28 (by norm_num)
  have f2 := imul_py (-1311441819/5000000000) (-2181347759/10000000000) hM hI28 (by norm_num)
  have f3 := icmul (1371187307/500000000) (353375981/125000000) (((28:ℕ)):ℝ) (by positivity) hi28 (by norm_num)
  have hPI : (-6375808263/5000000000) ≤ PIm 28 σ t ∧ PIm 28 σ t ≤ (140093293/2500000000) := isub (-6375808263/5000000000) (140093293/2500000000) (isub (7759230977/5000000000) (1749007457/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (129/256) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (1/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (95253627/1250000000) (391817463/5000000000) hM hr28 (by norm_num)
  have u2 := imul_nn (2736564093/2000000000) (3527104431/2500000000) hT hi28 (by norm_num)
  have hY := iadd (14444849481/10000000000) (297841053/200000000) u1 u2 (by norm_num)
  have v1 := imul_px (-22072897939/10000000000) (-5407391541/2500000000) hT hr28 (by norm_num)
  have v2 := imul_py (-250439451/5000000000) (-482058037/10000000000) hM hi28 (by norm_num)
  have hYI := isub (-10795419951/5000000000) (-10564343631/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-100769043/400000000) (-1240081787/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1955143365861/10000000000) (-977091649249/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1091432571/10000000000) (2183380127/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (302556317801/10000000000) (77209127627/2500000000) hw hr28 (by norm_num)
  have g2 := imul_nn (53448517/5000000000) (220444027/10000000000) hwi hi28 (by norm_num)
  have hZ := iadd (60532642967/2000000000) (61811390907/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-344889031/10000000000) (-33796197/2000000000) hwi hr28 (by norm_num)
  have g4 := imul_py (-98700100701/5000000000) (-191396523889/10000000000) hw hi28 (by norm_num)
  have hZI := isub (95525817429/5000000000) (197231220417/10000000000) g3 g4 (by norm_num)
  have hPR2 : (409641739/400000000) ≤ PRe2 28 σ t ∧ PRe2 28 σ t ≤ (742379227/312500000) := PRe2_encl 28 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-1618666839/10000000000) ≤ PIm2 28 σ t ∧ PIm2 28 σ t ≤ (11942790803/10000000000) := PIm2_encl 28 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (409641739/400000000)^2 ≤ PRe2 28 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 28 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 28 σ t (129/256) (65/128) (14309/1024) (782399/4194304) (409641739/400000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp28.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (28591/2048) ≤ t) (h4 : t ≤ (114391/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28591/2048) ≤ t ∧ t ≤ (114391/8192) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp212 rp213 h1 h2
  have hx2r : (9908885519681384637/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39644899565767181047/4096000000000000000) := imul_nn (9908885519681384637/1024000000000000000) (39644899565767181047/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3558149/1048576) (3560699/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (869/256) (1275/1048576) (by norm_num) hx2
  have hc2r : (-9684855069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1209845269/1250000000) := cos_encl2 _ (869/256) (isub (-9684855069/10000000000) (-1209845269/1250000000) (imul_py (-968181219/1000000000) (-9681805031/10000000000) pt75.1 hd2.1 (by norm_num)) (imul_nx (-3042879/10000000000) (3042879/10000000000) pt75.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-628568437/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2490726993/10000000000) := sin_encl2 _ (869/256) (iadd (-628568437/2500000000) (-2490726993/10000000000) (imul_py (-156406331/625000000) (-500499889/2000000000) pt75.2 hd2.1 (by norm_num)) (imul_nx (-2943113/2500000000) (2943113/2500000000) pt75.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9684855069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1209845269/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-628568437/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2490726993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-851405461/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1357710067/2000000000) := imul_px (-851405461/1250000000) (-1357710067/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1768258903/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1746961573/10000000000) := imul_px (-1768258903/10000000000) (-1746961573/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (398594539/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (642289933/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1768258903/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1746961573/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp214 rp215 h1 h2
  have hx3r : (15705211972641643099/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125671358313135464609/8192000000000000000) := imul_nn (15705211972641643099/1024000000000000000) (125671358313135464609/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1452565/524288) (1454571/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2839/1024) (1003/524288) (by norm_num) hx3
  have hc3r : (-466665613/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2329872563/2500000000) := cos_encl2 _ (2839/1024) (isub (-466665613/500000000) (-2329872563/2500000000) (imul_py (-932640979/1000000000) (-4663196361/5000000000) pt78.1 hd3.1 (by norm_num)) (imul_px (-690247/1000000000) (690247/1000000000) pt78.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7012127/19531250) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (226618737/625000000) := sin_encl2 _ (2839/1024) (iadd (7012127/19531250) (226618737/625000000) (imul_nn (1804025553/5000000000) (360805771/1000000000) pt78.2 hd3.1 (by norm_num)) (imul_nx (-8921041/5000000000) (8921041/5000000000) pt78.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-466665613/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2329872563/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7012127/19531250) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (226618737/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5342540123/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1062356217/2000000000) := imul_px (-5342540123/10000000000) (-1062356217/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (255786581/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (518881041/2500000000) := imul_nn (255786581/1250000000) (518881041/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-2153783811/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-105016571/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (55606749/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (328562591/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp216 rp217 h1 h2
  have hx4r : (19817771039376064089/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7928979913148357249/409600000000000000) := imul_nn (19817771039376064089/1024000000000000000) (7928979913148357249/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (527863/1048576) (533001/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (259/512) (2569/1048576) (by norm_num) hx4
  have hc4r : (1747137177/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4379727723/5000000000) := cos_encl2 _ (259/512) (isub (1747137177/2000000000) (4379727723/5000000000) (imul_nn (4373778769/5000000000) (8747583793/10000000000) pt81.1 hd4.1 (by norm_num)) (imul_px (-11871653/10000000000) (11871653/10000000000) pt81.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (150754613/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2433512567/5000000000) := sin_encl2 _ (259/512) (iadd (150754613/312500000) (2433512567/5000000000) (imul_nn (4845579103/10000000000) (4845593647/10000000000) pt81.2 hd4.1 (by norm_num)) (imul_px (-21431487/10000000000) (21431487/10000000000) pt81.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1747137177/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4379727723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (150754613/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2433512567/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1074364103/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4332550907/10000000000) := imul_nn (1074364103/2500000000) (4332550907/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2373203933/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (481459933/2000000000) := imul_nn (2373203933/10000000000) (481459933/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2143672601/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2232219487/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1325618839/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (170991391/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp218 rp219 h1 h2
  have hx5r : (46015439354376677697/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18410521224135094109/819200000000000000) := imul_nn (46015439354376677697/2048000000000000000) (18410521224135094109/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1897355/524288) (1900149/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7417/2048) (1397/524288) (by norm_num) hx5
  have hc5r : (-8882302441/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8857662629/10000000000) := cos_encl2 _ (7417/2048) (isub (-8882302441/10000000000) (-8857662629/10000000000) (imul_py (-221749957/250000000) (-886996679/1000000000) pt84.1 hd5.1 (by norm_num)) (imul_nx (-12304161/10000000000) (12304161/10000000000) pt84.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4641332233/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-918809289/2000000000) := sin_encl2 _ (7417/2048) (iadd (-4641332233/10000000000) (-918809289/2000000000) (imul_py (-18037881/39062500) (-2308840571/5000000000) pt84.2 hd5.1 (by norm_num)) (imul_nx (-23634697/10000000000) (23634697/10000000000) pt84.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8882302441/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8857662629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4641332233/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-918809289/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-196132711/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3887254279/10000000000) := imul_px (-196132711/500000000) (-3887254279/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2049732217/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2016133087/10000000000) := imul_px (-2049732217/10000000000) (-2016133087/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1778981619/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-206879349/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (601505461/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (719729169/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp220 rp221 h1 h2
  have hx6r : (51228194984672616511/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (40992231488913649499/1638400000000000000) := imul_nn (51228194984672616511/2048000000000000000) (40992231488913649499/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6463279/1048576) (6469841/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6315/1024) (3281/1048576) (by norm_num) hx6
  have hc6r : (9928895569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4968099611/5000000000) := cos_encl2 _ (6315/1024) (isub (9928895569/10000000000) (4968099611/5000000000) (imul_nn (9932523083/10000000000) (2483142927/2500000000) pt87.1 hd6.1 (by norm_num)) (imul_nx (-1813757/5000000000) (1813757/5000000000) pt87.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-47615901/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-564116853/5000000000) := sin_encl2 _ (6315/1024) (iadd (-47615901/400000000) (-564116853/5000000000) (imul_py (-579659227/5000000000) (-1159312777/10000000000) pt87.2 hd6.1 (by norm_num)) (imul_px (-31079071/10000000000) (31079071/10000000000) pt87.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9928895569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4968099611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-47615901/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-564116853/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (158769169/400000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (800010151/2000000000) := imul_nn (158769169/400000000) (800010151/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-479222529/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-225514417/5000000000) := imul_px (-479222529/10000000000) (-225514417/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1095123803/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2345015963/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (30570733/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (53740067/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp222 rp223 h1 h2
  have hx7r : (55635517071613749989/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55648651965172057941/2048000000000000000) := imul_nn (55635517071613749989/2048000000000000000) (55648651965172057941/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2131553/1048576) (2138527/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2085/1024) (3487/1048576) (by norm_num) hx7
  have hc7r : (-564619253/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4457491849/10000000000) := cos_encl2 _ (2085/1024) (isub (-564619253/1250000000) (-4457491849/10000000000) (imul_py (-4487235343/10000000000) (-448721053/1000000000) pt90.1 hd7.1 (by norm_num)) (imul_px (-29718681/10000000000) (29718681/10000000000) pt90.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8921734723/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1790325681/2000000000) := sin_encl2 _ (2085/1024) (iadd (8921734723/10000000000) (1790325681/2000000000) (imul_nn (1117082107/1250000000) (279272071/312500000) pt90.2 hd7.1 (by norm_num)) (imul_nx (-14922133/10000000000) (14922133/10000000000) pt90.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-564619253/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4457491849/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8921734723/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1790325681/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1681490883/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-823394313/5000000000) := imul_px (-1681490883/10000000000) (-823394313/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (824017843/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (333235217/1000000000) := imul_nn (824017843/2500000000) (333235217/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (508756723/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (698227337/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26705893/78125000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (720210501/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp224 rp225 h1 h2
  have hx8r : (59453313118141458491/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (237869397394400042257/8192000000000000000) := imul_nn (59453313118141458491/2048000000000000000) (237869397394400042257/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1021503/262144) (1023425/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (1997/512) (961/262144) (by norm_num) hx8
  have hc8r : (-7281859281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7231363761/10000000000) := cos_encl2 _ (1997/512) (isub (-7281859281/10000000000) (-7231363761/10000000000) (imul_py (-3628317951/5000000000) (-362829357/500000000) pt93.1 hd8.1 (by norm_num)) (imul_nx (-25223379/10000000000) (25223379/10000000000) pt93.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3453549509/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6853848229/10000000000) := sin_encl2 _ (1997/512) (iadd (-3453549509/5000000000) (-6853848229/10000000000) (imul_py (-6880496741/10000000000) (-3440225253/5000000000) pt93.2 hd8.1 (by norm_num)) (imul_nx (-26602277/10000000000) (26602277/10000000000) pt93.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7281859281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7231363761/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3453549509/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6853848229/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2533040071/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2495122851/10000000000) := imul_px (-2533040071/10000000000) (-2495122851/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2402677381/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-147804013/625000000) := imul_px (-2402677381/10000000000) (-147804013/625000000) hp8 hs8 (by norm_num)
  have hS8 : (-506070837/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-898447757/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1015676923/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1236188297/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp226 rp227 h1 h2
  have hx9r : (15705211972648276211/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251342716626169464401/8192000000000000000) := imul_nn (15705211972648276211/512000000000000000) (251342716626169464401/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1452565/262144) (1454571/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (2839/512) (1003/262144) (by norm_num) hx9
  have hc9r : (7370579669/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3711067009/5000000000) := cos_encl2 _ (2839/512) (isub (7370579669/10000000000) (3711067009/5000000000) (imul_nn (7396329773/10000000000) (3698191957/5000000000) pt96.1 hd9.1 (by norm_num)) (imul_nx (-3218763/1250000000) (3218763/1250000000) pt96.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-84479307/125000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-268067843/400000000) := sin_encl2 _ (2839/512) (iadd (-84479307/125000000) (-268067843/400000000) (imul_py (-6730044949/10000000000) (-3364997843/5000000000) pt96.2 hd9.1 (by norm_num)) (imul_px (-28299611/10000000000) (28299611/10000000000) pt96.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7370579669/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3711067009/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-84479307/125000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-268067843/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2394405461/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2431939267/10000000000) := imul_nn (2394405461/10000000000) (2431939267/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2214441759/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-68034751/312500000) := imul_px (-2214441759/10000000000) (-68034751/312500000) hp9 hs9 (by norm_num)
  have hS9 : (370122113/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (635043753/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-299691209/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-188184747/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp228 rp229 h1 h2
  have hx10r : (6583321039376600801/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131697505686391976379/4096000000000000000) := imul_nn (6583321039376600801/204800000000000000) (131697505686391976379/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (382221/524288) (386291/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1501/2048) (2035/524288) (by norm_num) hx10
  have hc10r : (7406281257/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7458273853/10000000000) := cos_encl2 _ (1501/2048) (isub (7406281257/10000000000) (7458273853/10000000000) (imul_nn (7432249561/10000000000) (7432305549/10000000000) pt99.1 hd10.1 (by norm_num)) (imul_px (-1623019/625000000) (1623019/625000000) pt99.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3330727633/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6719201977/10000000000) := sin_encl2 _ (1501/2048) (iadd (3330727633/5000000000) (6719201977/10000000000) (imul_nn (3345151711/5000000000) (6690353821/10000000000) pt99.2 hd10.1 (by norm_num)) (imul_px (-7212039/2500000000) (7212039/2500000000) pt99.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7406281257/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7458273853/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3330727633/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6719201977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2279718667/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (115823319/500000000) := imul_nn (2279718667/10000000000) (115823319/500000000) hp10 hc10 (by norm_num)
  have hi10 : (2050454661/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2086917937/10000000000) := imul_nn (2050454661/10000000000) (2086917937/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (132492039/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2951510133/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (34067593/400000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (572997101/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp230 rp231 h1 h2
  have hx11r : (34279111872275717747/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274297638150780493833/8192000000000000000) := imul_nn (34279111872275717747/1024000000000000000) (274297638150780493833/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (539955/262144) (542157/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4227/2048) (1101/262144) (by norm_num) hx11
  have hc11r : (-4771187081/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1174288829/2500000000) := cos_encl2 _ (4227/2048) (isub (-4771187081/10000000000) (-1174288829/2500000000) (imul_py (-4734192077/10000000000) (-59176879/125000000) pt102.1 hd11.1 (by norm_num)) (imul_px (-9248751/2500000000) (9248751/2500000000) pt102.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (549275703/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8828255981/10000000000) := sin_encl2 _ (4227/2048) (iadd (549275703/625000000) (8828255981/10000000000) (imul_nn (8808294769/10000000000) (440418623/500000000) pt102.2 hd11.1 (by norm_num)) (imul_nx (-19883521/10000000000) (19883521/10000000000) pt102.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4771187081/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1174288829/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (549275703/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8828255981/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-141186899/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-688500957/5000000000) := imul_px (-141186899/1000000000) (-688500957/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1288190223/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (326552403/1250000000) := imul_nn (1288190223/5000000000) (326552403/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (123797179/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1574508219/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3428070271/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1879206713/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp232 rp233 h1 h2
  have hx12r : (71045966024061918233/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284250956576001259163/8192000000000000000) := imul_nn (71045966024061918233/2048000000000000000) (284250956576001259163/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (429193/131072) (430327/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (6715/2048) (567/131072) (by norm_num) hx12
  have hc12r : (-2477980929/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-618749793/625000000) := cos_encl2 _ (6715/2048) (isub (-2477980929/2500000000) (-618749793/625000000) (imul_py (-4953003273/5000000000) (-4952956929/5000000000) pt105.1 hd12.1 (by norm_num)) (imul_nx (-591717/1000000000) (591717/1000000000) pt105.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1410709633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-264998541/2000000000) := sin_encl2 _ (6715/2048) (iadd (-1410709633/10000000000) (-264998541/2000000000) (imul_py (-1367857569/10000000000) (-1367844769/10000000000) pt105.2 hd12.1 (by norm_num)) (imul_nx (-1339127/312500000) (1339127/312500000) pt105.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2477980929/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-618749793/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1410709633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-264998541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-280631501/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-69396493/250000000) := imul_px (-280631501/1000000000) (-69396493/250000000) hp12 hc12 (by norm_num)
  have hi12 : (-199703697/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-371514657/10000000000) := imul_px (-199703697/5000000000) (-371514657/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-78417161/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1201351501/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3028662877/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3386898769/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp234 rp235 h1 h2
  have hx13r : (73334467079155986009/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29340712194948483013/819200000000000000) := imul_nn (73334467079155986009/2048000000000000000) (29340712194948483013/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1151235/262144) (1153533/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (9003/2048) (1149/262144) (by norm_num) hx13
  have hc13r : (-1576530249/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3069720051/10000000000) := cos_encl2 _ (9003/2048) (isub (-1576530249/5000000000) (-3069720051/10000000000) (imul_py (-3111405219/10000000000) (-311137533/1000000000) pt108.1 hd13.1 (by norm_num)) (imul_nx (-41655279/10000000000) (41655279/10000000000) pt108.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-148707449/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9489910323/10000000000) := sin_encl2 _ (9003/2048) (iadd (-148707449/156250000) (-9489910323/10000000000) (imul_py (-380145567/400000000) (-2375886971/2500000000) pt108.2 hd13.1 (by norm_num)) (imul_nx (-13637561/10000000000) (13637561/10000000000) pt108.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1576530249/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3069720051/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-148707449/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9489910323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-857152699/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-826176419/10000000000) := imul_px (-857152699/10000000000) (-826176419/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2587251163/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-319261203/1250000000) := imul_px (-2587251163/10000000000) (-319261203/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-2425495919/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-25344099/125000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (220705857/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (166561829/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp236 rp237 h1 h2
  have hx14r : (943166101387537789/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37735550874015155429/1024000000000000000) := imul_nn (943166101387537789/25600000000000000) (37735550874015155429/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5689703/1048576) (5699225/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5561/1024) (4761/1048576) (by norm_num) hx14
  have hc14r : (51145423/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (413440987/625000000) := cos_encl2 _ (5561/1024) (isub (51145423/78125000) (413440987/625000000) (imul_nn (131616021/200000000) (3290434443/5000000000) pt111.1 hd14.1 (by norm_num)) (imul_nx (-17093453/5000000000) (17093453/5000000000) pt111.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7559300009/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-749946227/1000000000) := sin_encl2 _ (5561/1024) (iadd (-7559300009/10000000000) (-749946227/1000000000) (imul_py (-3764709973/5000000000) (-7529342333/10000000000) pt111.2 hd14.1 (by norm_num)) (imul_px (-29880063/10000000000) (29880063/10000000000) pt111.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (51145423/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (413440987/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7559300009/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-749946227/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (848186311/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (432967807/2500000000) := imul_nn (848186311/5000000000) (432967807/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-247385181/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1943276661/10000000000) := imul_px (-247385181/1250000000) (-1943276661/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-729123297/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-73914173/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-768834867/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-277616879/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp238 rp239 h1 h2
  have hx15r : (77425863299686439161/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1210064728728067069/32000000000000000) := imul_nn (77425863299686439161/2048000000000000000) (1210064728728067069/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (55711/524288) (60513/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (227/2048) (2401/524288) (by norm_num) hx15
  have hc15r : (9933465717/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4971850541/5000000000) := cos_encl2 _ (227/2048) (isub (9933465717/10000000000) (4971850541/5000000000) (imul_nn (993853129/1000000000) (9938635509/10000000000) pt114.1 hd15.1 (by norm_num)) (imul_px (-5065573/10000000000) (5065573/10000000000) pt114.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (530302139/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1151644719/10000000000) := sin_encl2 _ (227/2048) (iadd (530302139/5000000000) (1151644719/10000000000) (imul_nn (553059349/5000000000) (1106130299/10000000000) pt114.2 hd15.1 (by norm_num)) (imul_px (-2275721/500000000) (2275721/500000000) pt114.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9933465717/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4971850541/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (530302139/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1151644719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2484692097/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2513705873/10000000000) := imul_nn (2484692097/10000000000) (2513705873/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (66323153/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (36391079/1250000000) := imul_nn (66323153/2500000000) (36391079/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (2194461/12500000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2218049181/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-636188561/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-204834721/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp240 rp241 h1 h2
  have hx16r : (39635542078765365811/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79289799131458292079/2048000000000000000) := imul_nn (39635542078765365811/1024000000000000000) (79289799131458292079/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (528203/524288) (533173/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2073/2048) (2485/524288) (by norm_num) hx16
  have hc16r : (5259651551/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5340097781/10000000000) := cos_encl2 _ (2073/2048) (isub (5259651551/10000000000) (5340097781/10000000000) (imul_nn (5299844899/10000000000) (5299904433/10000000000) pt117.1 hd16.1 (by norm_num)) (imul_px (-10048337/2500000000) (10048337/2500000000) pt117.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8454820607/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2126289107/2500000000) := sin_encl2 _ (2073/2048) (iadd (8454820607/10000000000) (2126289107/2500000000) (imul_nn (847994089/1000000000) (1696007229/2000000000) pt117.2 hd16.1 (by norm_num)) (imul_px (-25120283/10000000000) (25120283/10000000000) pt117.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5259651551/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5340097781/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8454820607/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2126289107/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (318218851/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (81651147/625000000) := imul_nn (318218851/2500000000) (81651147/625000000) hp16 hc16 (by norm_num)
  have hi16 : (2046130451/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (83229131/400000000) := imul_nn (2046130451/10000000000) (83229131/400000000) hp16 hs16 (by norm_num)
  have hS16 : (757111051/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3524467533/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (773753329/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1261389391/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp242 rp243 h1 h2
  have hx17r : (20251100679971099029/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324094107640036984401/8192000000000000000) := imul_nn (20251100679971099029/512000000000000000) (324094107640036984401/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1943673/1048576) (1953671/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1903/1024) (4999/1048576) (by norm_num) hx17
  have hc17r : (-1441126237/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-139539407/500000000) := cos_encl2 _ (1903/1024) (isub (-1441126237/5000000000) (-139539407/500000000) (imul_py (-113461457/400000000) (-2836504189/10000000000) pt120.1 hd17.1 (by norm_num)) (imul_px (-45716049/10000000000) (45716049/10000000000) pt120.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1196954511/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9602790973/10000000000) := sin_encl2 _ (1903/1024) (iadd (1196954511/1250000000) (9602790973/10000000000) (imul_nn (9589159043/10000000000) (4794634009/5000000000) pt120.2 hd17.1 (by norm_num)) (imul_nx (-2704591/2000000000) (2704591/2000000000) pt120.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1441126237/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-139539407/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1196954511/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9602790973/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-170936571/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-654761003/10000000000) := imul_px (-170936571/2500000000) (-654761003/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1123294349/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (142377201/625000000) := imul_nn (1123294349/5000000000) (142377201/625000000) hp17 hs17 (by norm_num)
  have hS17 : (7327181/31250000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (286970653/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (3020342027/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3539424607/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp244 rp245 h1 h2
  have hx18r : (10329827366247793673/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16531625787880129523/409600000000000000) := imul_nn (10329827366247793673/256000000000000000) (16531625787880129523/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (347573/131072) (348875/131072) hx18r (by norm_num)
  have hd18 := dtrig _ (5441/2048) (651/131072) (by norm_num) hx18
  have hc18r : (-1774115453/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8824170259/10000000000) := cos_encl2 _ (5441/2048) (isub (-1774115453/2000000000) (-8824170259/10000000000) (imul_py (-4423714163/5000000000) (-4423659599/5000000000) pt123.1 hd18.1 (by norm_num)) (imul_px (-23148939/10000000000) (23148939/10000000000) pt123.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (923358977/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2352369027/5000000000) := sin_encl2 _ (5441/2048) (iadd (923358977/2000000000) (2352369027/5000000000) (imul_nn (186429509/400000000) (2330397607/5000000000) pt123.2 hd18.1 (by norm_num)) (imul_nx (-1098571/250000000) (1098571/250000000) pt123.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1774115453/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8824170259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (923358977/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2352369027/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-408826567/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2010606829/10000000000) := imul_px (-408826567/2000000000) (-2010606829/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (262986747/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (271039563/2500000000) := imul_nn (262986747/2500000000) (271039563/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (60113017/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (859099701/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (814457803/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4623582859/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp246 rp247 h1 h2
  have hx19r : (84184454853320781909/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42102164908241341547/1024000000000000000) := imul_nn (84184454853320781909/2048000000000000000) (42102164908241341547/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (893013/262144) (895659/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6987/2048) (1323/262144) (by norm_num) hx19
  have hc19r : (-4825548003/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-300751483/312500000) := cos_encl2 _ (6987/2048) (isub (-4825548003/5000000000) (-300751483/312500000) (imul_py (-9637633101/10000000000) (-9637510361/10000000000) pt126.1 hd19.1 (by norm_num)) (imul_nx (-2692581/2000000000) (2692581/2000000000) pt126.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-27162281/100000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1309457427/5000000000) := sin_encl2 _ (6987/2048) (iadd (-27162281/100000000) (-1309457427/5000000000) (imul_py (-166724279/625000000) (-266755449/1000000000) pt126.2 hd19.1 (by norm_num)) (imul_nx (-12159909/2500000000) (12159909/2500000000) pt126.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4825548003/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-300751483/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-27162281/100000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1309457427/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-67617617/312500000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-533255397/2500000000) := imul_px (-67617617/312500000) (-533255397/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-608974969/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-580442059/10000000000) := imul_px (-608974969/10000000000) (-580442059/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1863198659/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1273921887/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1731657023/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2526963/6250000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp248 rp249 h1 h2
  have hx20r : (85650981433155223959/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (342684810504217078817/8192000000000000000) := imul_nn (85650981433155223959/2048000000000000000) (342684810504217078817/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4322591/1048576) (4333281/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8453/2048) (5345/1048576) (by norm_num) hx20
  have hc20r : (-5564055761/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5478985973/10000000000) := cos_encl2 _ (8453/2048) (isub (-5564055761/10000000000) (-5478985973/10000000000) (imul_py (-1104311347/2000000000) (-5521484999/10000000000) pt129.1 hd20.1 (by norm_num)) (imul_nx (-21249513/5000000000) (21249513/5000000000) pt129.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8365555867/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16618313/20000000) := sin_encl2 _ (8453/2048) (iadd (-8365555867/10000000000) (-16618313/20000000) (imul_py (-8337410343/10000000000) (-1042162753/1250000000) pt129.2 hd20.1 (by norm_num)) (imul_nx (-7036381/2500000000) (7036381/2500000000) pt129.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5564055761/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5478985973/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8365555867/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-16618313/20000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-607690573/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-73929619/625000000) := imul_px (-607690573/5000000000) (-73929619/625000000) hp20 hc20 (by norm_num)
  have hi20 : (-913662561/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1793887489/10000000000) := imul_px (-913662561/5000000000) (-1793887489/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-615715961/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2456795791/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (408997231/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2249253311/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp250 rp251 h1 h2
  have hx21r : (87045941016923454271/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2176662288585766807/51200000000000000) := imul_nn (87045941016923454271/2048000000000000000) (2176662288585766807/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1259171/262144) (1261917/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (1231/256) (1373/262144) (by norm_num) hx21
  have hc21r : (227104397/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1012697969/10000000000) := cos_encl2 _ (1231/256) (isub (227104397/2500000000) (1012697969/10000000000) (imul_nn (96055119/1000000000) (960564367/10000000000) pt132.1 hd21.1 (by norm_num)) (imul_nx (-26066801/5000000000) (26066801/5000000000) pt132.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4979394963/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2487147833/2500000000) := sin_encl2 _ (1231/256) (iadd (-4979394963/5000000000) (-2487147833/2500000000) (imul_py (-9953758893/10000000000) (-1990724473/2000000000) pt132.2 hd21.1 (by norm_num)) (imul_px (-5031033/10000000000) (5031033/10000000000) pt132.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (227104397/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1012697969/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4979394963/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2487147833/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (191284983/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (107897333/5000000000) := imul_nn (191284983/10000000000) (107897333/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2122107293/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1047434659/5000000000) := imul_px (-2122107293/10000000000) (-1047434659/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1443647411/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-17928009/80000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-486118369/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (154383993/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp252 rp253 h1 h2
  have hx22r : (88375994783940651443/2048000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353587437282213734283/8192000000000000000) := imul_nn (88375994783940651443/2048000000000000000) (353587437282213734283/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5718121/1048576) (5729175/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11179/2048) (5527/1048576) (by norm_num) hx22
  have hc22r : (3374525661/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6826558793/10000000000) := cos_encl2 _ (11179/2048) (isub (3374525661/5000000000) (6826558793/10000000000) (imul_nn (678775791/1000000000) (1357570441/2000000000) pt135.1 hd22.1 (by norm_num)) (imul_nx (-9676647/2500000000) (9676647/2500000000) pt135.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-461196693/625000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1826872027/2500000000) := sin_encl2 _ (11179/2048) (iadd (-461196693/625000000) (-1826872027/2500000000) (imul_py (-1835842151/2500000000) (-229477081/312500000) pt135.2 hd22.1 (by norm_num)) (imul_px (-8944621/2500000000) (8944621/2500000000) pt135.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3374525661/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6826558793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-461196693/625000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1826872027/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (346928129/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (177587831/1250000000) := imul_nn (346928129/2500000000) (177587831/1250000000) hp22 hc22 (by norm_num)
  have hi22 : (-191963003/1250000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1502536019/10000000000) := imul_px (-191963003/1250000000) (-1502536019/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-749791153/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-820298477/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2021822393/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-674076013/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3413641/16777216) := rpow_mid 23 (by norm_num) rp254 rp255 h1 h2
  have hx23r : (44823457563801668873/1024000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (358672318854454006377/8192000000000000000) := imul_nn (44823457563801668873/1024000000000000000) (358672318854454006377/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (99513/16384) (99687/16384) hx23r (by norm_num)
  have hd23 := dtrig _ (6225/1024) (87/16384) (by norm_num) hx23
  have hc23r : (391262839/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2450808207/2500000000) := cos_encl2 _ (6225/1024) (isub (391262839/400000000) (2450808207/2500000000) (imul_nn (1224041609/1250000000) (9792470931/10000000000) pt138.1 hd23.1 (by norm_num)) (imul_nx (-10761897/10000000000) (10761897/10000000000) pt138.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2078698643/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-987336439/5000000000) := sin_encl2 _ (6225/1024) (iadd (-2078698643/10000000000) (-987336439/5000000000) (imul_py (-126668753/625000000) (-2026671473/10000000000) pt138.2 hd23.1 (by norm_num)) (imul_px (-10399719/2000000000) (10399719/2000000000) pt138.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (391262839/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2450808207/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2078698643/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-987336439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1966013899/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (9973263/50000000) := imul_nn (1966013899/10000000000) (9973263/50000000) hp23 hc23 (by norm_num)
  have hi23 : (-211475221/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-396892721/10000000000) := imul_px (-211475221/5000000000) (-396892721/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (466431593/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1174354123/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-488954567/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1745044747/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (208791/1048576) := rpow_mid 24 (by norm_num) rp256 rp257 h1 h2
  have hx24r : (90863737063451105591/2048000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (363540755707434499613/8192000000000000000) := imul_nn (90863737063451105591/2048000000000000000) (363540755707434499613/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (403447/1048576) (414729/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (799/2048) (5641/1048576) (by norm_num) hx24
  have hc24r : (461398859/500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1853806087/2000000000) := cos_encl2 _ (799/2048) (isub (461398859/500000000) (1853806087/2000000000) (imul_nn (9248436891/10000000000) (2312142681/2500000000) pt141.1 hd24.1 (by norm_num)) (imul_px (-20459711/10000000000) (20459711/10000000000) pt141.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (3753339283/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1926451481/5000000000) := sin_encl2 _ (799/2048) (iadd (3753339283/10000000000) (1926451481/5000000000) (imul_nn (760618721/2000000000) (23769679/62500000) pt141.2 hd24.1 (by norm_num)) (imul_px (-24877161/5000000000) (24877161/5000000000) pt141.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (461398859/500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1853806087/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (3753339283/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1926451481/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (453697307/2500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (115352281/625000000) := imul_nn (453697307/2500000000) (115352281/625000000) hp24 hc24 (by norm_num)
  have hi24 : (7381379/100000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (767184699/10000000000) := imul_nn (7381379/100000000) (767184699/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2281220821/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3019990619/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-341326987/2000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-61116253/625000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3272117/16777216) := rpow_mid 25 (by norm_num) rp258 rp259 h1 h2
  have hx25r : (11503859838597464537/256000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368210424482601103709/8192000000000000000) := imul_nn (11503859838597464537/256000000000000000) (368210424482601103709/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1001021/1048576) (1012163/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (983/1024) (5571/1048576) (by norm_num) hx25
  have hc25r : (355744819/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2889520827/5000000000) := cos_encl2 _ (983/1024) (isub (355744819/625000000) (2889520827/5000000000) (imul_nn (716929863/1250000000) (2867759927/5000000000) pt144.1 hd25.1 (by norm_num)) (imul_px (-217609/50000000) (217609/50000000) pt144.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (326444147/400000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4111082001/5000000000) := sin_encl2 _ (983/1024) (iadd (326444147/400000000) (4111082001/5000000000) (imul_nn (8191576031/10000000000) (4095845823/5000000000) pt144.2 hd25.1 (by norm_num)) (imul_px (-7618089/2500000000) (7618089/2500000000) pt144.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (355744819/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (2889520827/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (326444147/400000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (4111082001/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (1096241249/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (563552989/5000000000) := imul_nn (1096241249/10000000000) (563552989/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (314359409/2000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (801798183/5000000000) := imul_nn (314359409/2000000000) (801798183/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (337746207/1000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4147096597/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-13483789/1000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (312868159/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (400949/2097152) := rpow_mid 26 (by norm_num) rp260 rp261 h1 h2
  have hx26r : (93152238118545173367/2048000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (372696921080918184971/8192000000000000000) := imul_nn (93152238118545173367/2048000000000000000) (372696921080918184971/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1574653/1048576) (1586435/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3087/2048) (5891/1048576) (by norm_num) hx26
  have hc26r : (289108573/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (345181403/5000000000) := cos_encl2 _ (3087/2048) (isub (289108573/5000000000) (345181403/5000000000) (imul_nn (63428497/1000000000) (317147491/5000000000) pt147.1 hd26.1 (by norm_num)) (imul_px (-3504239/625000000) (3504239/625000000) pt147.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9976142191/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (39933707/40000000) := sin_encl2 _ (3087/2048) (iadd (9976142191/10000000000) (39933707/40000000) (imul_nn (9979705721/10000000000) (498993161/500000000) pt147.2 hd26.1 (by norm_num)) (imul_px (-356353/1000000000) (356353/1000000000) pt147.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (289108573/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (345181403/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9976142191/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (39933707/40000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (54574817/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (65994329/5000000000) := imul_nn (54574817/5000000000) (65994329/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (1883189187/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (954352611/5000000000) := imul_nn (1883189187/10000000000) (954352611/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (435826463/1250000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (855817051/2000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1748351297/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (126722077/500000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-1053056137/5000000000) (-1702447121/10000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (12203884749/5000000000) (35390295679/10000000000) hT hI26 (by norm_num)
  have e3 := icmul (709472621/2500000000) (857926277/2500000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (6284886927/2500000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (18559776833/5000000000) := iadd (6284886927/2500000000) (18559776833/5000000000) (iadd (2787707153/1250000000) (16843924279/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (48674665639/10000000000) (14938013959/2500000000) hT hS26 (by norm_num)
  have f2 := imul_py (-623710223/5000000000) (-213421789/2500000000) hM hI26 (by norm_num)
  have f3 := icmul (24481459431/5000000000) (12406583943/2500000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (-97982977/10000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (601827871/500000000) := isub (-97982977/10000000000) (601827871/500000000) (isub (9905670559/2000000000) (30499738141/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (131/256) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-2030099/312500000) (-53295719/10000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (13145083507/5000000000) (3331584153/1250000000) hT hi26 (by norm_num)
  have hY := iadd (13112601923/5000000000) (5319875501/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (761888961/5000000000) (1843055979/10000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-234860213/2500000000) (-91952597/1000000000) hM hi26 (by norm_num)
  have hYI := isub (610825973/2500000000) (2782496831/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2518615723/10000000000) (-1239776611/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1952380392701/10000000000) (-975710488557/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (218132019/1000000000) (1636376381/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-12884603397/5000000000) (-21299688543/10000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (410783859/10000000000) (624672029/10000000000) hwi hi26 (by norm_num)
  have hZ := iadd (-5071684587/2000000000) (-10337508257/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2380903/1000000000) (345573/80000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-363917837/9765625) (-183744744169/5000000000) hw hi26 (by norm_num)
  have hZI := isub (45939162171/1250000000) (372695061713/10000000000) g3 g4 (by norm_num)
  have hPR2 : (5879290979/5000000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (4788137133/2000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-155652079/5000000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (12009440929/10000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5879290979/5000000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 26 σ t (65/128) (131/256) (114391/8192) (400949/2097152) (5879290979/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (114391/8192) ≤ t) (h4 : t ≤ (57209/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114391/8192) ≤ t ∧ t ≤ (57209/4096) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp212 rp213 h1 h2
  have hx2r : (39644899565663085237/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19827128526352376153/2048000000000000000) := imul_nn (39644899565663085237/4096000000000000000) (19827128526352376153/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (445087/131072) (445409/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6957/2048) (161/131072) (by norm_num) hx2
  have hc2r : (-1209847081/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9672563489/10000000000) := cos_encl2 _ (6957/2048) (isub (-1209847081/1250000000) (-9672563489/10000000000) (imul_py (-9675673719/10000000000) (-4837833209/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-3102929/10000000000) (3102929/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-634503999/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2514244199/10000000000) := sin_encl2 _ (6957/2048) (iadd (-634503999/2500000000) (-2514244199/10000000000) (imul_py (-2526131051/10000000000) (-315766143/1250000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-2376989/2000000000) (2376989/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1209847081/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9672563489/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-634503999/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2514244199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6806968807/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3392101339/5000000000) := imul_px (-6806968807/10000000000) (-3392101339/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-13944973/78125000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-881728109/5000000000) := imul_px (-13944973/78125000) (-881728109/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3193031193/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1607898661/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-13944973/78125000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-881728109/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp214 rp215 h1 h2
  have hx3r : (62835679156463579299/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62850510422464763791/4096000000000000000) := imul_nn (62835679156463579299/4096000000000000000) (62850510422464763791/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2909137/1048576) (2913327/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2843/1024) (2095/1048576) (by norm_num) hx3
  have hc3r : (-9347568443/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9333278063/10000000000) := cos_encl2 _ (2843/1024) (isub (-9347568443/10000000000) (-9333278063/10000000000) (imul_py (-373617303/400000000) (-9340413931/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-1783967/2500000000) (1783967/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3552930161/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3590260683/10000000000) := sin_encl2 _ (2843/1024) (iadd (3552930161/10000000000) (3590260683/10000000000) (imul_nn (3571591857/10000000000) (3571598987/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-291589/156250000) (291589/156250000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9347568443/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9333278063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3552930161/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3590260683/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2675350297/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5319639651/10000000000) := imul_px (-2675350297/5000000000) (-5319639651/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2025045009/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2055123757/10000000000) := imul_nn (2025045009/10000000000) (2055123757/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2157669401/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-2103842329/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (48017693/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (291667539/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp216 rp217 h1 h2
  have hx4r : (79289799131379362289/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3965425705267935151/204800000000000000) := imul_nn (79289799131379362289/4096000000000000000) (3965425705267935151/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (266497/524288) (269055/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (523/1024) (1279/524288) (by norm_num) hx4
  have hc4r : (4355934323/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (218393609/250000000) := cos_encl2 _ (523/1024) (isub (4355934323/5000000000) (218393609/250000000) (imul_nn (8723793523/10000000000) (8723819483/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-11924877/10000000000) (11924877/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4866952229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2454765137/5000000000) := sin_encl2 _ (523/1024) (iadd (4866952229/10000000000) (2454765137/5000000000) (imul_nn (2444116989/5000000000) (195529941/400000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-21281749/10000000000) (21281749/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4355934323/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (218393609/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4866952229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2454765137/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (267858731/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1080205767/2500000000) := imul_nn (267858731/625000000) (1080205767/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (598565337/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (242832331/1000000000) := imul_nn (598565337/2500000000) (242832331/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (425614059/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2216980739/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2634349813/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2719990849/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp218 rp219 h1 h2
  have hx5r : (184105212241142406297/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9207433353249334291/409600000000000000) := imul_nn (184105212241142406297/8192000000000000000) (9207433353249334291/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3800273/1048576) (3805999/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1857/512) (2863/1048576) (by norm_num) hx5
  have hc5r : (-8857806287/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-220807437/250000000) := cos_encl2 _ (1857/512) (isub (-8857806287/10000000000) (-220807437/250000000) (imul_py (-8845068369/10000000000) (-4422517699/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-6368959/5000000000) (6368959/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2344711299/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-928220919/2000000000) := sin_encl2 _ (1857/512) (iadd (-2344711299/5000000000) (-928220919/2000000000) (imul_py (-1166318073/2500000000) (-4665254901/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-12075153/5000000000) (12075153/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8857806287/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-220807437/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2344711299/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-928220919/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-782367217/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1938061293/5000000000) := imul_px (-782367217/2000000000) (-1938061293/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-517742541/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2036784923/10000000000) := imul_px (-517742541/2500000000) (-2036784923/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-178376579/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1659141847/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (563379649/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (341602963/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp220 rp221 h1 h2
  have hx6r : (204961157444359598311/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20500953495023742901/819200000000000000) := imul_nn (204961157444359598311/8192000000000000000) (20500953495023742901/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6469375/1048576) (6476033/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6321/1024) (3329/1048576) (by norm_num) hx6
  have hc6r : (9935648203/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (49713449/50000000) := cos_encl2 _ (6321/1024) (isub (9935648203/10000000000) (49713449/50000000) (imul_nn (2484785989/2500000000) (9939194047/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-3495753/10000000000) (3495753/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-283163749/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1069539899/10000000000) := sin_encl2 _ (6321/1024) (iadd (-283163749/2500000000) (-1069539899/10000000000) (imul_py (-1101100223/10000000000) (-68818417/625000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-31554773/10000000000) (31554773/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9935648203/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (49713449/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-283163749/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1069539899/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1985964347/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (400266369/1000000000) := imul_nn (1985964347/5000000000) (400266369/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-113994229/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-427565079/10000000000) := imul_px (-113994229/2500000000) (-427565079/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (273520363/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2343521843/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (107402733/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (255640847/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp222 rp223 h1 h2
  have hx7r : (222594607860479468189/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27830893429339093659/1024000000000000000) := imul_nn (222594607860479468189/8192000000000000000) (27830893429339093659/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (534535/262144) (536313/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4183/2048) (889/262144) (by norm_num) hx7
  have hc7r : (-4574081243/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4513636027/10000000000) := cos_encl2 _ (4183/2048) (isub (-4574081243/10000000000) (-4513636027/10000000000) (imul_py (-45438717/100000000) (-454384557/1000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-30209543/10000000000) (30209543/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (889258229/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115431559/1250000000) := sin_encl2 _ (4183/2048) (iadd (889258229/1000000000) (1115431559/1250000000) (imul_nn (1113498971/1250000000) (4454021497/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-7704739/5000000000) (7704739/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4574081243/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4513636027/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (889258229/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1115431559/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-851378591/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1667530693/10000000000) := imul_px (-851378591/5000000000) (-1667530693/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3285301213/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1660931669/5000000000) := imul_nn (3285301213/10000000000) (1660931669/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (242702861/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13519823/200000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1696351973/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (715500837/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp224 rp225 h1 h2
  have hx8r : (237869397394191164291/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118962771158012710943/4096000000000000000) := imul_nn (237869397394191164291/8192000000000000000) (118962771158012710943/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2046845/524288) (2050691/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8003/2048) (1923/524288) (by norm_num) hx8
  have hc8r : (-3615739109/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7180568213/10000000000) := cos_encl2 _ (8003/2048) (isub (-3615739109/5000000000) (-7180568213/10000000000) (imul_py (-1801511863/2500000000) (-7205998979/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-12715383/5000000000) (12715383/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3479945737/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6906983699/10000000000) := sin_encl2 _ (8003/2048) (iadd (-3479945737/5000000000) (-6906983699/10000000000) (imul_py (-3466730453/5000000000) (-6933414267/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-3303821/1250000000) (3303821/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3615739109/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7180568213/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3479945737/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6906983699/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-157219669/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2477596263/10000000000) := imul_px (-157219669/625000000) (-2477596263/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-484208313/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2383198167/10000000000) := imul_px (-484208313/2000000000) (-2383198167/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1015054491/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1801605113/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (971662381/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (597153009/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp226 rp227 h1 h2
  have hx9r : (62835679156490118011/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125701020844878783199/4096000000000000000) := imul_nn (62835679156490118011/2048000000000000000) (125701020844878783199/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2909013/524288) (2912939/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11371/2048) (1963/524288) (by norm_num) hx9
  have hc9r : (7420430591/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3735236019/5000000000) := cos_encl2 _ (11371/2048) (isub (7420430591/10000000000) (3735236019/5000000000) (imul_nn (372271261/500000000) (7445477409/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-24994629/10000000000) (24994629/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6703568987/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-415485537/625000000) := sin_encl2 _ (11371/2048) (iadd (-6703568987/10000000000) (-415485537/625000000) (imul_py (-3337846093/5000000000) (-6675645393/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-27876801/10000000000) (27876801/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7420430591/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3735236019/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6703568987/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-415485537/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (301325003/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2447777721/10000000000) := imul_nn (301325003/1250000000) (2447777721/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1098246987/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2159593157/10000000000) := imul_px (-1098246987/5000000000) (-2159593157/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (190245521/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (10096447/156250000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1224831593/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-965287139/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp228 rp229 h1 h2
  have hx10r : (26339501137257484601/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65864295292573704021/2048000000000000000) := imul_nn (26339501137257484601/819200000000000000) (65864295292573704021/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (772571/1048576) (780837/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1517/2048) (4133/1048576) (by norm_num) hx10
  have hc10r : (7353155221/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1851602301/2500000000) := cos_encl2 _ (1517/2048) (isub (7353155221/10000000000) (1851602301/2500000000) (imul_nn (7379753549/10000000000) (1844952719/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-3324791/1250000000) (3324791/1250000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3359536867/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1355460347/2000000000) := sin_encl2 _ (1517/2048) (iadd (3359536867/5000000000) (1355460347/2000000000) (imul_nn (1687040381/2500000000) (1349642789/2000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-2908779/1000000000) (2908779/1000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7353155221/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1851602301/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3359536867/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1355460347/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (452673201/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2300357731/10000000000) := imul_nn (452673201/2000000000) (2300357731/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (2068190133/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2104963149/10000000000) := imul_nn (2068190133/10000000000) (2104963149/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2643857047/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2946530339/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (42167927/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (113967601/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp230 rp231 h1 h2
  have hx11r : (137148819075285636347/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137181190661573036967/4096000000000000000) := imul_nn (137148819075285636347/4096000000000000000) (137181190661573036967/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2168107/1048576) (2176725/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4243/2048) (4309/1048576) (by norm_num) hx11
  have hc11r : (-4838906193/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1191694469/2500000000) := cos_encl2 _ (4243/2048) (isub (-4838906193/10000000000) (-1191694469/2500000000) (imul_py (-600357789/1250000000) (-4802821757/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-36043881/10000000000) (36043881/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8751307291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (175817099/200000000) := sin_encl2 _ (4243/2048) (iadd (8751307291/10000000000) (175817099/200000000) (imul_nn (877104409/1000000000) (8771118151/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-19736799/10000000000) (19736799/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4838906193/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1191694469/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8751307291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (175817099/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-178988517/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-10917283/78125000) := imul_px (-178988517/1250000000) (-10917283/78125000) hp11 hc11 (by norm_num)
  have hi11 : (1282751589/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2601351673/10000000000) := imul_nn (1282751589/5000000000) (2601351673/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1211948911/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (309823623/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1704430859/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3741027683/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp232 rp233 h1 h2
  have hx12r : (284250956575791923633/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142159024527772779637/4096000000000000000) := imul_nn (284250956575791923633/8192000000000000000) (142159024527772779637/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3441813/1048576) (3450731/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6731/2048) (4459/1048576) (by norm_num) hx12
  have hc12r : (-9901163603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9888782851/10000000000) := cos_encl2 _ (6731/2048) (isub (-9901163603/10000000000) (-9888782851/10000000000) (imul_py (-9895017961/10000000000) (-9894928493/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-3072821/5000000000) (3072821/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1487283623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1403114737/10000000000) := sin_encl2 _ (6731/2048) (iadd (-1487283623/10000000000) (-1403114737/10000000000) (imul_py (-722602857/5000000000) (-722596323/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-42077909/10000000000) (42077909/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9901163603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9888782851/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1487283623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1403114737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2803268551/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2772715473/10000000000) := imul_px (-2803268551/10000000000) (-2772715473/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-421087417/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-393419291/10000000000) := imul_px (-421087417/10000000000) (-393419291/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-39782991/250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-611798679/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2987774301/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (418451049/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp234 rp235 h1 h2
  have hx13r : (293407121949275380209/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14673818779106815787/409600000000000000) := imul_nn (293407121949275380209/8192000000000000000) (14673818779106815787/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4614121/1048576) (4623383/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9021/2048) (4631/1048576) (by norm_num) hx13
  have hc13r : (-3069849691/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2985636863/10000000000) := cos_encl2 _ (9021/2048) (isub (-3069849691/10000000000) (-2985636863/10000000000) (imul_py (-1513879021/5000000000) (-23654129/78125000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-42091649/10000000000) (42091649/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2385997521/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4758576577/5000000000) := sin_encl2 _ (9021/2048) (iadd (-2385997521/2500000000) (-4758576577/5000000000) (imul_py (-4765309047/5000000000) (-1191315643/1250000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-1337199/1000000000) (1337199/1000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3069849691/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2985636863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2385997521/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4758576577/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-834532021/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-80354649/1000000000) := imul_px (-834532021/10000000000) (-80354649/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2594513129/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-320177711/1250000000) := imul_px (-2594513129/10000000000) (-320177711/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-2425851661/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-253392981/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (98315293/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (49136669/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp236 rp237 h1 h2
  have hx14r : (3773555087398895989/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18872228846251304971/512000000000000000) := imul_nn (3773555087398895989/102400000000000000) (18872228846251304971/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5699015/1048576) (5708345/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2785/512) (4665/1048576) (by norm_num) hx14
  have hc14r : (3306742833/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3340014677/5000000000) := cos_encl2 _ (2785/512) (isub (3306742833/5000000000) (3340014677/5000000000) (imul_nn (332336231/500000000) (1038561/1562500) pt36.1 hd14.1 (by norm_num)) (imul_nx (-16619477/5000000000) (16619477/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3750430527/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3720822713/5000000000) := sin_encl2 _ (2785/512) (iadd (-3750430527/5000000000) (-3720822713/5000000000) (imul_py (-747129021/1000000000) (-747121627/1000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-7392711/2500000000) (7392711/2500000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3306742833/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3340014677/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3750430527/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3720822713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (856850257/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (874440897/5000000000) := imul_nn (856850257/5000000000) (874440897/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1963781691/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1928295037/10000000000) := imul_px (-1963781691/10000000000) (-1928295037/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-712151147/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-139131027/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1570520519/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1142108333/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp238 rp239 h1 h2
  have hx15r : (309776570554175490961/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605175171698857331/16000000000000000) := imul_nn (309776570554175490961/8192000000000000000) (605175171698857331/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (30253/262144) (32723/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (123/1024) (1235/262144) (by norm_num) hx15
  have hc15r : (9922190521/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2483397827/2500000000) := cos_encl2 _ (123/1024) (isub (9922190521/10000000000) (2483397827/2500000000) (imul_nn (4963917913/5000000000) (9927946003/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-1129061/2000000000) (1129061/2000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1799219/15625000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1245057567/10000000000) := sin_encl2 _ (123/1024) (iadd (1799219/15625000) (1245057567/10000000000) (imul_nn (599136107/5000000000) (1198285513/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-23386027/5000000000) (23386027/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9922190521/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2483397827/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1799219/15625000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1245057567/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1240935897/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (502230037/2000000000) := imul_nn (1240935897/5000000000) (502230037/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (288028713/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (15737141/500000000) := imul_nn (288028713/10000000000) (15737141/500000000) hp15 hs15 (by norm_num)
  have hS15 : (1769720647/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2232888131/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-641245903/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-827365513/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp240 rp241 h1 h2
  have hx16r : (158579598262811687611/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39654257052666708321/1024000000000000000) := imul_nn (158579598262811687611/4096000000000000000) (39654257052666708321/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (8325/8192) (8403/8192) hx16r (by norm_num)
  have hd16 := dtrig _ (2091/2048) (39/8192) (by norm_num) hx16
  have hc16r : (5184518443/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1316440147/2500000000) := cos_encl2 _ (2091/2048) (isub (5184518443/10000000000) (1316440147/2500000000) (imul_nn (1306277477/2500000000) (5225169123/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-8118293/2000000000) (8118293/2000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8501316899/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8551164891/10000000000) := sin_encl2 _ (2091/2048) (iadd (8501316899/10000000000) (8551164891/10000000000) (imul_nn (8526192583/10000000000) (8526289207/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-6218921/2500000000) (6218921/2500000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5184518443/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1316440147/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8501316899/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8551164891/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (78418289/625000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1288232267/10000000000) := imul_nn (78418289/625000000) (1288232267/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (257172863/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2091983931/10000000000) := imul_nn (257172863/1250000000) (2091983931/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (3024413271/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1760560199/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (387445549/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (632309209/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp242 rp243 h1 h2
  have hx17r : (81023526909956769229/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162085302200163263199/4096000000000000000) := imul_nn (81023526909956769229/2048000000000000000) (162085302200163263199/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (976669/524288) (981731/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3825/2048) (2531/524288) (by norm_num) hx17
  have hc17r : (-118861567/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-287917877/1000000000) := cos_encl2 _ (3825/2048) (isub (-118861567/400000000) (-287917877/1000000000) (imul_py (-2925376017/10000000000) (-365667741/1250000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-23081579/5000000000) (23081579/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4774153263/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1197082807/1250000000) := sin_encl2 _ (3825/2048) (iadd (4774153263/5000000000) (1197082807/1250000000) (imul_nn (9562428777/10000000000) (1912508041/2000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-14122251/10000000000) (14122251/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-118861567/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-287917877/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4774153263/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1197082807/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-704927443/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-675498779/10000000000) := imul_px (-704927443/10000000000) (-675498779/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2240176771/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2271836843/10000000000) := imul_nn (2240176771/10000000000) (2271836843/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (579871457/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2845621619/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (3015067869/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3536455261/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp244 rp245 h1 h2
  have hx18r : (41329064469674071073/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8267763894876645277/204800000000000000) := imul_nn (41329064469674071073/1024000000000000000) (8267763894876645277/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (43601/16384) (43759/16384) hx18r (by norm_num)
  have hd18 := dtrig _ (1365/512) (79/16384) (by norm_num) hx18
  have hc18r : (-557022709/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8868106833/10000000000) := cos_encl2 _ (1365/512) (isub (-557022709/625000000) (-8868106833/10000000000) (imul_py (-8890286763/10000000000) (-4445091707/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-22076581/10000000000) (22076581/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (2267797487/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (577672771/1250000000) := sin_encl2 _ (1365/512) (iadd (2267797487/5000000000) (577672771/1250000000) (imul_nn (2289230979/5000000000) (286157199/625000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-5358373/1250000000) (5358373/1250000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-557022709/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8868106833/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (2267797487/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (577672771/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-410752401/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-505154469/2500000000) := imul_px (-410752401/2000000000) (-505154469/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (1033445407/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (4259799/40000000) := imul_nn (1033445407/10000000000) (4259799/40000000) hp18 hs18 (by norm_num)
  have hS18 : (265723823/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (825003743/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1012128319/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4601405011/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp246 rp247 h1 h2
  have hx19r : (336817319265720596109/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21056051194898015653/512000000000000000) := imul_nn (336817319265720596109/8192000000000000000) (21056051194898015653/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1790863/524288) (1796209/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3503/1024) (2673/524288) (by norm_num) hx19
  have hc19r : (-4813263057/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4799145051/5000000000) := cos_encl2 _ (3503/1024) (isub (-4813263057/5000000000) (-4799145051/5000000000) (imul_py (-9612470573/10000000000) (-9612345643/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-14055541/10000000000) (14055541/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2805891691/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-676960129/2500000000) := sin_encl2 _ (3503/1024) (iadd (-2805891691/10000000000) (-676960129/2500000000) (imul_py (-2756884019/10000000000) (-689212047/2500000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-6125959/1250000000) (6125959/1250000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4813263057/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4799145051/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2805891691/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-676960129/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-431651041/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-531828217/2500000000) := imul_px (-431651041/2000000000) (-531828217/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-314538717/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-600151059/10000000000) := imul_px (-314538717/5000000000) (-600151059/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-946265691/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-10418473/80000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1709717921/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (62519593/156250000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp248 rp249 h1 h2
  have hx20r : (342684810504006828159/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171382847637801530383/4096000000000000000) := imul_nn (342684810504006828159/8192000000000000000) (171382847637801530383/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4333267/1048576) (4344109/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4237/1024) (5421/1048576) (by norm_num) hx20
  have hc20r : (-2739585343/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-337019409/625000000) := cos_encl2 _ (4237/1024) (isub (-2739585343/5000000000) (-337019409/625000000) (imul_py (-5435776937/10000000000) (-5435704293/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-43393749/10000000000) (43393749/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1052711353/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8365374149/10000000000) := sin_encl2 _ (4237/1024) (iadd (-1052711353/1250000000) (-8365374149/10000000000) (imul_py (-2098397143/2500000000) (-8393476401/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-7025563/2500000000) (7025563/2500000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2739585343/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-337019409/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1052711353/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8365374149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-598419663/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-582080649/5000000000) := imul_px (-598419663/5000000000) (-582080649/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1839586927/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1806024477/10000000000) := imul_px (-1839586927/10000000000) (-1806024477/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-772342677/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2466470423/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (315969783/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (87809179/400000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp250 rp251 h1 h2
  have hx21r : (348265966173512324071/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1088588025873566393/25600000000000000) := imul_nn (348265966173512324071/8192000000000000000) (1088588025873566393/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5047655/1048576) (5058201/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9869/2048) (5273/1048576) (by norm_num) hx21
  have hc21r : (1012561003/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (139072443/1250000000) := cos_encl2 _ (9869/2048) (isub (1012561003/10000000000) (139072443/1250000000) (imul_nn (212512711/2000000000) (33205531/312500000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-6250319/1250000000) (6250319/1250000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-497436483/500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4968958559/5000000000) := sin_encl2 _ (9869/2048) (iadd (-497436483/500000000) (-4968958559/5000000000) (imul_py (-2485846563/2500000000) (-4971630263/5000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-333963/625000000) (333963/625000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1012561003/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (139072443/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-497436483/500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4968958559/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (53303601/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (118539159/5000000000) := imul_nn (53303601/2500000000) (118539159/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1059981781/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-418524331/2000000000) := imul_px (-1059981781/5000000000) (-418524331/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-179759769/625000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-445878421/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-540114647/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (5130391/500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp252 rp253 h1 h2
  have hx22r : (353587437282003254843/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176835447714227216517/4096000000000000000) := imul_nn (353587437282003254843/8192000000000000000) (176835447714227216517/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5728803/1048576) (5739997/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (175/32) (5597/1048576) (by norm_num) hx22
  have hc22r : (6823871249/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6901615497/10000000000) := cos_encl2 _ (175/32) (isub (6823871249/10000000000) (6901615497/10000000000) (imul_nn (686269449/1000000000) (107231129/156250000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-38823241/10000000000) (38823241/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-228437919/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7236646531/10000000000) := sin_encl2 _ (175/32) (iadd (-228437919/312500000) (-7236646531/10000000000) (imul_py (-7273381777/10000000000) (-3636639081/5000000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-36631631/10000000000) (36631631/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6823871249/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6901615497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-228437919/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7236646531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (280619337/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1436323001/10000000000) := imul_nn (280619337/2000000000) (1436323001/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-304263267/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-743984931/5000000000) := imul_px (-304263267/2000000000) (-743984931/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1473059619/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-49566819/625000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1030715491/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-692681021/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3413641/16777216) := rpow_mid 23 (by norm_num) rp254 rp255 h1 h2
  have hx23r : (179336159427121706273/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179378488599142058823/4096000000000000000) := imul_nn (179336159427121706273/4096000000000000000) (179378488599142058823/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1594917/262144) (1597659/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12471/2048) (1371/262144) (by norm_num) hx23
  have hc23r : (9802529311/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9822811207/10000000000) := cos_encl2 _ (12471/2048) (isub (9802529311/10000000000) (9822811207/10000000000) (imul_nn (4906301579/5000000000) (122659217/125000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-10073847/10000000000) (10073847/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1977504309/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1874837713/10000000000) := sin_encl2 _ (12471/2048) (iadd (-1977504309/10000000000) (-1874837713/10000000000) (imul_py (-1926184183/10000000000) (-1926157839/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-25660063/5000000000) (25660063/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9802529311/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9822811207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1977504309/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1874837713/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1970226349/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1998636191/10000000000) := imul_nn (1970226349/10000000000) (1998636191/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-201180273/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-5887917/156250000) := imul_px (-201180273/5000000000) (-5887917/156250000) hp23 hs23 (by norm_num)
  have hS23 : (49716673/1000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1205567087/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-307973941/1250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-176218873/1000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (208791/1048576) := rpow_mid 24 (by norm_num) rp256 rp257 h1 h2
  have hx24r : (363540755707223791391/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181813281580426959187/4096000000000000000) := imul_nn (363540755707223791391/8192000000000000000) (181813281580426959187/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (414251/1048576) (425429/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (205/512) (5589/1048576) (by norm_num) hx24
  have hc24r : (2297045437/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (461493179/500000000) := cos_encl2 _ (205/512) (isub (2297045437/2500000000) (461493179/500000000) (imul_nn (1151119657/1250000000) (1151136009/1250000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-5193877/2500000000) (5193877/2500000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1924320211/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3946866251/10000000000) := sin_encl2 _ (205/512) (iadd (1924320211/5000000000) (3946866251/10000000000) (imul_nn (974431413/2500000000) (3897781021/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-4908523/1000000000) (4908523/1000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (2297045437/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (461493179/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1924320211/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (3946866251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1806962993/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (918918823/5000000000) := imul_nn (1806962993/10000000000) (918918823/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (37843999/500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (785894539/10000000000) := imul_nn (37843999/500000000) (785894539/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2304129723/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3043404733/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-426727887/2500000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-976294191/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3272117/16777216) := rpow_mid 25 (by norm_num) rp258 rp259 h1 h2
  have hx25r : (46026303060298785137/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (184148667064936284691/4096000000000000000) := imul_nn (46026303060298785137/1024000000000000000) (184148667064936284691/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (253037/262144) (255891/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (497/512) (1427/262144) (by norm_num) hx25
  have hc25r : (700273173/1250000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (284605941/500000000) := cos_encl2 _ (497/512) (isub (700273173/1250000000) (284605941/500000000) (imul_nn (2823555133/5000000000) (2823596969/5000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-22462441/5000000000) (22462441/5000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8221966667/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (828357077/1000000000) := sin_encl2 _ (497/512) (iadd (8221966667/10000000000) (828357077/1000000000) (imul_nn (412635379/500000000) (8252829857/10000000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-30740913/10000000000) (30740913/10000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (700273173/1250000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (284605941/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8221966667/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (828357077/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (539479633/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (355249/3200000) := imul_nn (539479633/5000000000) (355249/3200000) hp25 hc25 (by norm_num)
  have hi25 : (791759511/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (323114547/2000000000) := imul_nn (791759511/5000000000) (323114547/2000000000) hp25 hs25 (by norm_num)
  have hS25 : (3383088989/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (2076778929/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-61696263/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (39954909/625000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (400949/2097152) := rpow_mid 26 (by norm_num) rp260 rp261 h1 h2
  have hx26r : (372696921080707247967/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (186392444843722394629/4096000000000000000) := imul_nn (372696921080707247967/8192000000000000000) (186392444843722394629/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1585921/1048576) (1597695/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3109/2048) (5887/1048576) (by norm_num) hx26
  have hc26r : (470981803/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (583119661/10000000000) := cos_encl2 _ (3109/2048) (isub (470981803/10000000000) (583119661/10000000000) (imul_nn (263523289/5000000000) (263527443/5000000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-2242591/400000000) (2242591/400000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9982984581/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4994530017/5000000000) := sin_encl2 _ (3109/2048) (iadd (9982984581/10000000000) (4994530017/5000000000) (imul_nn (156030369/156250000) (9986100999/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_px (-591807/2000000000) (591807/2000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (470981803/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (583119661/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9982984581/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (4994530017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (5556681/625000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (55742561/5000000000) := imul_nn (5556681/625000000) (55742561/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (94224041/500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (954891117/5000000000) := imul_nn (94224041/500000000) (954891117/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (694399177/2000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (213252149/500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (880544147/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1274530389/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-1049600421/5000000000) (-169531049/1000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (12295694033/5000000000) (17801418219/5000000000) hT hI26 (by norm_num)
  have e3 := icmul (72236853/312500000) (724653293/2500000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (620094163/250000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (460076739/125000000) := iadd (620094163/250000000) (460076739/125000000) (iadd (2811523403/1250000000) (8476881487/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (24241032793/5000000000) (14892507559/2500000000) hT hS26 (by norm_num)
  have f2 := imul_py (-313653963/2500000000) (-859906393/10000000000) hM hI26 (by norm_num)
  have f3 := icmul (1224912533/250000000) (12413584521/2500000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (-62473221/2000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (92407381/78125000) := isub (-62473221/2000000000) (92407381/78125000) (isub (49341971979/10000000000) (7603080761/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (131/256) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1714737/312500000) (-4341157/1000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (3289301231/1250000000) (13337003397/5000000000) hT hi26 (by norm_num)
  have hY := iadd (3282442283/1250000000) (3328824403/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (620736617/5000000000) (194639659/1250000000) hT hr26 (by norm_num)
  have v2 := imul_py (-7343523/78125000) (-18403133/200000000) hM hi26 (by norm_num)
  have hYI := isub (540407471/2500000000) (312136027/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-2518615723/10000000000) (-1239776611/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-390660192609/2000000000) (-1952341330199/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1090917587/5000000000) (3273525239/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-21776399617/10000000000) (-433941519/250000000) hw hr26 (by norm_num)
  have g2 := imul_nn (411162653/10000000000) (125034407/2000000000) hwi hi26 (by norm_num)
  have hZ := iadd (-5341309241/2500000000) (-669299549/400000000) g1 g2 (by norm_num)
  have g3 := imul_nn (19398019/10000000000) (36494937/10000000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-46629743461/1250000000) (-73582995817/2000000000) hw hi26 (by norm_num)
  have hZI := isub (22995898569/625000000) (2984595541/80000000) g3 g4 (by norm_num)
  have hPR2 : (1427498823/1250000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (23622740217/10000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-95408341/2500000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (2388616249/2000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1427498823/1250000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 26 σ t (65/128) (131/256) (57209/4096) (400949/2097152) (1427498823/1250000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (28591/2048) ≤ t) (h4 : t ≤ (114391/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28591/2048) ≤ t ∧ t ≤ (114391/8192) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp262 rp263 h1 h2
  have hx2r : (9908885519681384637/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39644899565767181047/4096000000000000000) := imul_nn (9908885519681384637/1024000000000000000) (39644899565767181047/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3558149/1048576) (3560699/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (869/256) (1275/1048576) (by norm_num) hx2
  have hc2r : (-9684855069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1209845269/1250000000) := cos_encl2 _ (869/256) (isub (-9684855069/10000000000) (-1209845269/1250000000) (imul_py (-968181219/1000000000) (-9681805031/10000000000) pt75.1 hd2.1 (by norm_num)) (imul_nx (-3042879/10000000000) (3042879/10000000000) pt75.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-628568437/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2490726993/10000000000) := sin_encl2 _ (869/256) (iadd (-628568437/2500000000) (-2490726993/10000000000) (imul_py (-156406331/625000000) (-500499889/2000000000) pt75.2 hd2.1 (by norm_num)) (imul_nx (-2943113/2500000000) (2943113/2500000000) pt75.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9684855069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1209845269/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-628568437/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2490726993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-679282671/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6770194557/10000000000) := imul_px (-679282671/1000000000) (-6770194557/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1763477693/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-435559477/2500000000) := imul_px (-1763477693/10000000000) (-435559477/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (320717329/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3229805443/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1763477693/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-435559477/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp264 rp265 h1 h2
  have hx3r : (15705211972641643099/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125671358313135464609/8192000000000000000) := imul_nn (15705211972641643099/1024000000000000000) (125671358313135464609/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1452565/524288) (1454571/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2839/1024) (1003/524288) (by norm_num) hx3
  have hc3r : (-466665613/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2329872563/2500000000) := cos_encl2 _ (2839/1024) (isub (-466665613/500000000) (-2329872563/2500000000) (imul_py (-932640979/1000000000) (-4663196361/5000000000) pt78.1 hd3.1 (by norm_num)) (imul_px (-690247/1000000000) (690247/1000000000) pt78.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7012127/19531250) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (226618737/625000000) := sin_encl2 _ (2839/1024) (iadd (7012127/19531250) (226618737/625000000) (imul_nn (1804025553/5000000000) (360805771/1000000000) pt78.2 hd3.1 (by norm_num)) (imul_nx (-8921041/5000000000) (8921041/5000000000) pt78.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-466665613/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2329872563/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7012127/19531250) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (226618737/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-212786477/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5289034533/10000000000) := imul_px (-212786477/400000000) (-5289034533/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2037529843/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2066636209/10000000000) := imul_nn (2037529843/10000000000) (2066636209/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-422497727/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-205922909/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5481043/200000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (324398301/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp266 rp267 h1 h2
  have hx4r : (19817771039376064089/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7928979913148357249/409600000000000000) := imul_nn (19817771039376064089/1024000000000000000) (7928979913148357249/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (527863/1048576) (533001/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (259/512) (2569/1048576) (by norm_num) hx4
  have hc4r : (1747137177/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4379727723/5000000000) := cos_encl2 _ (259/512) (isub (1747137177/2000000000) (4379727723/5000000000) (imul_nn (4373778769/5000000000) (8747583793/10000000000) pt81.1 hd4.1 (by norm_num)) (imul_px (-11871653/10000000000) (11871653/10000000000) pt81.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (150754613/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2433512567/5000000000) := sin_encl2 _ (259/512) (iadd (150754613/312500000) (2433512567/5000000000) (imul_nn (4845579103/10000000000) (4845593647/10000000000) pt81.2 hd4.1 (by norm_num)) (imul_px (-21431487/10000000000) (21431487/10000000000) pt81.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1747137177/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4379727723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (150754613/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2433512567/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (427424781/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1077288071/2500000000) := imul_nn (427424781/1000000000) (1077288071/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (2360387341/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (299287333/1250000000) := imul_nn (2360387341/10000000000) (299287333/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (86470367/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1124961597/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2634439491/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (543739393/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp268 rp269 h1 h2
  have hx5r : (46015439354376677697/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18410521224135094109/819200000000000000) := imul_nn (46015439354376677697/2048000000000000000) (18410521224135094109/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1897355/524288) (1900149/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7417/2048) (1397/524288) (by norm_num) hx5
  have hc5r : (-8882302441/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8857662629/10000000000) := cos_encl2 _ (7417/2048) (isub (-8882302441/10000000000) (-8857662629/10000000000) (imul_py (-221749957/250000000) (-886996679/1000000000) pt84.1 hd5.1 (by norm_num)) (imul_nx (-12304161/10000000000) (12304161/10000000000) pt84.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4641332233/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-918809289/2000000000) := sin_encl2 _ (7417/2048) (iadd (-4641332233/10000000000) (-918809289/2000000000) (imul_py (-18037881/39062500) (-2308840571/5000000000) pt84.2 hd5.1 (by norm_num)) (imul_nx (-23634697/10000000000) (23634697/10000000000) pt84.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8882302441/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8857662629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4641332233/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-918809289/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3898070301/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3862892193/10000000000) := imul_px (-3898070301/10000000000) (-3862892193/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-31826347/156250000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2003497637/10000000000) := imul_px (-31826347/156250000) (-2003497637/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-868155563/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1612968999/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (597553283/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (22349979/312500000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp270 rp271 h1 h2
  have hx6r : (51228194984672616511/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (40992231488913649499/1638400000000000000) := imul_nn (51228194984672616511/2048000000000000000) (40992231488913649499/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6463279/1048576) (6469841/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6315/1024) (3281/1048576) (by norm_num) hx6
  have hc6r : (9928895569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4968099611/5000000000) := cos_encl2 _ (6315/1024) (isub (9928895569/10000000000) (4968099611/5000000000) (imul_nn (9932523083/10000000000) (2483142927/2500000000) pt87.1 hd6.1 (by norm_num)) (imul_nx (-1813757/5000000000) (1813757/5000000000) pt87.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-47615901/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-564116853/5000000000) := sin_encl2 _ (6315/1024) (iadd (-47615901/400000000) (-564116853/5000000000) (imul_py (-579659227/5000000000) (-1159312777/10000000000) pt87.2 hd6.1 (by norm_num)) (imul_px (-31079071/10000000000) (31079071/10000000000) pt87.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9928895569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4968099611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-47615901/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-564116853/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (246346601/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (794430387/2000000000) := imul_nn (246346601/625000000) (794430387/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-59485017/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-447883109/10000000000) := imul_px (-59485017/1250000000) (-447883109/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (220523449/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (294897867/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (121673147/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (267316219/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp272 rp273 h1 h2
  have hx7r : (55635517071613749989/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55648651965172057941/2048000000000000000) := imul_nn (55635517071613749989/2048000000000000000) (55648651965172057941/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2131553/1048576) (2138527/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2085/1024) (3487/1048576) (by norm_num) hx7
  have hc7r : (-564619253/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4457491849/10000000000) := cos_encl2 _ (2085/1024) (isub (-564619253/1250000000) (-4457491849/10000000000) (imul_py (-4487235343/10000000000) (-448721053/1000000000) pt90.1 hd7.1 (by norm_num)) (imul_px (-29718681/10000000000) (29718681/10000000000) pt90.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8921734723/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1790325681/2000000000) := sin_encl2 _ (2085/1024) (iadd (8921734723/10000000000) (1790325681/2000000000) (imul_nn (1117082107/1250000000) (279272071/312500000) pt90.2 hd7.1 (by norm_num)) (imul_nx (-14922133/10000000000) (14922133/10000000000) pt90.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-564619253/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4457491849/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8921734723/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1790325681/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1668757851/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1634318597/10000000000) := imul_px (-1668757851/10000000000) (-1634318597/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1635556213/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (103347439/312500000) := imul_nn (1635556213/5000000000) (103347439/312500000) hp7 hs7 (by norm_num)
  have hS7 : (536476639/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (724864339/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3392785573/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3574434267/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp274 rp275 h1 h2
  have hx8r : (59453313118141458491/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (237869397394400042257/8192000000000000000) := imul_nn (59453313118141458491/2048000000000000000) (237869397394400042257/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1021503/262144) (1023425/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (1997/512) (961/262144) (by norm_num) hx8
  have hc8r : (-7281859281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7231363761/10000000000) := cos_encl2 _ (1997/512) (isub (-7281859281/10000000000) (-7231363761/10000000000) (imul_py (-3628317951/5000000000) (-362829357/500000000) pt93.1 hd8.1 (by norm_num)) (imul_nx (-25223379/10000000000) (25223379/10000000000) pt93.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3453549509/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6853848229/10000000000) := sin_encl2 _ (1997/512) (iadd (-3453549509/5000000000) (-6853848229/10000000000) (imul_py (-6880496741/10000000000) (-3440225253/5000000000) pt93.2 hd8.1 (by norm_num)) (imul_nx (-26602277/10000000000) (26602277/10000000000) pt93.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7281859281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7231363761/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3453549509/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6853848229/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-314068511/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2474937619/10000000000) := imul_px (-314068511/1250000000) (-2474937619/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-148952501/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-146608297/625000000) := imul_px (-148952501/625000000) (-146608297/625000000) hp8 hs8 (by norm_num)
  have hS8 : (-1976071449/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-5468979/31250000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1009545557/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (245740303/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp276 rp277 h1 h2
  have hx9r : (15705211972648276211/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251342716626169464401/8192000000000000000) := imul_nn (15705211972648276211/512000000000000000) (251342716626169464401/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1452565/262144) (1454571/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (2839/512) (1003/262144) (by norm_num) hx9
  have hc9r : (7370579669/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3711067009/5000000000) := cos_encl2 _ (2839/512) (isub (7370579669/10000000000) (3711067009/5000000000) (imul_nn (7396329773/10000000000) (3698191957/5000000000) pt96.1 hd9.1 (by norm_num)) (imul_nx (-3218763/1250000000) (3218763/1250000000) pt96.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-84479307/125000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-268067843/400000000) := sin_encl2 _ (2839/512) (iadd (-84479307/125000000) (-268067843/400000000) (imul_py (-6730044949/10000000000) (-3364997843/5000000000) pt96.2 hd9.1 (by norm_num)) (imul_px (-28299611/10000000000) (28299611/10000000000) pt96.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7370579669/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3711067009/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-84479307/125000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-268067843/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1186971169/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (602788903/2500000000) := imul_nn (1186971169/5000000000) (602788903/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-1097758433/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2158505947/10000000000) := imul_px (-1097758433/5000000000) (-2158505947/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (397870889/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (165270583/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1185971309/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-58112777/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp278 rp279 h1 h2
  have hx10r : (6583321039376600801/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131697505686391976379/4096000000000000000) := imul_nn (6583321039376600801/204800000000000000) (131697505686391976379/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (382221/524288) (386291/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1501/2048) (2035/524288) (by norm_num) hx10
  have hc10r : (7406281257/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7458273853/10000000000) := cos_encl2 _ (1501/2048) (isub (7406281257/10000000000) (7458273853/10000000000) (imul_nn (7432249561/10000000000) (7432305549/10000000000) pt99.1 hd10.1 (by norm_num)) (imul_px (-1623019/625000000) (1623019/625000000) pt99.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3330727633/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6719201977/10000000000) := sin_encl2 _ (1501/2048) (iadd (3330727633/5000000000) (6719201977/10000000000) (imul_nn (3345151711/5000000000) (6690353821/10000000000) pt99.2 hd10.1 (by norm_num)) (imul_px (-7212039/2500000000) (7212039/2500000000) pt99.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7406281257/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7458273853/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3330727633/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6719201977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (451861127/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2295724671/10000000000) := imul_nn (451861127/2000000000) (2295724671/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1016047251/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2068231611/10000000000) := imul_nn (1016047251/5000000000) (2068231611/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (664294131/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2956807003/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (846123193/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1138427179/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp280 rp281 h1 h2
  have hx11r : (34279111872275717747/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274297638150780493833/8192000000000000000) := imul_nn (34279111872275717747/1024000000000000000) (274297638150780493833/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (539955/262144) (542157/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4227/2048) (1101/262144) (by norm_num) hx11
  have hc11r : (-4771187081/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1174288829/2500000000) := cos_encl2 _ (4227/2048) (isub (-4771187081/10000000000) (-1174288829/2500000000) (imul_py (-4734192077/10000000000) (-59176879/125000000) pt102.1 hd11.1 (by norm_num)) (imul_px (-9248751/2500000000) (9248751/2500000000) pt102.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (549275703/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8828255981/10000000000) := sin_encl2 _ (4227/2048) (iadd (549275703/625000000) (8828255981/10000000000) (imul_nn (8808294769/10000000000) (440418623/500000000) pt102.2 hd11.1 (by norm_num)) (imul_nx (-19883521/10000000000) (19883521/10000000000) pt102.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4771187081/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1174288829/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (549275703/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8828255981/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-699353117/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-272832813/2000000000) := imul_px (-699353117/5000000000) (-272832813/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (2552360739/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2588063823/10000000000) := imul_nn (2552360739/10000000000) (2588063823/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (125847029/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (796321469/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (849620983/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1863245501/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp282 rp283 h1 h2
  have hx12r : (71045966024061918233/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284250956576001259163/8192000000000000000) := imul_nn (71045966024061918233/2048000000000000000) (284250956576001259163/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (429193/131072) (430327/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (6715/2048) (567/131072) (by norm_num) hx12
  have hc12r : (-2477980929/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-618749793/625000000) := cos_encl2 _ (6715/2048) (isub (-2477980929/2500000000) (-618749793/625000000) (imul_py (-4953003273/5000000000) (-4952956929/5000000000) pt105.1 hd12.1 (by norm_num)) (imul_nx (-591717/1000000000) (591717/1000000000) pt105.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1410709633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-264998541/2000000000) := sin_encl2 _ (6715/2048) (iadd (-1410709633/10000000000) (-264998541/2000000000) (imul_py (-1367857569/10000000000) (-1367844769/10000000000) pt105.2 hd12.1 (by norm_num)) (imul_nx (-1339127/312500000) (1339127/312500000) pt105.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2477980929/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-618749793/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1410709633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-264998541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1389603447/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-21476919/78125000) := imul_px (-1389603447/5000000000) (-21476919/78125000) hp12 hc12 (by norm_num)
  have hi12 : (-79109849/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-367925921/10000000000) := imul_px (-79109849/2000000000) (-367925921/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-380184151/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-578201347/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3002934687/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3358565081/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp284 rp285 h1 h2
  have hx13r : (73334467079155986009/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29340712194948483013/819200000000000000) := imul_nn (73334467079155986009/2048000000000000000) (29340712194948483013/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1151235/262144) (1153533/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (9003/2048) (1149/262144) (by norm_num) hx13
  have hc13r : (-1576530249/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3069720051/10000000000) := cos_encl2 _ (9003/2048) (isub (-1576530249/5000000000) (-3069720051/10000000000) (imul_py (-3111405219/10000000000) (-311137533/1000000000) pt108.1 hd13.1 (by norm_num)) (imul_nx (-41655279/10000000000) (41655279/10000000000) pt108.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-148707449/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9489910323/10000000000) := sin_encl2 _ (9003/2048) (iadd (-148707449/156250000) (-9489910323/10000000000) (imul_py (-380145567/400000000) (-2375886971/2500000000) pt108.2 hd13.1 (by norm_num)) (imul_nx (-13637561/10000000000) (13637561/10000000000) pt108.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1576530249/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3069720051/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-148707449/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9489910323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-84860739/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-204485011/2500000000) := imul_px (-84860739/1000000000) (-204485011/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1280728893/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-158039201/625000000) := imul_px (-1280728893/5000000000) (-158039201/625000000) hp13 hs13 (by norm_num)
  have hS13 : (-1184671997/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-987171369/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (441476901/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (165987573/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp286 rp287 h1 h2
  have hx14r : (943166101387537789/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37735550874015155429/1024000000000000000) := imul_nn (943166101387537789/25600000000000000) (37735550874015155429/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5689703/1048576) (5699225/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5561/1024) (4761/1048576) (by norm_num) hx14
  have hc14r : (51145423/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (413440987/625000000) := cos_encl2 _ (5561/1024) (isub (51145423/78125000) (413440987/625000000) (imul_nn (131616021/200000000) (3290434443/5000000000) pt111.1 hd14.1 (by norm_num)) (imul_nx (-17093453/5000000000) (17093453/5000000000) pt111.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7559300009/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-749946227/1000000000) := sin_encl2 _ (5561/1024) (iadd (-7559300009/10000000000) (-749946227/1000000000) (imul_py (-3764709973/5000000000) (-7529342333/10000000000) pt111.2 hd14.1 (by norm_num)) (imul_px (-29880063/10000000000) (29880063/10000000000) pt111.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (51145423/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (413440987/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7559300009/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-749946227/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1678975171/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (85705467/500000000) := imul_nn (1678975171/10000000000) (85705467/500000000) hp14 hc14 (by norm_num)
  have hi14 : (-979392099/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-961673521/5000000000) := imul_px (-979392099/5000000000) (-961673521/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-690368823/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-130116699/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1517307297/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1093409177/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp288 rp289 h1 h2
  have hx15r : (77425863299686439161/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1210064728728067069/32000000000000000) := imul_nn (77425863299686439161/2048000000000000000) (1210064728728067069/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (55711/524288) (60513/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (227/2048) (2401/524288) (by norm_num) hx15
  have hc15r : (9933465717/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4971850541/5000000000) := cos_encl2 _ (227/2048) (isub (9933465717/10000000000) (4971850541/5000000000) (imul_nn (993853129/1000000000) (9938635509/10000000000) pt114.1 hd15.1 (by norm_num)) (imul_px (-5065573/10000000000) (5065573/10000000000) pt114.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (530302139/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1151644719/10000000000) := sin_encl2 _ (227/2048) (iadd (530302139/5000000000) (1151644719/10000000000) (imul_nn (553059349/5000000000) (1106130299/10000000000) pt114.2 hd15.1 (by norm_num)) (imul_px (-2275721/500000000) (2275721/500000000) pt114.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9933465717/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4971850541/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (530302139/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1151644719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1229273499/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2487255269/10000000000) := imul_nn (1229273499/5000000000) (2487255269/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (131250539/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (4501019/156250000) := imul_nn (131250539/5000000000) (4501019/156250000) hp15 hs15 (by norm_num)
  have hS15 : (70727127/400000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2227021871/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1254806219/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-805343961/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp290 rp291 h1 h2
  have hx16r : (39635542078765365811/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79289799131458292079/2048000000000000000) := imul_nn (39635542078765365811/1024000000000000000) (79289799131458292079/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (528203/524288) (533173/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2073/2048) (2485/524288) (by norm_num) hx16
  have hc16r : (5259651551/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5340097781/10000000000) := cos_encl2 _ (2073/2048) (isub (5259651551/10000000000) (5340097781/10000000000) (imul_nn (5299844899/10000000000) (5299904433/10000000000) pt117.1 hd16.1 (by norm_num)) (imul_px (-10048337/2500000000) (10048337/2500000000) pt117.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8454820607/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2126289107/2500000000) := sin_encl2 _ (2073/2048) (iadd (8454820607/10000000000) (2126289107/2500000000) (imul_nn (847994089/1000000000) (1696007229/2000000000) pt117.2 hd16.1 (by norm_num)) (imul_px (-25120283/10000000000) (25120283/10000000000) pt117.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5259651551/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5340097781/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8454820607/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2126289107/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1259164183/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (161543199/1250000000) := imul_nn (1259164183/10000000000) (161543199/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (2024089843/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (411662927/2000000000) := imul_nn (2024089843/10000000000) (411662927/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (1513671179/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3519367463/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (96160453/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (626485337/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp292 rp293 h1 h2
  have hx17r : (20251100679971099029/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324094107640036984401/8192000000000000000) := imul_nn (20251100679971099029/512000000000000000) (324094107640036984401/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1943673/1048576) (1953671/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1903/1024) (4999/1048576) (by norm_num) hx17
  have hc17r : (-1441126237/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-139539407/500000000) := cos_encl2 _ (1903/1024) (isub (-1441126237/5000000000) (-139539407/500000000) (imul_py (-113461457/400000000) (-2836504189/10000000000) pt120.1 hd17.1 (by norm_num)) (imul_px (-45716049/10000000000) (45716049/10000000000) pt120.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1196954511/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9602790973/10000000000) := sin_encl2 _ (1903/1024) (iadd (1196954511/1250000000) (9602790973/10000000000) (imul_nn (9589159043/10000000000) (4794634009/5000000000) pt120.2 hd17.1 (by norm_num)) (imul_nx (-2704591/2000000000) (2704591/2000000000) pt120.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1441126237/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-139539407/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1196954511/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9602790973/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-84527597/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-129510897/2000000000) := imul_px (-84527597/1250000000) (-129510897/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (2221861993/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2252962507/10000000000) := imul_nn (2221861993/10000000000) (2252962507/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1175560791/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1435906489/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2991145617/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3505933181/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3822731/16777216) := rpow_mid 18 (by norm_num) rp294 rp295 h1 h2
  have hx18r : (10329827366247793673/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16531625787880129523/409600000000000000) := imul_nn (10329827366247793673/256000000000000000) (16531625787880129523/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (347573/131072) (348875/131072) hx18r (by norm_num)
  have hd18 := dtrig _ (5441/2048) (651/131072) (by norm_num) hx18
  have hc18r : (-1774115453/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8824170259/10000000000) := cos_encl2 _ (5441/2048) (isub (-1774115453/2000000000) (-8824170259/10000000000) (imul_py (-4423714163/5000000000) (-4423659599/5000000000) pt123.1 hd18.1 (by norm_num)) (imul_px (-23148939/10000000000) (23148939/10000000000) pt123.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (923358977/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2352369027/5000000000) := sin_encl2 _ (5441/2048) (iadd (923358977/2000000000) (2352369027/5000000000) (imul_nn (186429509/400000000) (2330397607/5000000000) pt123.2 hd18.1 (by norm_num)) (imul_nx (-1098571/250000000) (1098571/250000000) pt123.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1774115453/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8824170259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (923358977/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2352369027/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1010591707/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-497008403/2500000000) := imul_px (-1010591707/5000000000) (-497008403/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (1040136709/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (535993219/5000000000) := imul_nn (1040136709/10000000000) (535993219/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (41242271/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (441889683/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2015641163/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4577919619/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (232401/1048576) := rpow_mid 19 (by norm_num) rp296 rp297 h1 h2
  have hx19r : (84184454853320781909/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42102164908241341547/1024000000000000000) := imul_nn (84184454853320781909/2048000000000000000) (42102164908241341547/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (893013/262144) (895659/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6987/2048) (1323/262144) (by norm_num) hx19
  have hc19r : (-4825548003/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-300751483/312500000) := cos_encl2 _ (6987/2048) (isub (-4825548003/5000000000) (-300751483/312500000) (imul_py (-9637633101/10000000000) (-9637510361/10000000000) pt126.1 hd19.1 (by norm_num)) (imul_nx (-2692581/2000000000) (2692581/2000000000) pt126.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-27162281/100000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1309457427/5000000000) := sin_encl2 _ (6987/2048) (iadd (-27162281/100000000) (-1309457427/5000000000) (imul_py (-166724279/625000000) (-266755449/1000000000) pt126.2 hd19.1 (by norm_num)) (imul_nx (-12159909/2500000000) (12159909/2500000000) pt126.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4825548003/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-300751483/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-27162281/100000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1309457427/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2139019359/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1054314391/5000000000) := imul_px (-2139019359/10000000000) (-1054314391/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-18812839/312500000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-7172553/125000000) := imul_px (-18812839/312500000) (-7172553/125000000) hp19 hs19 (by norm_num)
  have hS19 : (-1809081191/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-153106177/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1714635739/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4004115379/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1811043/8388608) := rpow_mid 20 (by norm_num) rp298 rp299 h1 h2
  have hx20r : (85650981433155223959/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (342684810504217078817/8192000000000000000) := imul_nn (85650981433155223959/2048000000000000000) (342684810504217078817/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4322591/1048576) (4333281/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8453/2048) (5345/1048576) (by norm_num) hx20
  have hc20r : (-5564055761/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5478985973/10000000000) := cos_encl2 _ (8453/2048) (isub (-5564055761/10000000000) (-5478985973/10000000000) (imul_py (-1104311347/2000000000) (-5521484999/10000000000) pt129.1 hd20.1 (by norm_num)) (imul_nx (-21249513/5000000000) (21249513/5000000000) pt129.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8365555867/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16618313/20000000) := sin_encl2 _ (8453/2048) (iadd (-8365555867/10000000000) (-16618313/20000000) (imul_py (-8337410343/10000000000) (-1042162753/1250000000) pt129.2 hd20.1 (by norm_num)) (imul_nx (-7036381/2500000000) (7036381/2500000000) pt129.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5564055761/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5478985973/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8365555867/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-16618313/20000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-600620761/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-292278111/2500000000) := imul_px (-600620761/5000000000) (-292278111/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-1806066203/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-354603509/2000000000) := imul_px (-1806066203/10000000000) (-354603509/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-3010322713/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-119698093/500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (64928211/400000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1115548917/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1766387/8388608) := rpow_mid 21 (by norm_num) rp300 rp301 h1 h2
  have hx21r : (87045941016923454271/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2176662288585766807/51200000000000000) := imul_nn (87045941016923454271/2048000000000000000) (2176662288585766807/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1259171/262144) (1261917/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (1231/256) (1373/262144) (by norm_num) hx21
  have hc21r : (227104397/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1012697969/10000000000) := cos_encl2 _ (1231/256) (isub (227104397/2500000000) (1012697969/10000000000) (imul_nn (96055119/1000000000) (960564367/10000000000) pt132.1 hd21.1 (by norm_num)) (imul_nx (-26066801/5000000000) (26066801/5000000000) pt132.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4979394963/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2487147833/2500000000) := sin_encl2 _ (1231/256) (iadd (-4979394963/5000000000) (-2487147833/2500000000) (imul_py (-9953758893/10000000000) (-1990724473/2000000000) pt132.2 hd21.1 (by norm_num)) (imul_px (-5031033/10000000000) (5031033/10000000000) pt132.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (227104397/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1012697969/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4979394963/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2487147833/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (94511763/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (53310887/2500000000) := imul_nn (94511763/5000000000) (53310887/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-2097019799/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2070102821/10000000000) := imul_px (-2097019799/10000000000) (-2070102821/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2821299187/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-272589789/1250000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-118453631/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (160995013/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (862417/4194304) := rpow_mid 22 (by norm_num) rp302 rp303 h1 h2
  have hx22r : (88375994783940651443/2048000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353587437282213734283/8192000000000000000) := imul_nn (88375994783940651443/2048000000000000000) (353587437282213734283/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5718121/1048576) (5729175/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11179/2048) (5527/1048576) (by norm_num) hx22
  have hc22r : (3374525661/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6826558793/10000000000) := cos_encl2 _ (11179/2048) (isub (3374525661/5000000000) (6826558793/10000000000) (imul_nn (678775791/1000000000) (1357570441/2000000000) pt135.1 hd22.1 (by norm_num)) (imul_nx (-9676647/2500000000) (9676647/2500000000) pt135.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-461196693/625000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1826872027/2500000000) := sin_encl2 _ (11179/2048) (iadd (-461196693/625000000) (-1826872027/2500000000) (imul_py (-1835842151/2500000000) (-229477081/312500000) pt135.2 hd22.1 (by norm_num)) (imul_px (-8944621/2500000000) (8944621/2500000000) pt135.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3374525661/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6826558793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-461196693/625000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1826872027/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (685528767/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1403651323/10000000000) := imul_nn (685528767/5000000000) (1403651323/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-11853691/78125000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-742251477/5000000000) := imul_px (-11853691/78125000) (-742251477/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1450241653/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-777066989/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-497771743/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1323507941/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3372085/16777216) := rpow_mid 23 (by norm_num) rp304 rp305 h1 h2
  have hx23r : (44823457563801668873/1024000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (358672318854454006377/8192000000000000000) := imul_nn (44823457563801668873/1024000000000000000) (358672318854454006377/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (99513/16384) (99687/16384) hx23r (by norm_num)
  have hd23 := dtrig _ (6225/1024) (87/16384) (by norm_num) hx23
  have hc23r : (391262839/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2450808207/2500000000) := cos_encl2 _ (6225/1024) (isub (391262839/400000000) (2450808207/2500000000) (imul_nn (1224041609/1250000000) (9792470931/10000000000) pt138.1 hd23.1 (by norm_num)) (imul_nx (-10761897/10000000000) (10761897/10000000000) pt138.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2078698643/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-987336439/5000000000) := sin_encl2 _ (6225/1024) (iadd (-2078698643/10000000000) (-987336439/5000000000) (imul_py (-126668753/625000000) (-2026671473/10000000000) pt138.2 hd23.1 (by norm_num)) (imul_px (-10399719/2000000000) (10399719/2000000000) pt138.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (391262839/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2450808207/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2078698643/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-987336439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1942081221/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1970370673/10000000000) := imul_nn (1942081221/10000000000) (1970370673/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-8356033/200000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-392061267/10000000000) := imul_px (-8356033/200000000) (-392061267/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (30739973/625000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (298325921/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1204444311/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-214446151/1250000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (206215/1048576) := rpow_mid 24 (by norm_num) rp306 rp307 h1 h2
  have hx24r : (90863737063451105591/2048000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (363540755707434499613/8192000000000000000) := imul_nn (90863737063451105591/2048000000000000000) (363540755707434499613/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (403447/1048576) (414729/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (799/2048) (5641/1048576) (by norm_num) hx24
  have hc24r : (461398859/500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1853806087/2000000000) := cos_encl2 _ (799/2048) (isub (461398859/500000000) (1853806087/2000000000) (imul_nn (9248436891/10000000000) (2312142681/2500000000) pt141.1 hd24.1 (by norm_num)) (imul_px (-20459711/10000000000) (20459711/10000000000) pt141.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (3753339283/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1926451481/5000000000) := sin_encl2 _ (799/2048) (iadd (3753339283/10000000000) (1926451481/5000000000) (imul_nn (760618721/2000000000) (23769679/62500000) pt141.2 hd24.1 (by norm_num)) (imul_px (-24877161/5000000000) (24877161/5000000000) pt141.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (461398859/500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1853806087/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (3753339283/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1926451481/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (358479829/2000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1822865593/10000000000) := imul_nn (358479829/2000000000) (1822865593/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (364515537/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (757719407/10000000000) := imul_nn (364515537/5000000000) (757719407/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2284238713/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3016169277/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-419964387/2500000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-957849801/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (6311/32768) := rpow_mid 25 (by norm_num) rp308 rp309 h1 h2
  have hx25r : (11503859838597464537/256000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368210424482601103709/8192000000000000000) := imul_nn (11503859838597464537/256000000000000000) (368210424482601103709/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1001021/1048576) (1012163/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (983/1024) (5571/1048576) (by norm_num) hx25
  have hc25r : (355744819/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2889520827/5000000000) := cos_encl2 _ (983/1024) (isub (355744819/625000000) (2889520827/5000000000) (imul_nn (716929863/1250000000) (2867759927/5000000000) pt144.1 hd25.1 (by norm_num)) (imul_px (-217609/50000000) (217609/50000000) pt144.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (326444147/400000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4111082001/5000000000) := sin_encl2 _ (983/1024) (iadd (326444147/400000000) (4111082001/5000000000) (imul_nn (8191576031/10000000000) (4095845823/5000000000) pt144.2 hd25.1 (by norm_num)) (imul_px (-7618089/2500000000) (7618089/2500000000) pt144.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (355744819/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (2889520827/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (326444147/400000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (4111082001/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (33829493/312500000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (139127853/1250000000) := imul_nn (33829493/312500000) (139127853/1250000000) hp25 hc25 (by norm_num)
  have hi25 : (1552157529/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (39588987/250000000) := imul_nn (1552157529/10000000000) (39588987/250000000) hp25 hs25 (by norm_num)
  have hS25 : (3366782489/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4129192101/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-127700019/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (625709679/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have e1 := imul_py (-2016207081/10000000000) (-407696317/2500000000) hM hS25 (by norm_num)
  have e2 := imul_px (-1783170517/10000000000) (349490019/400000000) hT hI25 (by norm_num)
  have e3 := icmul (33829493/12500000) (139127853/50000000) (((25:ℕ)):ℝ) (by positivity) hr25 (by norm_num)
  have hPR : (11632108401/5000000000) ≤ PRe 25 σ t ∧ PRe 25 σ t ≤ (34932035807/10000000000) := iadd (11632108401/5000000000) (34932035807/10000000000) (iadd (-1899688799/5000000000) (7106465207/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (367201531/78125000) (57658986039/10000000000) hT hS25 (by norm_num)
  have f2 := imul_nx (-61104461/2000000000) (2494141/400000000) hM hI25 (by norm_num)
  have f3 := icmul (1552157529/400000000) (39588987/10000000) (((25:ℕ)):ℝ) (by positivity) hi25 (by norm_num)
  have hPI : (7350455443/10000000000) ≤ PIm 25 σ t ∧ PIm 25 σ t ≤ (19160570119/10000000000) := isub (7350455443/10000000000) (19160570119/10000000000) (isub (46939442443/10000000000) (7245563543/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (131/256) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (3/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-33966761/625000000) (-524357141/10000000000) hM hr25 (by norm_num)
  have u2 := imul_nn (21668816363/10000000000) (22112420957/10000000000) hT hi25 (by norm_num)
  have hY := iadd (21125348187/10000000000) (2698507977/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (15112797411/10000000000) (971372939/625000000) hT hr25 (by norm_num)
  have v2 := imul_py (-773222403/10000000000) (-751826303/10000000000) hM hi25 (by norm_num)
  have hYI := isub (7932311857/5000000000) (16315189427/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-629425049/2500000000) (-495727539/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-976189738587/5000000000) (-1951420061587/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (654396057/2000000000) (87273407/200000000) hT h2s (by norm_num)
  have g1 := imul_py (-217304291921/10000000000) (-211249764203/10000000000) hw hr25 (by norm_num)
  have g2 := imul_nn (507862883/10000000000) (172753289/2500000000) hwi hi25 (by norm_num)
  have hZ := iadd (-108398214519/5000000000) (-210558751047/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (354206189/10000000000) (48568647/1000000000) hwi hr25 (by norm_num)
  have g4 := imul_py (-77292725741/2500000000) (-302891134083/10000000000) hw hi25 (by norm_num)
  have hZI := isub (18952833767/625000000) (154828294717/5000000000) g3 g4 (by norm_num)
  have hPR2 : (1174753013/1000000000) ≤ PRe2 25 σ t ∧ PRe2 25 σ t ≤ (23667499211/10000000000) := PRe2_encl 25 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (203678529/10000000000) ≤ PIm2 25 σ t ∧ PIm2 25 σ t ≤ (6130223447/5000000000) := PIm2_encl 25 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1174753013/1000000000)^2 ≤ PRe2 25 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (203678529/10000000000)^2 ≤ PIm2 25 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 25 σ t (131/256) (33/64) (114391/8192) (6311/32768) (1174753013/1000000000) (203678529/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp25.2 hdR hdI (by norm_num)

end RB2_H_c47
end EM

#print axioms EM.RB2_H_c47.tile0
#print axioms EM.RB2_H_c47.tile1
#print axioms EM.RB2_H_c47.tile2
#print axioms EM.RB2_H_c47.tile3
#print axioms EM.RB2_H_c47.tile4
#print axioms EM.RB2_H_c47.tile5
#print axioms EM.RB2_H_c47.tile6
#print axioms EM.RB2_H_c47.tile7
#print axioms EM.RB2_H_c47.tile8
#print axioms EM.RB2_H_c47.tile9
