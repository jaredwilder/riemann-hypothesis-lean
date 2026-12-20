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
namespace RB2_H_c48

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

theorem pt0 : ((-9675673719/10000000000) ≤ Real.cos (6957/2048) ∧ Real.cos (6957/2048) ≤ (-4837836859/5000000000)) ∧ ((-2526131051/10000000000) ≤ Real.sin (6957/2048) ∧ Real.sin (6957/2048) ≤ (-50522621/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 132 256 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (11767313/16777216) :=
  rpow_hi 2 (by norm_num) (131/256) 131 256 (11767313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-373617303/400000000) ≤ Real.cos (2843/1024) ∧ Real.cos (2843/1024) ≤ (-4670216287/5000000000)) ∧ ((1785799493/5000000000) ≤ Real.sin (2843/1024) ∧ Real.sin (2843/1024) ≤ (3571598987/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 132 256 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (9562427/16777216) :=
  rpow_hi 3 (by norm_num) (131/256) 131 256 (9562427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((4361909741/5000000000) ≤ Real.cos (523/1024) ∧ Real.cos (523/1024) ≤ (8723819483/10000000000)) ∧ ((1222062131/2500000000) ≤ Real.sin (523/1024) ∧ Real.sin (523/1024) ≤ (195529941/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 132 256 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (8253433/16777216) :=
  rpow_hi 4 (by norm_num) (131/256) 131 256 (8253433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-8845068369/10000000000) ≤ Real.cos (1857/512) ∧ Real.cos (1857/512) ≤ (-552816773/625000000)) ∧ ((-1166318073/2500000000) ≤ Real.sin (1857/512) ∧ Real.sin (1857/512) ≤ (-4665272291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 132 256 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (7362817/16777216) :=
  rpow_hi 5 (by norm_num) (131/256) 131 256 (7362817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((4969597023/5000000000) ≤ Real.cos (6321/1024) ∧ Real.cos (6321/1024) ≤ (9939194047/10000000000)) ∧ ((-1101100223/10000000000) ≤ Real.sin (6321/1024) ∧ Real.sin (6321/1024) ≤ (-550550111/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 132 256 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1676739/4194304) :=
  rpow_hi 6 (by norm_num) (131/256) 131 256 (1676739/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-45438717/100000000) ≤ Real.cos (4183/2048) ∧ Real.cos (4183/2048) ≤ (-4543871699/10000000000)) ∧ ((8908042993/10000000000) ≤ Real.sin (4183/2048) ∧ Real.sin (4183/2048) ≤ (4454021497/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 132 256 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1549557/4194304) :=
  rpow_hi 7 (by norm_num) (131/256) 131 256 (1549557/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1801511863/2500000000) ≤ Real.cos (8003/2048) ∧ Real.cos (8003/2048) ≤ (-7206047451/10000000000)) ∧ ((-3466730453/5000000000) ≤ Real.sin (8003/2048) ∧ Real.sin (8003/2048) ≤ (-1386692181/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 132 256 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2894423/8388608) :=
  rpow_hi 8 (by norm_num) (131/256) 131 256 (2894423/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((232671169/312500000) ≤ Real.cos (11371/2048) ∧ Real.cos (11371/2048) ≤ (7445477409/10000000000)) ∧ ((-3337846093/5000000000) ≤ Real.sin (11371/2048) ∧ Real.sin (11371/2048) ≤ (-1335138437/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 132 256 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (5450249/16777216) :=
  rpow_hi 9 (by norm_num) (131/256) 131 256 (5450249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((59038487/80000000) ≤ Real.cos (1517/2048) ∧ Real.cos (1517/2048) ≤ (1844952719/2500000000)) ∧ ((843526743/1250000000) ≤ Real.sin (1517/2048) ∧ Real.sin (1517/2048) ≤ (1349642789/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 132 256 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1291045/4194304) :=
  rpow_hi 10 (by norm_num) (131/256) 131 256 (1291045/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-600357789/1250000000) ≤ Real.cos (4243/2048) ∧ Real.cos (4243/2048) ≤ (-4802862311/10000000000)) ∧ ((175422363/200000000) ≤ Real.sin (4243/2048) ∧ Real.sin (4243/2048) ≤ (8771118151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 132 256 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1229589/4194304) :=
  rpow_hi 11 (by norm_num) (131/256) 131 256 (1229589/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9895017961/10000000000) ≤ Real.cos (6731/2048) ∧ Real.cos (6731/2048) ≤ (-247375449/250000000)) ∧ ((-722602857/5000000000) ≤ Real.sin (6731/2048) ∧ Real.sin (6731/2048) ≤ (-1445205713/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 132 256 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (588021/2097152) :=
  rpow_hi 12 (by norm_num) (131/256) 131 256 (588021/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-1513879021/5000000000) ≤ Real.cos (9021/2048) ∧ Real.cos (9021/2048) ≤ (-3027758041/10000000000)) ∧ ((-4765309047/5000000000) ≤ Real.sin (9021/2048) ∧ Real.sin (9021/2048) ≤ (-9530618093/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 132 256 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4515381/16777216) :=
  rpow_hi 13 (by norm_num) (131/256) 131 256 (4515381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((6646790399/10000000000) ≤ Real.cos (2785/512) ∧ Real.cos (2785/512) ≤ (1038561/1562500)) ∧ ((-747129021/1000000000) ≤ Real.sin (2785/512) ∧ Real.sin (2785/512) ≤ (-7471290209/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 132 256 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4347353/16777216) :=
  rpow_hi 14 (by norm_num) (131/256) 131 256 (4347353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((4963973001/5000000000) ≤ Real.cos (123/1024) ∧ Real.cos (123/1024) ≤ (9927946003/10000000000)) ∧ ((149785689/1250000000) ≤ Real.sin (123/1024) ∧ Real.sin (123/1024) ≤ (1198285513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 132 256 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1049137/4194304) :=
  rpow_hi 15 (by norm_num) (131/256) 131 256 (1049137/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((2612584561/5000000000) ≤ Real.cos (2091/2048) ∧ Real.cos (2091/2048) ≤ (5225169123/10000000000)) ∧ ((4263144603/5000000000) ≤ Real.sin (2091/2048) ∧ Real.sin (2091/2048) ≤ (8526289207/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 132 256 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2030109/8388608) :=
  rpow_hi 16 (by norm_num) (131/256) 131 256 (2030109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-2925376017/10000000000) ≤ Real.cos (3825/2048) ∧ Real.cos (3825/2048) ≤ (-182836001/625000000)) ∧ ((2390635051/2500000000) ≤ Real.sin (3825/2048) ∧ Real.sin (3825/2048) ≤ (1912508041/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 132 256 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3936193/16777216) :=
  rpow_hi 17 (by norm_num) (131/256) 131 256 (3936193/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-8890286763/10000000000) ≤ Real.cos (1365/512) ∧ Real.cos (1365/512) ≤ (-4445143381/5000000000)) ∧ ((4578515183/10000000000) ≤ Real.sin (1365/512) ∧ Real.sin (1365/512) ≤ (286157199/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (33/64) 132 256 (118119/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3822731/16777216) :=
  rpow_hi 18 (by norm_num) (131/256) 131 256 (3822731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9612470573/10000000000) ≤ Real.cos (3503/1024) ∧ Real.cos (3503/1024) ≤ (-2403117643/2500000000)) ∧ ((-2756884019/10000000000) ≤ Real.sin (3503/1024) ∧ Real.sin (3503/1024) ≤ (-1378442009/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (33/64) 132 256 (229743/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (232401/1048576) :=
  rpow_hi 19 (by norm_num) (131/256) 131 256 (232401/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-5435776937/10000000000) ≤ Real.cos (4237/1024) ∧ Real.cos (4237/1024) ≤ (-679472117/1250000000)) ∧ ((-2098397143/2500000000) ≤ Real.sin (4237/1024) ∧ Real.sin (4237/1024) ≤ (-8393588571/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (33/64) 132 256 (1789971/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1811043/8388608) :=
  rpow_hi 20 (by norm_num) (131/256) 131 256 (1811043/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((1062576991/10000000000) ≤ Real.cos (9869/2048) ∧ Real.cos (9869/2048) ≤ (33205531/312500000)) ∧ ((-2485846563/2500000000) ≤ Real.sin (9869/2048) ∧ Real.sin (9869/2048) ≤ (-9943386251/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (33/64) 132 256 (3491003/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1766387/8388608) :=
  rpow_hi 21 (by norm_num) (131/256) 131 256 (1766387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((1372558451/2000000000) ≤ Real.cos (175/32) ∧ Real.cos (175/32) ≤ (107231129/156250000)) ∧ ((-7273381777/10000000000) ≤ Real.sin (175/32) ∧ Real.sin (175/32) ≤ (-454586361/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (33/64) 132 256 (3408261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (862417/4194304) :=
  rpow_hi 22 (by norm_num) (131/256) 131 256 (862417/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((9812737359/10000000000) ≤ Real.cos (12471/2048) ∧ Real.cos (12471/2048) ≤ (122659217/125000000)) ∧ ((-1926184183/10000000000) ≤ Real.sin (12471/2048) ∧ Real.sin (12471/2048) ≤ (-963092091/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 23 (by norm_num) (33/64) 132 256 (3331031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3372085/16777216) :=
  rpow_hi 23 (by norm_num) (131/256) 131 256 (3372085/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((9209088071/10000000000) ≤ Real.cos (205/512) ∧ Real.cos (205/512) ≤ (1151136009/1250000000)) ∧ ((194889051/500000000) ≤ Real.sin (205/512) ∧ Real.sin (205/512) ≤ (3897781021/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 24 (by norm_num) (33/64) 132 256 (407341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (206215/1048576) :=
  rpow_hi 24 (by norm_num) (131/256) 131 256 (206215/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((5647193937/10000000000) ≤ Real.cos (497/512) ∧ Real.cos (497/512) ≤ (2823596969/5000000000)) ∧ ((257900933/312500000) ≤ Real.sin (497/512) ∧ Real.sin (497/512) ≤ (8252829857/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 25 (by norm_num) (33/64) 132 256 (3190853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (6311/32768) :=
  rpow_hi 25 (by norm_num) (131/256) 131 256 (6311/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((105410977/2000000000) ≤ Real.cos (3109/2048) ∧ Real.cos (3109/2048) ≤ (263527443/5000000000)) ∧ ((4993050499/5000000000) ≤ Real.sin (3109/2048) ∧ Real.sin (3109/2048) ≤ (9986100999/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 26 (by norm_num) (33/64) 132 256 (3126971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (791757/4194304) :=
  rpow_hi 26 (by norm_num) (131/256) 131 256 (791757/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-4834738789/5000000000) ≤ Real.cos (3481/1024) ∧ Real.cos (3481/1024) ≤ (-9669477577/10000000000)) ∧ ((-2549745749/10000000000) ≤ Real.sin (3481/1024) ∧ Real.sin (3481/1024) ≤ (-637436437/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (131/256) 131 256 (2941827/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 130 256 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-1870517121/2000000000) ≤ Real.cos (5693/2048) ∧ Real.cos (5693/2048) ≤ (-2338146401/2500000000)) ∧ ((3539652879/10000000000) ≤ Real.sin (5693/2048) ∧ Real.sin (5693/2048) ≤ (44245661/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (131/256) 131 256 (4781211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 130 256 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((4351126877/5000000000) ≤ Real.cos (1055/2048) ∧ Real.cos (1055/2048) ≤ (1740450751/2000000000)) ∧ ((4926538297/10000000000) ≤ Real.sin (1055/2048) ∧ Real.sin (1055/2048) ≤ (2463269149/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (131/256) 131 256 (2063357/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 130 256 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-8819883291/10000000000) ≤ Real.cos (7439/2048) ∧ Real.cos (7439/2048) ≤ (-881988329/1000000000)) ∧ ((-2356356231/5000000000) ≤ Real.sin (7439/2048) ∧ Real.sin (7439/2048) ≤ (-4712712461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (131/256) 131 256 (1840703/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 130 256 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((9945983167/10000000000) ≤ Real.cos (12655/2048) ∧ Real.cos (12655/2048) ≤ (155405987/156250000)) ∧ ((-1037987877/10000000000) ≤ Real.sin (12655/2048) ∧ Real.sin (12655/2048) ≤ (-259496969/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (131/256) 131 256 (6706951/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 130 256 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-1151164971/2500000000) ≤ Real.cos (4197/2048) ∧ Real.cos (4197/2048) ≤ (-4604659883/10000000000)) ∧ ((2219193369/2500000000) ≤ Real.sin (4197/2048) ∧ Real.sin (4197/2048) ≤ (8876773477/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (131/256) 131 256 (6198223/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 130 256 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-7158482747/10000000000) ≤ Real.cos (8017/2048) ∧ Real.cos (8017/2048) ≤ (-3579241373/5000000000)) ∧ ((-1745639653/2500000000) ≤ Real.sin (8017/2048) ∧ Real.sin (8017/2048) ≤ (-6982558611/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (131/256) 131 256 (5788841/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 130 256 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((3747085749/5000000000) ≤ Real.cos (5693/1024) ∧ Real.cos (5693/1024) ≤ (7494171499/10000000000)) ∧ ((-6620981313/10000000000) ≤ Real.sin (5693/1024) ∧ Real.sin (5693/1024) ≤ (-103452833/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (131/256) 131 256 (1362561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 130 256 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((7330187981/10000000000) ≤ Real.cos (383/512) ∧ Real.cos (383/512) ≤ (3665093991/5000000000)) ∧ ((6802083809/10000000000) ≤ Real.sin (383/512) ∧ Real.sin (383/512) ≤ (680208381/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (131/256) 131 256 (5164175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 130 256 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-1217809851/2500000000) ≤ Real.cos (4259/2048) ∧ Real.cos (4259/2048) ≤ (-4871239403/10000000000)) ∧ ((4366664249/5000000000) ≤ Real.sin (4259/2048) ∧ Real.sin (4259/2048) ≤ (8733328499/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (131/256) 131 256 (4918351/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 130 256 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-9882680867/10000000000) ≤ Real.cos (1687/512) ∧ Real.cos (1687/512) ≤ (-4941340433/5000000000)) ∧ ((-1527291361/10000000000) ≤ Real.sin (1687/512) ∧ Real.sin (1687/512) ≤ (-9545571/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (131/256) 131 256 (4704163/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 130 256 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-368567883/1250000000) ≤ Real.cos (4519/1024) ∧ Real.cos (4519/1024) ≤ (-2948543063/10000000000)) ∧ ((-477771111/500000000) ≤ Real.sin (4519/1024) ∧ Real.sin (4519/1024) ≤ (-9555422219/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (131/256) 131 256 (282211/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 130 256 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((6712198467/10000000000) ≤ Real.cos (5579/1024) ∧ Real.cos (5579/1024) ≤ (1678049617/2500000000)) ∧ ((-3706291669/5000000000) ≤ Real.sin (5579/1024) ∧ Real.sin (5579/1024) ≤ (-7412583337/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (131/256) 131 256 (1086837/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 130 256 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((9917030879/10000000000) ≤ Real.cos (33/256) ∧ Real.cos (33/256) ≤ (61981443/62500000)) ∧ ((321373861/2500000000) ≤ Real.sin (33/256) ∧ Real.sin (33/256) ≤ (257099089/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (131/256) 131 256 (4196543/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 130 256 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((64323051/125000000) ≤ Real.cos (1055/1024) ∧ Real.cos (1055/1024) ≤ (5145844081/10000000000)) ∧ ((8574397279/10000000000) ≤ Real.sin (1055/1024) ∧ Real.sin (1055/1024) ≤ (53589983/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (131/256) 131 256 (4060213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 130 256 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-120558553/400000000) ≤ Real.cos (961/512) ∧ Real.cos (961/512) ≤ (-188372739/625000000)) ∧ ((4767494679/5000000000) ≤ Real.sin (961/512) ∧ Real.sin (961/512) ≤ (9534989359/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (131/256) 131 256 (984047/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((17:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1989999/8388608) :=
  rpow_hi 17 (by norm_num) (65/128) 130 256 (1989999/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-2233643549/2500000000) ≤ Real.cos (685/256) ∧ Real.cos (685/256) ≤ (-1786914839/2000000000)) ∧ ((4491479037/10000000000) ≤ Real.sin (685/256) ∧ Real.sin (685/256) ≤ (2245739519/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (131/256) 131 256 (1911363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((18:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (483267/2097152) :=
  rpow_hi 18 (by norm_num) (65/128) 130 256 (483267/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((-9585089951/10000000000) ≤ Real.cos (3513/1024) ∧ Real.cos (3513/1024) ≤ (-191701799/200000000)) ∧ ((-2850622853/10000000000) ≤ Real.sin (3513/1024) ∧ Real.sin (3513/1024) ≤ (-712655713/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (131/256) 131 256 (3718411/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((19:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3761431/16777216) :=
  rpow_hi 19 (by norm_num) (65/128) 130 256 (3761431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((-1070710081/2000000000) ≤ Real.cos (4247/1024) ∧ Real.cos (4247/1024) ≤ (-1338387601/2500000000)) ∧ ((-8446271253/10000000000) ≤ Real.sin (4247/1024) ∧ Real.sin (4247/1024) ≤ (-2111567813/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (131/256) 131 256 (3622081/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((20:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3664721/16777216) :=
  rpow_hi 20 (by norm_num) (65/128) 130 256 (3664721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((582238947/5000000000) ≤ Real.cos (4945/1024) ∧ Real.cos (4945/1024) ≤ (232895579/2000000000)) ∧ ((-4965984073/5000000000) ≤ Real.sin (4945/1024) ∧ Real.sin (4945/1024) ≤ (-1986393629/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (131/256) 131 256 (3532769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((21:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1787519/8388608) :=
  rpow_hi 21 (by norm_num) (65/128) 130 256 (1787519/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((1733373251/2500000000) ≤ Real.cos (2805/512) ∧ Real.cos (2805/512) ≤ (1386698601/2000000000)) ∧ ((-7206016567/10000000000) ≤ Real.sin (2805/512) ∧ Real.sin (2805/512) ≤ (-3603008283/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (131/256) 131 256 (3449663/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((22:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1745787/8388608) :=
  rpow_hi 22 (by norm_num) (65/128) 130 256 (1745787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((9831972061/10000000000) ≤ Real.cos (3123/512) ∧ Real.cos (3123/512) ≤ (4915986031/5000000000)) ∧ ((-456366449/2500000000) ≤ Real.sin (3123/512) ∧ Real.sin (3123/512) ≤ (-365093159/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (131/256) 131 256 (210755/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((23:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3413641/16777216) :=
  rpow_hi 23 (by norm_num) (65/128) 130 256 (3413641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((71614741/78125000) ≤ Real.cos (421/1024) ∧ Real.cos (421/1024) ≤ (9166686849/10000000000)) ∧ ((3996479979/10000000000) ≤ Real.sin (421/1024) ∧ Real.sin (421/1024) ≤ (199823999/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (131/256) 131 256 (3299435/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((24:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (208791/1048576) :=
  rpow_hi 24 (by norm_num) (65/128) 130 256 (208791/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((2781137399/5000000000) ≤ Real.cos (2009/2048) ∧ Real.cos (2009/2048) ≤ (5562274799/10000000000)) ∧ ((415515039/500000000) ≤ Real.sin (2009/2048) ∧ Real.sin (2009/2048) ≤ (8310300781/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (131/256) 131 256 (3231227/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((25:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3272117/16777216) :=
  rpow_hi 25 (by norm_num) (65/128) 130 256 (3272117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((419753969/10000000000) ≤ Real.cos (3131/2048) ∧ Real.cos (3131/2048) ≤ (41975397/1000000000)) ∧ ((4995593223/5000000000) ≤ Real.sin (3131/2048) ∧ Real.sin (3131/2048) ≤ (9991186447/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (131/256) 131 256 (3167023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((26:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (400949/2097152) :=
  rpow_hi 26 (by norm_num) (65/128) 130 256 (400949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((-1166308223/2500000000) ≤ Real.cos (4211/2048) ∧ Real.cos (4211/2048) ≤ (-4665232891/10000000000)) ∧ ((8845089149/10000000000) ≤ Real.sin (4211/2048) ∧ Real.sin (4211/2048) ≤ (176901783/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp151 : (1553223/8388608) ≤ (((27:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (131/256) 131 256 (1553223/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((27:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (196669/1048576) :=
  rpow_hi 27 (by norm_num) (65/128) 130 256 (196669/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt153 : ((-4832239583/5000000000) ≤ Real.cos (3483/1024) ∧ Real.cos (3483/1024) ≤ (-1932895833/2000000000)) ∧ ((-642156643/2500000000) ≤ Real.sin (3483/1024) ∧ Real.sin (3483/1024) ≤ (-2568626571/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt154 : ((-4682314687/5000000000) ≤ Real.cos (1425/512) ∧ Real.cos (1425/512) ≤ (-9364629373/10000000000)) ∧ ((175383271/500000000) ≤ Real.sin (1425/512) ∧ Real.sin (1425/512) ≤ (3507665421/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt155 : ((271266249/312500000) ≤ Real.cos (133/256) ∧ Real.cos (133/256) ≤ (8680519969/10000000000)) ∧ ((496473293/1000000000) ≤ Real.sin (133/256) ∧ Real.sin (133/256) ≤ (4964732931/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt156 : ((-2198610943/2500000000) ≤ Real.cos (3725/1024) ∧ Real.cos (3725/1024) ≤ (-8794443771/10000000000)) ∧ ((-4760016677/10000000000) ≤ Real.sin (3725/1024) ∧ Real.sin (3725/1024) ≤ (-1190004169/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt157 : ((9951894359/10000000000) ≤ Real.cos (12667/2048) ∧ Real.cos (12667/2048) ≤ (248797359/250000000)) ∧ ((-979693147/10000000000) ≤ Real.sin (12667/2048) ∧ Real.sin (12667/2048) ≤ (-489846573/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt158 : ((-932182689/2000000000) ≤ Real.cos (2105/1024) ∧ Real.cos (2105/1024) ≤ (-1165228361/2500000000)) ∧ ((221184151/250000000) ≤ Real.sin (2105/1024) ∧ Real.sin (2105/1024) ≤ (8847366041/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt159 : ((-7110583527/10000000000) ≤ Real.cos (8031/2048) ∧ Real.cos (8031/2048) ≤ (-3555291763/5000000000)) ∧ ((-281253201/400000000) ≤ Real.sin (8031/2048) ∧ Real.sin (8031/2048) ≤ (-878916253/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt160 : ((1885615893/2500000000) ≤ Real.cos (11401/2048) ∧ Real.cos (11401/2048) ≤ (7542463573/10000000000)) ∧ ((-1313183053/2000000000) ≤ Real.sin (11401/2048) ∧ Real.sin (11401/2048) ≤ (-51296213/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt161 : ((7276823543/10000000000) ≤ Real.cos (387/512) ∧ Real.cos (387/512) ≤ (909602943/1250000000)) ∧ ((3429571369/5000000000) ≤ Real.sin (387/512) ∧ Real.sin (387/512) ≤ (6859142739/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt162 : ((-2469659591/5000000000) ≤ Real.cos (4275/2048) ∧ Real.cos (4275/2048) ≤ (-4939319181/10000000000)) ∧ ((8695005809/10000000000) ≤ Real.sin (4275/2048) ∧ Real.sin (4275/2048) ≤ (869500581/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt163 : ((-986966283/1000000000) ≤ Real.cos (6765/2048) ∧ Real.cos (6765/2048) ≤ (-9869662829/10000000000)) ∧ ((-804635887/5000000000) ≤ Real.sin (6765/2048) ∧ Real.sin (6765/2048) ≤ (-1609271773/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt164 : ((-717281231/2500000000) ≤ Real.cos (9055/2048) ∧ Real.cos (9055/2048) ≤ (-2869124923/10000000000)) ∧ ((-4789783977/5000000000) ≤ Real.sin (9055/2048) ∧ Real.sin (9055/2048) ≤ (-9579567953/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt165 : ((3388544019/5000000000) ≤ Real.cos (1397/256) ∧ Real.cos (1397/256) ≤ (6777088039/10000000000)) ∧ ((-1470660773/2000000000) ≤ Real.sin (1397/256) ∧ Real.sin (1397/256) ≤ (-919162983/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt166 : ((9905349693/10000000000) ≤ Real.cos (141/1024) ∧ Real.cos (141/1024) ≤ (4952674847/5000000000)) ∧ ((343151519/2500000000) ≤ Real.sin (141/1024) ∧ Real.sin (141/1024) ≤ (1372606077/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt167 : ((2533038071/5000000000) ≤ Real.cos (2129/2048) ∧ Real.cos (2129/2048) ≤ (5066076143/10000000000)) ∧ ((4310883683/5000000000) ≤ Real.sin (2129/2048) ∧ Real.sin (2129/2048) ≤ (8621767367/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt168 : ((-606823/1953125) ≤ Real.cos (483/256) ∧ Real.cos (483/256) ≤ (-3106933759/10000000000)) ∧ ((380204077/400000000) ≤ Real.sin (483/256) ∧ Real.sin (483/256) ≤ (4752550963/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt169 : ((-89758581/100000000) ≤ Real.cos (5499/2048) ∧ Real.cos (5499/2048) ≤ (-8975858099/10000000000)) ∧ ((4408397823/10000000000) ≤ Real.sin (5499/2048) ∧ Real.sin (5499/2048) ≤ (4305076/9765625)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt170 : ((-955679523/1000000000) ≤ Real.cos (3523/1024) ∧ Real.cos (3523/1024) ≤ (-9556795229/10000000000)) ∧ ((-368011229/1250000000) ≤ Real.sin (3523/1024) ∧ Real.sin (3523/1024) ≤ (-2944089831/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt171 : ((-5270813323/10000000000) ≤ Real.cos (4257/1024) ∧ Real.cos (4257/1024) ≤ (-2635406661/5000000000)) ∧ ((-8498148441/10000000000) ≤ Real.sin (4257/1024) ∧ Real.sin (4257/1024) ≤ (-212453711/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt172 : ((630706351/5000000000) ≤ Real.cos (4955/1024) ∧ Real.cos (4955/1024) ≤ (1261412703/10000000000)) ∧ ((-4960061441/5000000000) ≤ Real.sin (4955/1024) ∧ Real.sin (4955/1024) ≤ (-9920122881/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt173 : ((1751754257/2500000000) ≤ Real.cos (11241/2048) ∧ Real.cos (11241/2048) ≤ (7007017029/10000000000)) ∧ ((-17836359/25000000) ≤ Real.sin (11241/2048) ∧ Real.sin (11241/2048) ≤ (-7134543599/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt174 : ((4925086507/5000000000) ≤ Real.cos (12513/2048) ∧ Real.cos (12513/2048) ≤ (1970034603/2000000000)) ∧ ((-1724555477/10000000000) ≤ Real.sin (12513/2048) ∧ Real.sin (12513/2048) ≤ (-431138869/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt175 : ((4562613067/5000000000) ≤ Real.cos (863/2048) ∧ Real.cos (863/2048) ≤ (1825045227/2000000000)) ∧ ((4090262581/10000000000) ≤ Real.sin (863/2048) ∧ Real.sin (863/2048) ≤ (2045131291/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt176 : ((5472684781/10000000000) ≤ Real.cos (2031/2048) ∧ Real.cos (2031/2048) ≤ (2736342391/5000000000)) ∧ ((8369571153/10000000000) ≤ Real.sin (2031/2048) ∧ Real.sin (2031/2048) ≤ (4184785577/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt177 : ((312404617/10000000000) ≤ Real.cos (3153/2048) ∧ Real.cos (3153/2048) ≤ (156202309/5000000000)) ∧ ((78086867/78125000) ≤ Real.sin (3153/2048) ∧ Real.sin (3153/2048) ≤ (9995118977/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt178 : ((-2379988751/5000000000) ≤ Real.cos (4233/2048) ∧ Real.cos (4233/2048) ≤ (-4759977501/10000000000)) ∧ ((4397232487/5000000000) ≤ Real.sin (4233/2048) ∧ Real.sin (4233/2048) ≤ (351778599/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt179 : ((-527399761/625000000) ≤ Real.cos (2637/1024) ∧ Real.cos (2637/1024) ≤ (-337535847/400000000)) ∧ ((670744339/1250000000) ≤ Real.sin (2637/1024) ∧ Real.sin (2637/1024) ≤ (5365954713/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp180 : (1524585/8388608) ≤ (((28:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (131/256) 131 256 (1524585/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((28:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (772281/4194304) :=
  rpow_hi 28 (by norm_num) (65/128) 130 256 (772281/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 27 (by norm_num) (33/64) 132 256 (3066709/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (((27:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3106451/16777216) :=
  rpow_hi 27 (by norm_num) (131/256) 131 256 (3106451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (1504869/8388608) ≤ (((28:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 28 (by norm_num) (33/64) 132 256 (1504869/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((28:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3049175/16777216) :=
  rpow_hi 28 (by norm_num) (131/256) 131 256 (3049175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt186 : ((-4850533659/5000000000) ≤ Real.cos (867/256) ∧ Real.cos (867/256) ≤ (-9701067317/10000000000)) ∧ ((-2426786537/10000000000) ≤ Real.sin (867/256) ∧ Real.sin (867/256) ≤ (-303348317/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp187 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (133/256) 133 256 (11703757/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 132 256 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt189 : ((-9279854037/10000000000) ≤ Real.cos (1413/512) ∧ Real.cos (1413/512) ≤ (-2319963509/2500000000)) ∧ ((1863082731/5000000000) ≤ Real.sin (1413/512) ∧ Real.sin (1413/512) ≤ (3726165463/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp190 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (133/256) 133 256 (9480699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 132 256 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt192 : ((4411112657/5000000000) ≤ Real.cos (251/512) ∧ Real.cos (251/512) ≤ (1764445063/2000000000)) ∧ ((14713521/31250000) ≤ Real.sin (251/512) ∧ Real.sin (251/512) ≤ (4708326721/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp193 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (133/256) 133 256 (4082261/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 132 256 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt195 : ((-2238536619/2500000000) ≤ Real.cos (7379/2048) ∧ Real.cos (7379/2048) ≤ (-358165859/400000000)) ∧ ((-2226166037/5000000000) ≤ Real.sin (7379/2048) ∧ Real.sin (7379/2048) ≤ (-4452332073/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp196 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (133/256) 133 256 (7270813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 132 256 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt198 : ((9906709689/10000000000) ≤ Real.cos (3147/512) ∧ Real.cos (3147/512) ≤ (990670969/1000000000)) ∧ ((-272551143/2000000000) ≤ Real.sin (3147/512) ∧ Real.sin (3147/512) ≤ (-681377857/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp199 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (133/256) 133 256 (6613721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 132 256 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt201 : ((-535674197/1250000000) ≤ Real.cos (1031/512) ∧ Real.cos (1031/512) ≤ (-171415743/400000000)) ∧ ((2258807787/2500000000) ≤ Real.sin (1031/512) ∧ Real.sin (1031/512) ≤ (9035231149/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp202 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (133/256) 133 256 (1526177/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 132 256 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt204 : ((-148383291/200000000) ≤ Real.cos (7939/2048) ∧ Real.cos (7939/2048) ≤ (-7419164549/10000000000)) ∧ ((-6704923369/10000000000) ≤ Real.sin (7939/2048) ∧ Real.sin (7939/2048) ≤ (-838115421/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp205 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (133/256) 133 256 (5695557/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 132 256 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt207 : ((112914283/156250000) ≤ Real.cos (11305/2048) ∧ Real.cos (11305/2048) ≤ (7226514113/10000000000)) ∧ ((-276485063/400000000) ≤ Real.sin (11305/2048) ∧ Real.sin (11305/2048) ≤ (-3456063287/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp208 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (133/256) 133 256 (1339371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 132 256 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt210 : ((950763437/1250000000) ≤ Real.cos (1447/2048) ∧ Real.cos (1447/2048) ≤ (7606107497/10000000000)) ∧ ((1623020501/2500000000) ≤ Real.sin (1447/2048) ∧ Real.sin (1447/2048) ≤ (1298416401/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp211 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (133/256) 133 256 (5072107/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 132 256 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt213 : ((-4487235343/10000000000) ≤ Real.cos (2085/1024) ∧ Real.cos (2085/1024) ≤ (-2243617671/5000000000)) ∧ ((8936706271/10000000000) ≤ Real.sin (2085/1024) ∧ Real.sin (2085/1024) ≤ (279272071/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp214 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (133/256) 133 256 (2413535/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 132 256 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt216 : ((-9941296761/10000000000) ≤ Real.cos (13/4) ∧ Real.cos (13/4) ≤ (-248532419/250000000)) ∧ ((-540975673/5000000000) ≤ Real.sin (13/4) ∧ Real.sin (13/4) ≤ (-216390269/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp217 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (133/256) 133 256 (576715/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 132 256 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt219 : ((-677691429/2000000000) ≤ Real.cos (8943/2048) ∧ Real.cos (8943/2048) ≤ (-423557143/1250000000)) ∧ ((-9408419537/10000000000) ≤ Real.sin (8943/2048) ∧ Real.sin (8943/2048) ≤ (-588026221/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp220 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (133/256) 133 256 (4425795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 132 256 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt222 : ((3174973443/5000000000) ≤ Real.cos (2765/512) ∧ Real.cos (2765/512) ≤ (6349946887/10000000000)) ∧ ((-3862582509/5000000000) ≤ Real.sin (2765/512) ∧ Real.sin (2765/512) ≤ (-7725165017/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp223 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (133/256) 133 256 (2129317/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 132 256 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt225 : ((9968343999/10000000000) ≤ Real.cos (163/2048) ∧ Real.cos (163/2048) ≤ (1246043/1250000)) ∧ ((198764607/2500000000) ≤ Real.sin (163/2048) ∧ Real.sin (163/2048) ≤ (795058429/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp226 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (133/256) 133 256 (4108691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 132 256 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt228 : ((5570387673/10000000000) ≤ Real.cos (2007/2048) ∧ Real.cos (2007/2048) ≤ (2785193837/5000000000)) ∧ ((8304864909/10000000000) ≤ Real.sin (2007/2048) ∧ Real.sin (2007/2048) ≤ (830486491/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp229 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (133/256) 133 256 (3973211/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 132 256 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt231 : ((-504272639/2000000000) ≤ Real.cos (3739/2048) ∧ Real.cos (3739/2048) ≤ (-1260681597/5000000000)) ∧ ((9676917259/10000000000) ≤ Real.sin (3739/2048) ∧ Real.sin (3739/2048) ≤ (483845863/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp232 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (133/256) 133 256 (962505/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp233 : (((17:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1946435/8388608) :=
  rpow_hi 17 (by norm_num) (33/64) 132 256 (1946435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt234 : ((-2171352089/2500000000) ≤ Real.cos (1343/512) ∧ Real.cos (1343/512) ≤ (-1737081671/2000000000)) ∧ ((1239044029/2500000000) ≤ Real.sin (1343/512) ∧ Real.sin (1343/512) ≤ (4956176117/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp235 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (133/256) 133 256 (934343/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp236 : (((18:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3779813/16777216) :=
  rpow_hi 18 (by norm_num) (33/64) 132 256 (3779813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt237 : ((-194463273/200000000) ≤ Real.cos (6917/2048) ∧ Real.cos (6917/2048) ≤ (-9723163649/10000000000)) ∧ ((-2336683257/10000000000) ≤ Real.sin (6917/2048) ∧ Real.sin (6917/2048) ≤ (-292085407/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp238 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (133/256) 133 256 (3633851/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp239 : (((19:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3675893/16777216) :=
  rpow_hi 19 (by norm_num) (33/64) 132 256 (3675893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt240 : ((-1450811591/2500000000) ≤ Real.cos (8383/2048) ∧ Real.cos (8383/2048) ≤ (-5803246363/10000000000)) ∧ ((-254495387/312500000) ≤ Real.sin (8383/2048) ∧ Real.sin (8383/2048) ≤ (-8143852383/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp241 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (133/256) 133 256 (3538293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp242 : (((20:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3579947/16777216) :=
  rpow_hi 20 (by norm_num) (33/64) 132 256 (3579947/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt243 : ((122995941/2000000000) ≤ Real.cos (9777/2048) ∧ Real.cos (9777/2048) ≤ (307489853/5000000000)) ∧ ((-1996214417/2000000000) ≤ Real.sin (9777/2048) ∧ Real.sin (9777/2048) ≤ (-2495268021/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp244 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (133/256) 133 256 (862433/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp245 : (((21:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (54547/262144) :=
  rpow_hi 21 (by norm_num) (33/64) 132 256 (54547/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt246 : ((6521845059/10000000000) ≤ Real.cos (5553/1024) ∧ Real.cos (5553/1024) ≤ (326092253/500000000)) ∧ ((-7580602683/10000000000) ≤ Real.sin (5553/1024) ∧ Real.sin (5553/1024) ≤ (-3790301341/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp247 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (133/256) 133 256 (841839/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp248 : (((22:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1704133/8388608) :=
  rpow_hi 22 (by norm_num) (33/64) 132 256 (1704133/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt249 : ((4856432379/5000000000) ≤ Real.cos (1547/256) ∧ Real.cos (1547/256) ≤ (9712864759/10000000000)) ∧ ((-2379129711/10000000000) ≤ Real.sin (1547/256) ∧ Real.sin (1547/256) ≤ (-237912971/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp250 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (133/256) 133 256 (3290481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp251 : (((23:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (832759/4194304) :=
  rpow_hi 23 (by norm_num) (33/64) 132 256 (832759/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt252 : ((93816141/100000000) ≤ Real.cos (181/512) ∧ Real.cos (181/512) ≤ (9381614101/10000000000)) ∧ ((1730990819/5000000000) ≤ Real.sin (181/512) ∧ Real.sin (181/512) ≤ (3461981639/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp253 : (804631/4194304) ≤ (((24:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (133/256) 133 256 (804631/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp254 : (((24:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3258733/16777216) :=
  rpow_hi 24 (by norm_num) (33/64) 132 256 (3258733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt255 : ((188609059/312500000) ≤ Real.cos (945/1024) ∧ Real.cos (945/1024) ≤ (6035489889/10000000000)) ∧ ((797325917/1000000000) ≤ Real.sin (945/1024) ∧ Real.sin (945/1024) ≤ (7973259171/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp256 : (3150983/16777216) ≤ (((25:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (133/256) 133 256 (3150983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp257 : (((25:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1595429/8388608) :=
  rpow_hi 25 (by norm_num) (33/64) 132 256 (1595429/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt258 : ((1004119777/10000000000) ≤ Real.cos (3011/2048) ∧ Real.cos (3011/2048) ≤ (502059889/5000000000)) ∧ ((9716269/9765625) ≤ Real.sin (3011/2048) ∧ Real.sin (3011/2048) ≤ (9949459457/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp259 : (3087427/16777216) ≤ (((26:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (133/256) 133 256 (3087427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp260 : (((26:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (48859/262144) :=
  rpow_hi 26 (by norm_num) (33/64) 132 256 (48859/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt261 : ((-516295577/1250000000) ≤ Real.cos (4089/2048) ∧ Real.cos (4089/2048) ≤ (-826072923/2000000000)) ∧ ((1821428979/2000000000) ≤ Real.sin (4089/2048) ∧ Real.sin (4089/2048) ≤ (142299139/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp262 : (378435/2097152) ≤ (((27:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (133/256) 133 256 (378435/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp263 : (((27:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1533357/8388608) :=
  rpow_hi 27 (by norm_num) (33/64) 132 256 (1533357/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt264 : ((-1004344099/1250000000) ≤ Real.cos (641/256) ∧ Real.cos (641/256) ≤ (-8034752791/10000000000)) ∧ ((1488345297/2500000000) ≤ Real.sin (641/256) ∧ Real.sin (641/256) ≤ (5953381189/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp265 : (46419/262144) ≤ (((28:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (133/256) 133 256 (46419/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp266 : (((28:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3009743/16777216) :=
  rpow_hi 28 (by norm_num) (33/64) 132 256 (3009743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt267 : ((-1978009371/2000000000) ≤ Real.cos (3065/1024) ∧ Real.cos (3065/1024) ≤ (-4945023427/5000000000)) ∧ ((1478841849/10000000000) ≤ Real.sin (3065/1024) ∧ Real.sin (3065/1024) ≤ (29576837/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp268 : (2917145/16777216) ≤ (((29:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (133/256) 133 256 (2917145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp269 : (((29:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1477887/8388608) :=
  rpow_hi 29 (by norm_num) (33/64) 132 256 (1477887/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt270 : ((-947741391/1000000000) ≤ Real.cos (7099/2048) ∧ Real.cos (7099/2048) ≤ (-9477413909/10000000000)) ∧ ((-638079167/2000000000) ≤ Real.sin (7099/2048) ∧ Real.sin (7099/2048) ≤ (-1595197917/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp271 : (358277/2097152) ≤ (((30:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (133/256) 133 256 (358277/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp272 : (((30:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2904555/16777216) :=
  rpow_hi 30 (by norm_num) (33/64) 132 256 (2904555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt273 : ((-354669801/500000000) ≤ Real.cos (2009/512) ∧ Real.cos (2009/512) ≤ (-7093396019/10000000000)) ∧ ((-1762167219/2500000000) ≤ Real.sin (2009/512) ∧ Real.sin (2009/512) ≤ (-56389351/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp274 : (1408901/8388608) ≤ (((31:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (133/256) 133 256 (1408901/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp275 : (((31:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (713965/4194304) :=
  rpow_hi 31 (by norm_num) (33/64) 132 256 (713965/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp276 : (2771705/16777216) ≤ (((32:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 32 (by norm_num) (133/256) 133 256 (2771705/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp277 : (((32:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2809489/16777216) :=
  rpow_hi 32 (by norm_num) (33/64) 132 256 (2809489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp278 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 134 256 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp279 : (((2:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5851881/8388608) :=
  rpow_hi 2 (by norm_num) (133/256) 133 256 (5851881/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp280 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 134 256 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp281 : (((3:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (18517/32768) :=
  rpow_hi 3 (by norm_num) (133/256) 133 256 (18517/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp282 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 134 256 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp283 : (((4:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (8164527/16777216) :=
  rpow_hi 4 (by norm_num) (133/256) 133 256 (8164527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp284 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 134 256 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp285 : (((5:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3635409/8388608) :=
  rpow_hi 5 (by norm_num) (133/256) 133 256 (3635409/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp286 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 134 256 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp287 : (((6:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3306863/8388608) :=
  rpow_hi 6 (by norm_num) (133/256) 133 256 (3306863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp288 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 134 256 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp289 : (((7:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (6104713/16777216) :=
  rpow_hi 7 (by norm_num) (133/256) 133 256 (6104713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp290 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 134 256 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp291 : (((8:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (2847781/8388608) :=
  rpow_hi 8 (by norm_num) (133/256) 133 256 (2847781/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp292 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 134 256 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp293 : (((9:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5357489/16777216) :=
  rpow_hi 9 (by norm_num) (133/256) 133 256 (5357489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp294 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 134 256 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp295 : (((10:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (317007/1048576) :=
  rpow_hi 10 (by norm_num) (133/256) 133 256 (317007/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp296 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 134 256 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp297 : (((11:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4827075/16777216) :=
  rpow_hi 11 (by norm_num) (133/256) 133 256 (4827075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp298 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 134 256 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp299 : (((12:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4613725/16777216) :=
  rpow_hi 12 (by norm_num) (133/256) 133 256 (4613725/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp300 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 134 256 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp301 : (((13:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (553225/2097152) :=
  rpow_hi 13 (by norm_num) (133/256) 133 256 (553225/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp302 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 134 256 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp303 : (((14:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4258639/16777216) :=
  rpow_hi 14 (by norm_num) (133/256) 133 256 (4258639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp304 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (67/128) 134 256 (4065457/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp305 : (((15:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (513587/2097152) :=
  rpow_hi 15 (by norm_num) (133/256) 133 256 (513587/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp306 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (67/128) 134 256 (982603/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp307 : (((16:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (124163/524288) :=
  rpow_hi 16 (by norm_num) (133/256) 133 256 (124163/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp308 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (67/128) 134 256 (3807645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp309 : (((17:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3850025/16777216) :=
  rpow_hi 17 (by norm_num) (133/256) 133 256 (3850025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp310 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (67/128) 134 256 (923853/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp311 : (((18:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3737377/16777216) :=
  rpow_hi 18 (by norm_num) (133/256) 133 256 (3737377/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp312 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (67/128) 134 256 (3592295/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp313 : (((19:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (56779/262144) :=
  rpow_hi 19 (by norm_num) (133/256) 133 256 (56779/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp314 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (67/128) 134 256 (3497129/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp315 : (((20:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (1769149/8388608) :=
  rpow_hi 20 (by norm_num) (133/256) 133 256 (1769149/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp316 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (67/128) 134 256 (852237/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp317 : (((21:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3449737/16777216) :=
  rpow_hi 21 (by norm_num) (133/256) 133 256 (3449737/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp318 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (67/128) 134 256 (1663471/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp319 : (((22:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3367361/16777216) :=
  rpow_hi 22 (by norm_num) (133/256) 133 256 (3367361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp320 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (67/128) 134 256 (3250425/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp321 : (((23:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (1645243/8388608) :=
  rpow_hi 23 (by norm_num) (133/256) 133 256 (1645243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp322 : (3178815/16777216) ≤ (((24:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (67/128) 134 256 (3178815/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp323 : (((24:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3218529/16777216) :=
  rpow_hi 24 (by norm_num) (133/256) 133 256 (3218529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp324 : (3111611/16777216) ≤ (((25:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (67/128) 134 256 (3111611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp325 : (((25:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (787747/4194304) :=
  rpow_hi 25 (by norm_num) (133/256) 133 256 (787747/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp326 : (1524191/8388608) ≤ (((26:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (67/128) 134 256 (1524191/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp327 : (((26:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (385929/2097152) :=
  rpow_hi 26 (by norm_num) (133/256) 133 256 (385929/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp328 : (2988753/16777216) ≤ (((27:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 27 (by norm_num) (67/128) 134 256 (2988753/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp329 : (((27:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3027485/16777216) :=
  rpow_hi 27 (by norm_num) (133/256) 133 256 (3027485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp330 : (2932397/16777216) ≤ (((28:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 28 (by norm_num) (67/128) 134 256 (2932397/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp331 : (((28:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (2970821/16777216) :=
  rpow_hi 28 (by norm_num) (133/256) 133 256 (2970821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp332 : (1439513/8388608) ≤ (((29:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 29 (by norm_num) (67/128) 134 256 (1439513/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp333 : (((29:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (1458575/8388608) :=
  rpow_hi 29 (by norm_num) (133/256) 133 256 (1458575/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt334 : ((-2423178997/2500000000) ≤ Real.cos (6943/2048) ∧ Real.cos (6943/2048) ≤ (-9692715987/10000000000)) ∧ ((-1229965121/5000000000) ≤ Real.sin (6943/2048) ∧ Real.sin (6943/2048) ≤ (-2459930241/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt335 : ((-929973367/1000000000) ≤ Real.cos (5663/2048) ∧ Real.cos (5663/2048) ≤ (-9299733669/10000000000)) ∧ ((919067247/2500000000) ≤ Real.sin (5663/2048) ∧ Real.sin (5663/2048) ≤ (3676268989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt336 : ((8789833607/10000000000) ≤ Real.cos (509/1024) ∧ Real.cos (509/1024) ≤ (1098729201/1250000000)) ∧ ((4768524421/10000000000) ≤ Real.sin (509/1024) ∧ Real.sin (509/1024) ≤ (2384262211/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt337 : ((-139360777/156250000) ≤ Real.cos (7395/2048) ∧ Real.cos (7395/2048) ≤ (-8919089727/10000000000)) ∧ ((-2261074879/5000000000) ≤ Real.sin (7395/2048) ∧ Real.sin (7395/2048) ≤ (-4522149757/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt338 : ((9918304247/10000000000) ≤ Real.cos (6303/1024) ∧ Real.cos (6303/1024) ≤ (1239788031/1250000000)) ∧ ((-1275633511/10000000000) ≤ Real.sin (6303/1024) ∧ Real.sin (6303/1024) ≤ (-127563351/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt339 : ((-437342251/1000000000) ≤ Real.cos (259/128) ∧ Real.cos (259/128) ≤ (-4373422509/10000000000)) ∧ ((8992951437/10000000000) ≤ Real.sin (259/128) ∧ Real.sin (259/128) ≤ (4496475719/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt340 : ((-1837506017/2500000000) ≤ Real.cos (995/256) ∧ Real.cos (995/256) ≤ (-7350024067/10000000000)) ∧ ((-6780644971/10000000000) ≤ Real.sin (995/256) ∧ Real.sin (995/256) ≤ (-678064497/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt341 : ((7300347097/10000000000) ≤ Real.cos (11327/2048) ∧ Real.cos (11327/2048) ≤ (3650173549/5000000000)) ∧ ((-6834100691/10000000000) ≤ Real.sin (11327/2048) ∧ Real.sin (11327/2048) ≤ (-683410069/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt342 : ((1506544051/2000000000) ≤ Real.cos (735/1024) ∧ Real.cos (735/1024) ≤ (58849377/78125000)) ∧ ((1644272741/2500000000) ≤ Real.sin (735/1024) ∧ Real.sin (735/1024) ≤ (1315418193/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt343 : ((-2295825931/5000000000) ≤ Real.cos (2097/1024) ∧ Real.cos (2097/1024) ≤ (-4591651861/10000000000)) ∧ ((8883509057/10000000000) ≤ Real.sin (2097/1024) ∧ Real.sin (2097/1024) ≤ (4441754529/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt344 : ((-9927349/10000000) ≤ Real.cos (6681/2048) ∧ Real.cos (6681/2048) ≤ (-9927348999/10000000000)) ∧ ((-601610721/5000000000) ≤ Real.sin (6681/2048) ∧ Real.sin (6681/2048) ≤ (-1203221441/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt345 : ((-3268744471/10000000000) ≤ Real.cos (8969/2048) ∧ Real.cos (8969/2048) ≤ (-326874447/1000000000)) ∧ ((-2362669433/2500000000) ≤ Real.sin (8969/2048) ∧ Real.sin (8969/2048) ≤ (-9450677731/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt346 : ((1612809387/2500000000) ≤ Real.cos (11087/2048) ∧ Real.cos (11087/2048) ≤ (6451237549/10000000000)) ∧ ((-1910195247/2500000000) ≤ Real.sin (11087/2048) ∧ Real.sin (11087/2048) ≤ (-7640780987/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt347 : ((9956542771/10000000000) ≤ Real.cos (191/2048) ∧ Real.cos (191/2048) ≤ (2489135693/2500000000)) ∧ ((93126583/1000000000) ≤ Real.sin (191/2048) ∧ Real.sin (191/2048) ≤ (931265831/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt348 : ((2728163767/5000000000) ≤ Real.cos (2035/2048) ∧ Real.cos (2035/2048) ≤ (1091265507/2000000000)) ∧ ((419012201/500000000) ≤ Real.sin (2035/2048) ∧ Real.sin (2035/2048) ≤ (8380244021/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt349 : ((-2658132501/10000000000) ≤ Real.cos (471/256) ∧ Real.cos (471/256) ≤ (-1063253/4000000)) ∧ ((2410061353/2500000000) ≤ Real.sin (471/256) ∧ Real.sin (471/256) ≤ (9640245413/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt350 : ((-8757074169/10000000000) ≤ Real.cos (2701/1024) ∧ Real.cos (2701/1024) ≤ (-1094634271/1250000000)) ∧ ((2414210637/5000000000) ≤ Real.sin (2701/1024) ∧ Real.sin (2701/1024) ≤ (193136851/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt351 : ((-1210986619/1250000000) ≤ Real.cos (6947/2048) ∧ Real.cos (6947/2048) ≤ (-9687892951/10000000000)) ∧ ((-154928539/625000000) ≤ Real.sin (6947/2048) ∧ Real.sin (6947/2048) ≤ (-2478856623/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt352 : ((-1420833327/2500000000) ≤ Real.cos (8413/2048) ∧ Real.cos (8413/2048) ≤ (-5683333307/10000000000)) ∧ ((-822798411/1000000000) ≤ Real.sin (8413/2048) ∧ Real.sin (8413/2048) ≤ (-8227984109/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt353 : ((95139451/1250000000) ≤ Real.cos (9807/2048) ∧ Real.cos (9807/2048) ≤ (761115609/10000000000)) ∧ ((-4985496541/5000000000) ≤ Real.sin (9807/2048) ∧ Real.sin (9807/2048) ≤ (-9970993081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt354 : ((6635838999/10000000000) ≤ Real.cos (11137/2048) ∧ Real.cos (11137/2048) ≤ (6635839/10000000)) ∧ ((-74810187/100000000) ≤ Real.sin (11137/2048) ∧ Real.sin (11137/2048) ≤ (-7481018699/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt355 : ((1949552583/2000000000) ≤ Real.cos (12407/2048) ∧ Real.cos (12407/2048) ≤ (2436940729/2500000000)) ∧ ((-3570947/16000000) ≤ Real.sin (12407/2048) ∧ Real.sin (12407/2048) ≤ (-1115920937/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt356 : ((1865275529/2000000000) ≤ Real.cos (189/512) ∧ Real.cos (189/512) ≤ (4663188823/5000000000)) ∧ ((3608140797/10000000000) ≤ Real.sin (189/512) ∧ Real.sin (189/512) ≤ (1804070399/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt357 : ((-2328505777/2500000000) ≤ Real.cos (5671/2048) ∧ Real.cos (5671/2048) ≤ (-9314023107/10000000000)) ∧ ((909978487/2500000000) ≤ Real.sin (5671/2048) ∧ Real.sin (5671/2048) ≤ (3639913949/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt358 : ((876879337/1000000000) ≤ Real.cos (1027/2048) ∧ Real.cos (1027/2048) ≤ (8768793371/10000000000)) ∧ ((4807105451/10000000000) ≤ Real.sin (1027/2048) ∧ Real.sin (1027/2048) ≤ (1201776363/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt359 : ((-8894672303/10000000000) ≤ Real.cos (3703/1024) ∧ Real.cos (3703/1024) ≤ (-4447336151/5000000000)) ∧ ((-2284994783/5000000000) ≤ Real.sin (3703/1024) ∧ Real.sin (3703/1024) ≤ (-913997913/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt360 : ((9925608361/10000000000) ≤ Real.cos (6309/1024) ∧ Real.cos (6309/1024) ≤ (4962804181/5000000000)) ∧ ((-608748441/5000000000) ≤ Real.sin (6309/1024) ∧ Real.sin (6309/1024) ≤ (-1217496881/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt361 : ((-4430418183/10000000000) ≤ Real.cos (4157/2048) ∧ Real.cos (4157/2048) ≤ (-2215209091/5000000000)) ∧ ((4482504733/5000000000) ≤ Real.sin (4157/2048) ∧ Real.sin (4157/2048) ≤ (8965009467/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt362 : ((-7303500631/10000000000) ≤ Real.cos (3987/1024) ∧ Real.cos (3987/1024) ≤ (-730350063/1000000000)) ∧ ((-1366146091/2000000000) ≤ Real.sin (3987/1024) ∧ Real.sin (3987/1024) ≤ (-3415365227/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt363 : ((7350205289/10000000000) ≤ Real.cos (5671/1024) ∧ Real.cos (5671/1024) ≤ (735020529/1000000000)) ∧ ((-3390224263/5000000000) ≤ Real.sin (5671/1024) ∧ Real.sin (5671/1024) ≤ (-271217941/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt364 : ((59848859/80000000) ≤ Real.cos (743/1024) ∧ Real.cos (743/1024) ≤ (467569211/625000000)) ∧ ((3317869513/5000000000) ≤ Real.sin (743/1024) ∧ Real.sin (743/1024) ≤ (6635739027/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt365 : ((-9917019427/10000000000) ≤ Real.cos (3349/1024) ∧ Real.cos (3349/1024) ≤ (-4958509713/5000000000)) ∧ ((-257116759/2000000000) ≤ Real.sin (3349/1024) ∧ Real.sin (3349/1024) ≤ (-642791897/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt366 : ((-3190184751/10000000000) ≤ Real.cos (4493/1024) ∧ Real.cos (4493/1024) ≤ (-12760739/40000000)) ∧ ((-1895496993/2000000000) ≤ Real.sin (4493/1024) ∧ Real.sin (4493/1024) ≤ (-2369371241/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt367 : ((1303628563/2000000000) ≤ Real.cos (11105/2048) ∧ Real.cos (11105/2048) ≤ (203691963/312500000)) ∧ ((-3791893137/5000000000) ≤ Real.sin (11105/2048) ∧ Real.sin (11105/2048) ≤ (-7583786273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt368 : ((1989594673/2000000000) ≤ Real.cos (209/2048) ∧ Real.cos (209/2048) ≤ (4973986683/5000000000)) ∧ ((1018737411/10000000000) ≤ Real.sin (209/2048) ∧ Real.sin (209/2048) ≤ (254684353/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt369 : ((1344586859/2500000000) ≤ Real.cos (1027/1024) ∧ Real.cos (1027/1024) ≤ (5378347437/10000000000)) ∧ ((4215251441/5000000000) ≤ Real.sin (1027/1024) ∧ Real.sin (1027/1024) ≤ (8430502883/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt370 : ((-1373726349/5000000000) ≤ Real.cos (3787/2048) ∧ Real.cos (3787/2048) ≤ (-2747452697/10000000000)) ∧ ((150237039/156250000) ≤ Real.sin (3787/2048) ∧ Real.sin (3787/2048) ≤ (9615170497/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt371 : ((-2200372899/2500000000) ≤ Real.cos (5421/2048) ∧ Real.cos (5421/2048) ≤ (-1760298319/2000000000)) ∧ ((949394453/2000000000) ≤ Real.sin (5421/2048) ∧ Real.sin (5421/2048) ≤ (2373486133/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt372 : ((-9663223801/10000000000) ≤ Real.cos (6967/2048) ∧ Real.cos (6967/2048) ≤ (-48316119/50000000)) ∧ ((-10293381/40000000) ≤ Real.sin (6967/2048) ∧ Real.sin (6967/2048) ≤ (-2573345249/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt373 : ((-2801356089/5000000000) ≤ Real.cos (8433/2048) ∧ Real.cos (8433/2048) ≤ (-5602712177/10000000000)) ∧ ((-258846631/312500000) ≤ Real.sin (8433/2048) ∧ Real.sin (8433/2048) ≤ (-8283092191/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt374 : ((107914429/1250000000) ≤ Real.cos (2457/512) ∧ Real.cos (2457/512) ≤ (863315433/10000000000)) ∧ ((-9962664627/10000000000) ≤ Real.sin (2457/512) ∧ Real.sin (2457/512) ≤ (-4981332313/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt375 : ((9771174903/10000000000) ≤ Real.cos (12429/2048) ∧ Real.cos (12429/2048) ≤ (1221396863/1250000000)) ∧ ((-1063501411/5000000000) ≤ Real.sin (12429/2048) ∧ Real.sin (12429/2048) ≤ (-2127002821/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt376 : ((464444523/500000000) ≤ Real.cos (777/2048) ∧ Real.cos (777/2048) ≤ (9288890461/10000000000)) ∧ ((92589531/250000000) ≤ Real.sin (777/2048) ∧ Real.sin (777/2048) ≤ (3703581241/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (114391/8192) ≤ t) (h4 : t ≤ (57209/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114391/8192) ≤ t ∧ t ≤ (57209/4096) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (39644899565663085237/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19827128526352376153/2048000000000000000) := imul_nn (39644899565663085237/4096000000000000000) (19827128526352376153/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (445087/131072) (445409/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6957/2048) (161/131072) (by norm_num) hx2
  have hc2r : (-1209847081/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9672563489/10000000000) := cos_encl2 _ (6957/2048) (isub (-1209847081/1250000000) (-9672563489/10000000000) (imul_py (-9675673719/10000000000) (-4837833209/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-3102929/10000000000) (3102929/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-634503999/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2514244199/10000000000) := sin_encl2 _ (6957/2048) (iadd (-634503999/2500000000) (-2514244199/10000000000) (imul_py (-2526131051/10000000000) (-315766143/1250000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-2376989/2000000000) (2376989/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1209847081/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9672563489/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-634503999/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2514244199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1697140847/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-211433083/312500000) := imul_px (-1697140847/2500000000) (-211433083/312500000) hp2 hc2 (by norm_num)
  have hi2 : (-890065093/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-109917997/625000000) := imul_px (-890065093/5000000000) (-109917997/625000000) hp2 hs2 (by norm_num)
  have hS2 : (802859153/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (101066917/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-890065093/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-109917997/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (62835679156463579299/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62850510422464763791/4096000000000000000) := imul_nn (62835679156463579299/4096000000000000000) (62850510422464763791/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2909137/1048576) (2913327/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2843/1024) (2095/1048576) (by norm_num) hx3
  have hc3r : (-9347568443/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9333278063/10000000000) := cos_encl2 _ (2843/1024) (isub (-9347568443/10000000000) (-9333278063/10000000000) (imul_py (-373617303/400000000) (-9340413931/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-1783967/2500000000) (1783967/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3552930161/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3590260683/10000000000) := sin_encl2 _ (2843/1024) (iadd (3552930161/10000000000) (3590260683/10000000000) (imul_nn (3571591857/10000000000) (3571598987/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-291589/156250000) (291589/156250000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9347568443/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9333278063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3552930161/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3590260683/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5327787451/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5296859447/10000000000) := imul_px (-5327787451/10000000000) (-5296859447/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2016373193/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1023161581/5000000000) := imul_nn (2016373193/10000000000) (1023161581/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2116350839/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-2062718103/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (236243007/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (28763521/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (79289799131379362289/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3965425705267935151/204800000000000000) := imul_nn (79289799131379362289/4096000000000000000) (3965425705267935151/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (266497/524288) (269055/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (523/1024) (1279/524288) (by norm_num) hx4
  have hc4r : (4355934323/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (218393609/250000000) := cos_encl2 _ (523/1024) (isub (4355934323/5000000000) (218393609/250000000) (imul_nn (8723793523/10000000000) (8723819483/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-11924877/10000000000) (11924877/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4866952229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2454765137/5000000000) := sin_encl2 _ (523/1024) (iadd (4866952229/10000000000) (2454765137/5000000000) (imul_nn (2444116989/5000000000) (195529941/400000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-21281749/10000000000) (21281749/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4355934323/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (218393609/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4866952229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2454765137/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4262594371/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4297487783/10000000000) := imul_nn (4262594371/10000000000) (4297487783/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1190665517/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (37737637/156250000) := imul_nn (1190665517/5000000000) (37737637/156250000) hp4 hs4 (by norm_num)
  have hS4 : (536560883/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (27934621/125000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2617574041/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1351421989/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (184105212241142406297/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9207433353249334291/409600000000000000) := imul_nn (184105212241142406297/8192000000000000000) (9207433353249334291/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3800273/1048576) (3805999/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1857/512) (2863/1048576) (by norm_num) hx5
  have hc5r : (-8857806287/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-220807437/250000000) := cos_encl2 _ (1857/512) (isub (-8857806287/10000000000) (-220807437/250000000) (imul_py (-8845068369/10000000000) (-4422517699/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-6368959/5000000000) (6368959/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2344711299/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-928220919/2000000000) := sin_encl2 _ (1857/512) (iadd (-2344711299/5000000000) (-928220919/2000000000) (imul_py (-1166318073/2500000000) (-4665254901/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-12075153/5000000000) (12075153/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8857806287/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-220807437/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2344711299/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-928220919/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-777463993/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-481478783/1250000000) := imul_px (-777463993/2000000000) (-481478783/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-1028995527/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-506005011/2500000000) := imul_px (-1028995527/5000000000) (-506005011/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-1741076433/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-202132573/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (559582987/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (339411967/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (204961157444359598311/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20500953495023742901/819200000000000000) := imul_nn (204961157444359598311/8192000000000000000) (20500953495023742901/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6469375/1048576) (6476033/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6321/1024) (3329/1048576) (by norm_num) hx6
  have hc6r : (9935648203/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (49713449/50000000) := cos_encl2 _ (6321/1024) (isub (9935648203/10000000000) (49713449/50000000) (imul_nn (2484785989/2500000000) (9939194047/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-3495753/10000000000) (3495753/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-283163749/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1069539899/10000000000) := sin_encl2 _ (6321/1024) (iadd (-283163749/2500000000) (-1069539899/10000000000) (imul_py (-1101100223/10000000000) (-68818417/625000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-31554773/10000000000) (31554773/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9935648203/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (49713449/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-283163749/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1069539899/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1972113129/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1987373323/5000000000) := imul_nn (1972113129/5000000000) (1987373323/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-113199163/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-424583003/10000000000) := imul_px (-113199163/2500000000) (-424583003/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (88125993/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1178843031/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21357267/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (254240931/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (222594607860479468189/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27830893429339093659/1024000000000000000) := imul_nn (222594607860479468189/8192000000000000000) (27830893429339093659/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (534535/262144) (536313/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4183/2048) (889/262144) (by norm_num) hx7
  have hc7r : (-4574081243/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4513636027/10000000000) := cos_encl2 _ (4183/2048) (isub (-4574081243/10000000000) (-4513636027/10000000000) (imul_py (-45438717/100000000) (-454384557/1000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-30209543/10000000000) (30209543/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (889258229/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115431559/1250000000) := sin_encl2 _ (4183/2048) (iadd (889258229/1000000000) (1115431559/1250000000) (imul_nn (1113498971/1250000000) (4454021497/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-7704739/5000000000) (7704739/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4574081243/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4513636027/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (889258229/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1115431559/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-211232889/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-827451799/5000000000) := imul_px (-211232889/1250000000) (-827451799/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1630211911/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1648354321/5000000000) := imul_nn (1630211911/5000000000) (1648354321/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (513286713/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (686311/9765625) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3367210157/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3550949573/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (237869397394191164291/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118962771158012710943/4096000000000000000) := imul_nn (237869397394191164291/8192000000000000000) (118962771158012710943/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2046845/524288) (2050691/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8003/2048) (1923/524288) (by norm_num) hx8
  have hc8r : (-3615739109/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7180568213/10000000000) := cos_encl2 _ (8003/2048) (isub (-3615739109/5000000000) (-7180568213/10000000000) (imul_py (-1801511863/2500000000) (-7205998979/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-12715383/5000000000) (12715383/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3479945737/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6906983699/10000000000) := sin_encl2 _ (8003/2048) (iadd (-3479945737/5000000000) (-6906983699/10000000000) (imul_py (-3466730453/5000000000) (-6933414267/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-3303821/1250000000) (3303821/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3615739109/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7180568213/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3479945737/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6906983699/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-4990329/20000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2457552819/10000000000) := imul_px (-4990329/20000000) (-2457552819/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2401455637/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-295489799/1250000000) := imul_px (-2401455637/10000000000) (-295489799/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-1981877787/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-350954071/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (24143863/250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1187031181/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (62835679156490118011/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125701020844878783199/4096000000000000000) := imul_nn (62835679156490118011/2048000000000000000) (125701020844878783199/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2909013/524288) (2912939/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11371/2048) (1963/524288) (by norm_num) hx9
  have hc9r : (7420430591/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3735236019/5000000000) := cos_encl2 _ (11371/2048) (isub (7420430591/10000000000) (3735236019/5000000000) (imul_nn (372271261/500000000) (7445477409/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-24994629/10000000000) (24994629/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6703568987/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-415485537/625000000) := sin_encl2 _ (11371/2048) (iadd (-6703568987/10000000000) (-415485537/625000000) (imul_py (-3337846093/5000000000) (-6675645393/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-27876801/10000000000) (27876801/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7420430591/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3735236019/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6703568987/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-415485537/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2389998499/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2426858709/10000000000) := imul_nn (2389998499/10000000000) (2426858709/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-435544493/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2141136793/10000000000) := imul_px (-435544493/2000000000) (-2141136793/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (51015089/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (336044177/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-242393589/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-238526403/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (26339501137257484601/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65864295292573704021/2048000000000000000) := imul_nn (26339501137257484601/819200000000000000) (65864295292573704021/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (772571/1048576) (780837/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1517/2048) (4133/1048576) (by norm_num) hx10
  have hc10r : (7353155221/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1851602301/2500000000) := cos_encl2 _ (1517/2048) (isub (7353155221/10000000000) (1851602301/2500000000) (imul_nn (7379753549/10000000000) (1844952719/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-3324791/1250000000) (3324791/1250000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3359536867/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1355460347/2000000000) := sin_encl2 _ (1517/2048) (iadd (3359536867/5000000000) (1355460347/2000000000) (imul_nn (1687040381/2500000000) (1349642789/2000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-2908779/1000000000) (2908779/1000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7353155221/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1851602301/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3359536867/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1355460347/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1121549699/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2279760259/10000000000) := imul_nn (1121549699/5000000000) (2279760259/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (2049671167/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1043057623/5000000000) := imul_nn (2049671167/10000000000) (1043057623/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (265122011/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2951848613/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (418851611/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (566004817/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (137148819075285636347/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137181190661573036967/4096000000000000000) := imul_nn (137148819075285636347/4096000000000000000) (137181190661573036967/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2168107/1048576) (2176725/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4243/2048) (4309/1048576) (by norm_num) hx11
  have hc11r : (-4838906193/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1191694469/2500000000) := cos_encl2 _ (4243/2048) (isub (-4838906193/10000000000) (-1191694469/2500000000) (imul_py (-600357789/1250000000) (-4802821757/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-36043881/10000000000) (36043881/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8751307291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (175817099/200000000) := sin_encl2 _ (4243/2048) (iadd (8751307291/10000000000) (175817099/200000000) (imul_nn (877104409/1000000000) (8771118151/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-19736799/10000000000) (19736799/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4838906193/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1191694469/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8751307291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (175817099/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1418558557/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1384384089/10000000000) := imul_px (-1418558557/10000000000) (-1384384089/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (31769811/125000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1288549727/5000000000) := imul_nn (31769811/125000000) (1288549727/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1232661553/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (391866131/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1689644051/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (115909659/312500000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (284250956575791923633/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142159024527772779637/4096000000000000000) := imul_nn (284250956575791923633/8192000000000000000) (142159024527772779637/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3441813/1048576) (3450731/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6731/2048) (4459/1048576) (by norm_num) hx12
  have hc12r : (-9901163603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9888782851/10000000000) := cos_encl2 _ (6731/2048) (isub (-9901163603/10000000000) (-9888782851/10000000000) (imul_py (-9895017961/10000000000) (-9894928493/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-3072821/5000000000) (3072821/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1487283623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1403114737/10000000000) := sin_encl2 _ (6731/2048) (iadd (-1487283623/10000000000) (-1403114737/10000000000) (imul_py (-722602857/5000000000) (-722596323/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-42077909/10000000000) (42077909/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9901163603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9888782851/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1487283623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1403114737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2776189863/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2745931757/10000000000) := imul_px (-2776189863/10000000000) (-2745931757/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-208509923/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-194809481/5000000000) := imul_px (-208509923/5000000000) (-194809481/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-154352831/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1178467233/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (92570883/312500000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1659745063/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (293407121949275380209/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14673818779106815787/409600000000000000) := imul_nn (293407121949275380209/8192000000000000000) (14673818779106815787/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4614121/1048576) (4623383/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9021/2048) (4631/1048576) (by norm_num) hx13
  have hc13r : (-3069849691/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2985636863/10000000000) := cos_encl2 _ (9021/2048) (isub (-3069849691/10000000000) (-2985636863/10000000000) (imul_py (-1513879021/5000000000) (-23654129/78125000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-42091649/10000000000) (42091649/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2385997521/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4758576577/5000000000) := sin_encl2 _ (9021/2048) (iadd (-2385997521/2500000000) (-4758576577/5000000000) (imul_py (-4765309047/5000000000) (-1191315643/1250000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-1337199/1000000000) (1337199/1000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3069849691/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2985636863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2385997521/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4758576577/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-413106113/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-397767859/5000000000) := imul_px (-413106113/5000000000) (-397767859/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-513729471/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-507177237/2000000000) := imul_px (-513729471/2000000000) (-507177237/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-296217567/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1974002951/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (393620901/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (783603941/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (3773555087398895989/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18872228846251304971/512000000000000000) := imul_nn (3773555087398895989/102400000000000000) (18872228846251304971/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5699015/1048576) (5708345/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2785/512) (4665/1048576) (by norm_num) hx14
  have hc14r : (3306742833/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3340014677/5000000000) := cos_encl2 _ (2785/512) (isub (3306742833/5000000000) (3340014677/5000000000) (imul_nn (332336231/500000000) (1038561/1562500) pt36.1 hd14.1 (by norm_num)) (imul_nx (-16619477/5000000000) (16619477/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3750430527/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3720822713/5000000000) := sin_encl2 _ (2785/512) (iadd (-3750430527/5000000000) (-3720822713/5000000000) (imul_py (-747129021/1000000000) (-747121627/1000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-7392711/2500000000) (7392711/2500000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3306742833/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3340014677/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3750430527/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3720822713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1696125353/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (216368181/1250000000) := imul_nn (1696125353/10000000000) (216368181/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-1943641353/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-381703813/2000000000) := imul_px (-1943641353/10000000000) (-381703813/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-673615183/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-243057503/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-387505113/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-281228781/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (309776570554175490961/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605175171698857331/16000000000000000) := imul_nn (309776570554175490961/8192000000000000000) (605175171698857331/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (30253/262144) (32723/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (123/1024) (1235/262144) (by norm_num) hx15
  have hc15r : (9922190521/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2483397827/2500000000) := cos_encl2 _ (123/1024) (isub (9922190521/10000000000) (2483397827/2500000000) (imul_nn (4963917913/5000000000) (9927946003/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-1129061/2000000000) (1129061/2000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1799219/15625000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1245057567/10000000000) := sin_encl2 _ (123/1024) (iadd (1799219/15625000) (1245057567/10000000000) (imul_nn (599136107/5000000000) (1198285513/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-23386027/5000000000) (23386027/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9922190521/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2483397827/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1799219/15625000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1245057567/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2455756371/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2484726473/10000000000) := imul_nn (2455756371/10000000000) (2484726473/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (284997939/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (155715461/5000000000) := imul_nn (284997939/10000000000) (155715461/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (445535297/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (224166897/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1265022513/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-406742101/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (158579598262811687611/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39654257052666708321/1024000000000000000) := imul_nn (158579598262811687611/4096000000000000000) (39654257052666708321/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (8325/8192) (8403/8192) hx16r (by norm_num)
  have hd16 := dtrig _ (2091/2048) (39/8192) (by norm_num) hx16
  have hc16r : (5184518443/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1316440147/2500000000) := cos_encl2 _ (2091/2048) (isub (5184518443/10000000000) (1316440147/2500000000) (imul_nn (1306277477/2500000000) (5225169123/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-8118293/2000000000) (8118293/2000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8501316899/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8551164891/10000000000) := sin_encl2 _ (2091/2048) (iadd (8501316899/10000000000) (8551164891/10000000000) (imul_nn (8526192583/10000000000) (8526289207/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-6218921/2500000000) (6218921/2500000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5184518443/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1316440147/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8501316899/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8551164891/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (248235453/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1274355407/10000000000) := imul_nn (248235453/2000000000) (1274355407/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (2035221087/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (517362261/2500000000) := imul_nn (2035221087/10000000000) (517362261/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (3023318453/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3516024377/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (385099287/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (627982421/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (81023526909956769229/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162085302200163263199/4096000000000000000) := imul_nn (81023526909956769229/2048000000000000000) (162085302200163263199/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (976669/524288) (981731/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3825/2048) (2531/524288) (by norm_num) hx17
  have hc17r : (-118861567/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-287917877/1000000000) := cos_encl2 _ (3825/2048) (isub (-118861567/400000000) (-287917877/1000000000) (imul_py (-2925376017/10000000000) (-365667741/1250000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-23081579/5000000000) (23081579/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4774153263/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1197082807/1250000000) := sin_encl2 _ (3825/2048) (iadd (4774153263/5000000000) (1197082807/1250000000) (imul_nn (9562428777/10000000000) (1912508041/2000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-14122251/10000000000) (14122251/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-118861567/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-287917877/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4774153263/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1197082807/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-69716881/1000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-668064013/10000000000) := imul_px (-69716881/1000000000) (-668064013/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2215520637/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (449366471/2000000000) := imul_nn (2215520637/10000000000) (449366471/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (2326149643/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (711990091/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2985719211/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3502797197/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3822731/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (41329064469674071073/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8267763894876645277/204800000000000000) := imul_nn (41329064469674071073/1024000000000000000) (8267763894876645277/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (43601/16384) (43759/16384) hx18r (by norm_num)
  have hd18 := dtrig _ (1365/512) (79/16384) (by norm_num) hx18
  have hc18r : (-557022709/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8868106833/10000000000) := cos_encl2 _ (1365/512) (isub (-557022709/625000000) (-8868106833/10000000000) (imul_py (-8890286763/10000000000) (-4445091707/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-22076581/10000000000) (22076581/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (2267797487/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (577672771/1250000000) := sin_encl2 _ (1365/512) (iadd (2267797487/5000000000) (577672771/1250000000) (imul_nn (2289230979/5000000000) (286157199/625000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-5358373/1250000000) (5358373/1250000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-557022709/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8868106833/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (2267797487/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (577672771/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-2030704477/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-249741533/1250000000) := imul_px (-2030704477/10000000000) (-249741533/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (1021842847/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1052993589/10000000000) := imul_nn (1021842847/10000000000) (1052993589/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (147722583/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (8500281/100000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2003781029/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2277895393/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (232401/1048576) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (336817319265720596109/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21056051194898015653/512000000000000000) := imul_nn (336817319265720596109/8192000000000000000) (21056051194898015653/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1790863/524288) (1796209/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3503/1024) (2673/524288) (by norm_num) hx19
  have hc19r : (-4813263057/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4799145051/5000000000) := cos_encl2 _ (3503/1024) (isub (-4813263057/5000000000) (-4799145051/5000000000) (imul_py (-9612470573/10000000000) (-9612345643/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-14055541/10000000000) (14055541/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2805891691/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-676960129/2500000000) := sin_encl2 _ (3503/1024) (iadd (-2805891691/10000000000) (-676960129/2500000000) (imul_py (-2756884019/10000000000) (-689212047/2500000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-6125959/1250000000) (6125959/1250000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4813263057/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4799145051/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2805891691/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-676960129/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1066786907/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1051492673/5000000000) := imul_px (-1066786907/5000000000) (-1051492673/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-310941713/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-148321963/2500000000) := imul_px (-310941713/5000000000) (-148321963/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-229766081/1250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-626478623/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (423209829/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1981251467/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1811043/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (342684810504006828159/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171382847637801530383/4096000000000000000) := imul_nn (342684810504006828159/8192000000000000000) (171382847637801530383/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4333267/1048576) (4344109/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4237/1024) (5421/1048576) (by norm_num) hx20
  have hc20r : (-2739585343/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-337019409/625000000) := cos_encl2 _ (4237/1024) (isub (-2739585343/5000000000) (-337019409/625000000) (imul_py (-5435776937/10000000000) (-5435704293/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-43393749/10000000000) (43393749/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1052711353/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8365374149/10000000000) := sin_encl2 _ (4237/1024) (iadd (-1052711353/1250000000) (-8365374149/10000000000) (imul_py (-2098397143/2500000000) (-8393476401/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-7025563/2500000000) (7025563/2500000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2739585343/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-337019409/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1052711353/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8365374149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-147864427/1250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1150617539/10000000000) := imul_px (-147864427/1250000000) (-1150617539/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-454546339/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1785013333/10000000000) := imul_px (-454546339/2500000000) (-1785013333/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-94407627/312500000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-480714957/2000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (391873319/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2177489601/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1766387/8388608) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (348265966173512324071/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1088588025873566393/25600000000000000) := imul_nn (348265966173512324071/8192000000000000000) (1088588025873566393/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5047655/1048576) (5058201/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9869/2048) (5273/1048576) (by norm_num) hx21
  have hc21r : (1012561003/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (139072443/1250000000) := cos_encl2 _ (9869/2048) (isub (1012561003/10000000000) (139072443/1250000000) (imul_nn (212512711/2000000000) (33205531/312500000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-6250319/1250000000) (6250319/1250000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-497436483/500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4968958559/5000000000) := sin_encl2 _ (9869/2048) (iadd (-497436483/500000000) (-4968958559/5000000000) (imul_py (-2485846563/2500000000) (-4971630263/5000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-333963/625000000) (333963/625000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1012561003/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (139072443/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-497436483/500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4968958559/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (210693687/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (46855117/2000000000) := imul_nn (210693687/10000000000) (46855117/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-523725353/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2067881731/10000000000) := imul_px (-523725353/2500000000) (-2067881731/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2810350377/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-338953/1562500) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-65926017/1250000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (10960787/1000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (862417/4194304) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (353587437282003254843/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176835447714227216517/4096000000000000000) := imul_nn (353587437282003254843/8192000000000000000) (176835447714227216517/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5728803/1048576) (5739997/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (175/32) (5597/1048576) (by norm_num) hx22
  have hc22r : (6823871249/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6901615497/10000000000) := cos_encl2 _ (175/32) (isub (6823871249/10000000000) (6901615497/10000000000) (imul_nn (686269449/1000000000) (107231129/156250000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-38823241/10000000000) (38823241/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-228437919/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7236646531/10000000000) := sin_encl2 _ (175/32) (iadd (-228437919/312500000) (-7236646531/10000000000) (imul_py (-7273381777/10000000000) (-3636639081/5000000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-36631631/10000000000) (36631631/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6823871249/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6901615497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-228437919/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7236646531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1386257067/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1419084199/10000000000) := imul_nn (1386257067/10000000000) (1419084199/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1503057441/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-11485247/78125000) := imul_px (-1503057441/10000000000) (-11485247/78125000) hp22 hs22 (by norm_num)
  have hS22 : (-142409331/1000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-750215001/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2030465577/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-680251873/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3372085/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (179336159427121706273/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179378488599142058823/4096000000000000000) := imul_nn (179336159427121706273/4096000000000000000) (179378488599142058823/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1594917/262144) (1597659/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12471/2048) (1371/262144) (by norm_num) hx23
  have hc23r : (9802529311/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9822811207/10000000000) := cos_encl2 _ (12471/2048) (isub (9802529311/10000000000) (9822811207/10000000000) (imul_nn (4906301579/5000000000) (122659217/125000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-10073847/10000000000) (10073847/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1977504309/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1874837713/10000000000) := sin_encl2 _ (12471/2048) (iadd (-1977504309/10000000000) (-1874837713/10000000000) (imul_py (-1926184183/10000000000) (-1926157839/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-25660063/5000000000) (25660063/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9802529311/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9822811207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1977504309/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1874837713/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (243280299/1250000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1974305769/10000000000) := imul_nn (243280299/1250000000) (1974305769/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-79492481/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-186119751/5000000000) := imul_px (-79492481/2000000000) (-186119751/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (261074541/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (76505673/625000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1213963991/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-108296453/625000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (206215/1048576) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (363540755707223791391/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181813281580426959187/4096000000000000000) := imul_nn (363540755707223791391/8192000000000000000) (181813281580426959187/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (414251/1048576) (425429/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (205/512) (5589/1048576) (by norm_num) hx24
  have hc24r : (2297045437/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (461493179/500000000) := cos_encl2 _ (205/512) (isub (2297045437/2500000000) (461493179/500000000) (imul_nn (1151119657/1250000000) (1151136009/1250000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-5193877/2500000000) (5193877/2500000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1924320211/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3946866251/10000000000) := sin_encl2 _ (205/512) (iadd (1924320211/5000000000) (3946866251/10000000000) (imul_nn (974431413/2500000000) (3897781021/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-4908523/1000000000) (4908523/1000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (2297045437/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (461493179/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1924320211/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (3946866251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (892334733/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1815162963/10000000000) := imul_nn (892334733/5000000000) (1815162963/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (373770961/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (77619841/1000000000) := imul_nn (373770961/5000000000) (77619841/1000000000) hp24 hs24 (by norm_num)
  have hS24 : (576704637/2500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3039253731/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-84019303/500000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-478272419/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (6311/32768) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (46026303060298785137/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (184148667064936284691/4096000000000000000) := imul_nn (46026303060298785137/1024000000000000000) (184148667064936284691/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (253037/262144) (255891/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (497/512) (1427/262144) (by norm_num) hx25
  have hc25r : (700273173/1250000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (284605941/500000000) := cos_encl2 _ (497/512) (isub (700273173/1250000000) (284605941/500000000) (imul_nn (2823555133/5000000000) (2823596969/5000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-22462441/5000000000) (22462441/5000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8221966667/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (828357077/1000000000) := sin_encl2 _ (497/512) (iadd (8221966667/10000000000) (828357077/1000000000) (imul_nn (412635379/500000000) (8252829857/10000000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-30740913/10000000000) (30740913/10000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (700273173/1250000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (284605941/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8221966667/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (828357077/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (1065477731/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (274070449/2500000000) := imul_nn (1065477731/10000000000) (274070449/2500000000) hp25 hc25 (by norm_num)
  have hi25 : (1563733041/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (398846551/2500000000) := imul_nn (1563733041/10000000000) (398846551/2500000000) hp25 hs25 (by norm_num)
  have hS25 : (3372296279/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4135535527/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-116653019/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (319420683/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (791757/4194304) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26r : (372696921080707247967/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (186392444843722394629/4096000000000000000) := imul_nn (372696921080707247967/8192000000000000000) (186392444843722394629/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1585921/1048576) (1597695/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3109/2048) (5887/1048576) (by norm_num) hx26
  have hc26r : (470981803/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (583119661/10000000000) := cos_encl2 _ (3109/2048) (isub (470981803/10000000000) (583119661/10000000000) (imul_nn (263523289/5000000000) (263527443/5000000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-2242591/400000000) (2242591/400000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9982984581/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4994530017/5000000000) := sin_encl2 _ (3109/2048) (iadd (9982984581/10000000000) (4994530017/5000000000) (imul_nn (156030369/156250000) (9986100999/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_px (-591807/2000000000) (591807/2000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (470981803/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (583119661/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9982984581/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (4994530017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (685801/78125000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (110075253/10000000000) := imul_nn (685801/78125000) (110075253/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (1860648589/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1885630657/10000000000) := imul_nn (1860648589/10000000000) (1885630657/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (3460078807/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (212280539/500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (174399557/1000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2524472023/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-2073052139/10000000000) (-209496959/1250000000) hM hS26 (by norm_num)
  have e2 := imul_nn (3044088703/1250000000) (35259404289/10000000000) hT hI26 (by norm_num)
  have e3 := icmul (8915413/39062500) (1430978289/5000000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (24562003213/10000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (7289077039/2000000000) := iadd (24562003213/10000000000) (7289077039/2000000000) (iadd (4455931497/2000000000) (33583428617/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (24157829273/5000000000) (59298619901/10000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-246530471/2000000000) (-422373927/5000000000) hM hI26 (by norm_num)
  have f3 := icmul (24188431657/5000000000) (24513198541/5000000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (67004659/5000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (6077204471/5000000000) := isub (67004659/5000000000) (6077204471/5000000000) (isub (15362627/3125000) (945801129/156250000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (131/256) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (3/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-53747683/10000000000) (-21259831/5000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (25981622649/10000000000) (26336680727/10000000000) hT hi26 (by norm_num)
  have hY := iadd (12963937483/5000000000) (5258832213/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (612886423/5000000000) (768712787/5000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-184143619/2000000000) (-45062583/500000000) hM hi26 (by norm_num)
  have hYI := isub (1063512253/5000000000) (2458143669/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-629425049/2500000000) (-495727539/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-976650023759/5000000000) (-122021275917/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (3272752761/10000000000) (2182350159/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-5375249923/2500000000) (-17138137711/10000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (15223607/250000000) (823021273/10000000000) hwi hi26 (by norm_num)
  have hZ := iadd (-5223013853/2500000000) (-8157558219/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (28729051/10000000000) (960891/200000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-46040030649/1250000000) (-18163097189/500000000) hw hi26 (by norm_num)
  have hZI := isub (363290672831/10000000000) (184184144871/5000000000) g3 g4 (by norm_num)
  have hPR2 : (11347960963/10000000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (23429155673/10000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (13866133/2000000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (2454312857/2000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11347960963/10000000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (13866133/2000000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (131/256) (33/64) (57209/4096) (791757/4194304) (11347960963/10000000000) (13866133/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (57209/4096) ≤ t) (h4 : t ≤ (114445/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57209/4096) ≤ t ∧ t ≤ (114445/8192) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp76 rp77 h1 h2
  have hx2r : (19827128526300315963/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (7932722907928464713/819200000000000000) := imul_nn (19827128526300315963/2048000000000000000) (7932722907928464713/819200000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3563091/1048576) (3565997/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3481/1024) (1453/1048576) (by norm_num) hx2
  have hc2r : (-9673010733/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4832967569/5000000000) := cos_encl2 _ (3481/1024) (isub (-9673010733/10000000000) (-4832967569/5000000000) (imul_py (-4834738789/5000000000) (-9669468293/10000000000) pt75.1 hd2.1 (by norm_num)) (imul_nx (-706631/2000000000) (706631/2000000000) pt75.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-640786159/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2536344413/10000000000) := sin_encl2 _ (3481/1024) (iadd (-640786159/2500000000) (-2536344413/10000000000) (imul_py (-2549745749/10000000000) (-25497433/100000000) pt75.2 hd2.1 (by norm_num)) (imul_nx (-13398887/10000000000) (13398887/10000000000) pt75.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9673010733/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4832967569/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-640786159/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2536344413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6802913707/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1694888411/2500000000) := imul_px (-6802913707/10000000000) (-1694888411/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1802629219/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1778957003/10000000000) := imul_px (-1802629219/10000000000) (-1778957003/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3197086293/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (805111589/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1802629219/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1778957003/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp79 rp80 h1 h2
  have hx3r : (31425255211180293101/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (25146136675344718111/1638400000000000000) := imul_nn (31425255211180293101/2048000000000000000) (25146136675344718111/1638400000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (22757/8192) (22787/8192) hx3r (by norm_num)
  have hd3 := dtrig _ (5693/2048) (15/8192) (by norm_num) hx3
  have hc3r : (-9359066903/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9346088627/10000000000) := cos_encl2 _ (5693/2048) (isub (-9359066903/10000000000) (-9346088627/10000000000) (imul_py (-1870517121/2000000000) (-374102797/400000000) pt78.1 hd3.1 (by norm_num)) (imul_px (-3240649/5000000000) (3240649/5000000000) pt78.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3522521849/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (444597247/1250000000) := sin_encl2 _ (5693/2048) (iadd (3522521849/10000000000) (444597247/1250000000) (imul_nn (707929389/2000000000) (44245661/125000000) pt78.2 hd3.1 (by norm_num)) (imul_nx (-2140637/1250000000) (2140637/1250000000) pt78.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9359066903/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9346088627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3522521849/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (444597247/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2142913/4000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5326941221/10000000000) := imul_px (-2142913/4000000) (-5326941221/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2007713343/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2035957709/10000000000) := imul_nn (2007713343/10000000000) (2035957709/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2160196207/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-421298973/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (51271031/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (128500353/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp82 rp83 h1 h2
  have hx4r : (39654257052627234111/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1586544581584676671/81920000000000000) := imul_nn (39654257052627234111/2048000000000000000) (1586544581584676671/81920000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (537737/1048576) (542583/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1055/2048) (2423/1048576) (by norm_num) hx4
  have hc4r : (8690846507/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1089204721/1250000000) := cos_encl2 _ (1055/2048) (isub (8690846507/10000000000) (1089204721/1250000000) (imul_nn (217555763/250000000) (1740450751/2000000000) pt81.1 hd4.1 (by norm_num)) (imul_px (-11384013/10000000000) (11384013/10000000000) pt81.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2453208193/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (309165441/625000000) := sin_encl2 _ (1055/2048) (iadd (2453208193/5000000000) (309165441/625000000) (imul_nn (615815643/1250000000) (2463269149/5000000000) pt81.2 hd4.1 (by norm_num)) (imul_px (-10054379/5000000000) (10054379/5000000000) pt81.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8690846507/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1089204721/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2453208193/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (309165441/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (427539801/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2154944417/5000000000) := imul_nn (427539801/1000000000) (2154944417/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (48273509/200000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2446681797/10000000000) := imul_nn (48273509/200000000) (2446681797/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2115201803/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2203393969/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1309379787/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2703682503/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp85 rp86 h1 h2
  have hx5r : (92074333532389050903/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (3683842437772448611/163840000000000000) := imul_nn (92074333532389050903/4096000000000000000) (3683842437772448611/163840000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3805835/1048576) (3811701/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7439/2048) (2933/1048576) (by norm_num) hx5
  have hc5r : (-4416532673/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8806666731/10000000000) := cos_encl2 _ (7439/2048) (isub (-4416532673/5000000000) (-8806666731/10000000000) (imul_py (-8819883291/10000000000) (-4409924393/5000000000) pt84.1 hd5.1 (by norm_num)) (imul_nx (-2636411/2000000000) (2636411/2000000000) pt84.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2368691397/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4688023693/10000000000) := sin_encl2 _ (7439/2048) (iadd (-2368691397/5000000000) (-4688023693/10000000000) (imul_py (-2356356231/5000000000) (-188507761/400000000) pt84.2 hd5.1 (by norm_num)) (imul_nx (-6167583/2500000000) (6167583/2500000000) pt84.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4416532673/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8806666731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2368691397/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4688023693/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1950454923/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-966218583/2500000000) := imul_px (-1950454923/5000000000) (-966218583/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1046075313/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-411475147/2000000000) := imul_px (-1046075313/5000000000) (-411475147/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1785708043/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1661480363/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (131652237/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (40394173/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp88 rp89 h1 h2
  have hx6r : (102504767475014365289/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (8202316498236264421/327680000000000000) := imul_nn (102504767475014365289/4096000000000000000) (8202316498236264421/327680000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3238013/524288) (3241347/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12655/2048) (1667/524288) (by norm_num) hx6
  have hc6r : (9942632557/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9949283503/10000000000) := cos_encl2 _ (12655/2048) (isub (9942632557/10000000000) (9949283503/10000000000) (imul_nn (2486483223/2500000000) (155405987/156250000) pt87.1 hd6.1 (by norm_num)) (imul_nx (-660067/2000000000) (660067/2000000000) pt87.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-106961163/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-251589719/2500000000) := sin_encl2 _ (12655/2048) (iadd (-106961163/1000000000) (-251589719/2500000000) (imul_py (-1037987877/10000000000) (-1037982629/10000000000) pt87.2 hd6.1 (by norm_num)) (imul_px (-31623753/10000000000) (31623753/10000000000) pt87.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9942632557/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9949283503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-106961163/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-251589719/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1987360399/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (4005318141/10000000000) := imul_nn (1987360399/5000000000) (4005318141/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-215298663/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-40230749/1000000000) := imul_px (-215298663/5000000000) (-40230749/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (437802551/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1171918889/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (48005811/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (121999639/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp91 rp92 h1 h2
  have hx7r : (111323573717251968211/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (11134984350436863339/409600000000000000) := imul_nn (111323573717251968211/4096000000000000000) (11134984350436863339/409600000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1072621/524288) (1076243/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4197/2048) (1811/524288) (by norm_num) hx7
  have hc7r : (-463532211/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2286985093/5000000000) := cos_encl2 _ (4197/2048) (isub (-463532211/1000000000) (-2286985093/5000000000) (imul_py (-1151164971/2500000000) (-1151158103/2500000000) pt90.1 hd7.1 (by norm_num)) (imul_px (-15331113/5000000000) (15331113/5000000000) pt90.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1107601883/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2223169733/2500000000) := sin_encl2 _ (4197/2048) (iadd (1107601883/1250000000) (2223169733/2500000000) (imul_nn (8876720519/10000000000) (8876773477/10000000000) pt90.2 hd7.1 (by norm_num)) (imul_nx (-3181091/2000000000) (3181091/2000000000) pt90.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-463532211/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2286985093/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1107601883/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2223169733/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1725554837/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1689820719/10000000000) := imul_px (-1725554837/10000000000) (-1689820719/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3273565037/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1655203757/5000000000) := imul_nn (3273565037/10000000000) (1655203757/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (231728959/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (654017059/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3369576659/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (444300849/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp94 rp95 h1 h2
  have hx8r : (118962771157908247309/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (47596337447530160303/1638400000000000000) := imul_nn (118962771157908247309/4096000000000000000) (47596337447530160303/1638400000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4100877/1048576) (4108531/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8017/2048) (3827/1048576) (by norm_num) hx8
  have hc8r : (-7183967073/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7132950743/10000000000) := cos_encl2 _ (8017/2048) (isub (-7183967073/10000000000) (-7132950743/10000000000) (imul_py (-7158482747/10000000000) (-7158435069/10000000000) pt93.1 hd8.1 (by norm_num)) (imul_nx (-12742163/5000000000) (12742163/5000000000) pt93.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-700868501/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6956385707/10000000000) := sin_encl2 _ (8017/2048) (iadd (-700868501/1000000000) (-6956385707/10000000000) (imul_py (-1745639653/2500000000) (-1396502421/2000000000) pt93.2 hd8.1 (by norm_num)) (imul_nx (-13063199/5000000000) (13063199/5000000000) pt93.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7183967073/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7132950743/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-700868501/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6956385707/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2498987657/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-492233249/2000000000) := imul_px (-2498987657/10000000000) (-492233249/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-24380147/100000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-96009757/400000000) := imul_px (-24380147/100000000) (-96009757/400000000) hp8 hs8 (by norm_num)
  have hS8 : (-2035529739/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-903574593/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (931561959/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1154162867/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp97 rp98 h1 h2
  have hx9r : (31425255211193565589/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (50292273350669133679/1638400000000000000) := imul_nn (31425255211193565589/1024000000000000000) (50292273350669133679/1638400000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (22757/4096) (22787/4096) hx9r (by norm_num)
  have hd9 := dtrig _ (5693/1024) (15/4096) (by norm_num) hx9
  have hc9r : (7469874487/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7518418257/10000000000) := cos_encl2 _ (5693/1024) (isub (7469874487/10000000000) (7518418257/10000000000) (imul_nn (1498824249/2000000000) (7494171499/10000000000) pt96.1 hd9.1 (by norm_num)) (imul_nx (-12123379/5000000000) (12123379/5000000000) pt96.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6648425789/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3296746219/5000000000) := sin_encl2 _ (5693/1024) (iadd (-6648425789/10000000000) (-3296746219/5000000000) (imul_py (-6620981313/10000000000) (-3310468457/5000000000) pt96.2 hd9.1 (by norm_num)) (imul_px (-6861119/2500000000) (6861119/2500000000) pt96.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7469874487/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7518418257/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6648425789/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3296746219/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2426662361/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2463487797/10000000000) := imul_nn (2426662361/10000000000) (2463487797/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2178425733/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1070980507/5000000000) := imul_px (-2178425733/10000000000) (-1070980507/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (195566311/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (656338611/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-623431887/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-987798147/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp100 rp101 h1 h2
  have hx10r : (13172859058504282999/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (26351935096780567941/819200000000000000) := imul_nn (13172859058504282999/409600000000000000) (26351935096780567941/819200000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (390135/524288) (394249/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (383/512) (2057/524288) (by norm_num) hx10
  have hc10r : (7303444157/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1839218847/2500000000) := cos_encl2 _ (383/512) (isub (7303444157/10000000000) (1839218847/2500000000) (imul_nn (7330131563/10000000000) (3665093991/5000000000) pt99.1 hd10.1 (by norm_num)) (imul_px (-13343703/5000000000) (13343703/5000000000) pt99.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3386636039/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1707710797/2500000000) := sin_encl2 _ (383/512) (iadd (3386636039/5000000000) (1707710797/2500000000) (imul_nn (212563483/312500000) (680208381/1000000000) pt99.2 hd10.1 (by norm_num)) (imul_px (-14379689/5000000000) (14379689/5000000000) pt99.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7303444157/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1839218847/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3386636039/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1707710797/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2248064501/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (285621627/1250000000) := imul_nn (2248064501/10000000000) (285621627/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (2084872861/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2121592597/10000000000) := imul_nn (2084872861/10000000000) (2121592597/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2639197123/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2941311627/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (838009087/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (22675889/200000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp103 rp104 h1 h2
  have hx11r : (68590595330734200853/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (54885424899102330807/1638400000000000000) := imul_nn (68590595330734200853/2048000000000000000) (54885424899102330807/1638400000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1088197/524288) (1092411/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4259/2048) (2107/524288) (by norm_num) hx11
  have hc11r : (-2453168381/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1209025677/2500000000) := cos_encl2 _ (4259/2048) (isub (-2453168381/5000000000) (-1209025677/2500000000) (imul_py (-1217809851/2500000000) (-2435600033/5000000000) pt102.1 hd11.1 (by norm_num)) (imul_px (-17548679/5000000000) (17548679/5000000000) pt102.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2178420379/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2188226239/2500000000) := sin_encl2 _ (4259/2048) (iadd (2178420379/2500000000) (2188226239/2500000000) (imul_nn (8733257973/10000000000) (8733328499/10000000000) pt102.2 hd11.1 (by norm_num)) (imul_nx (-19576457/10000000000) (19576457/10000000000) pt102.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2453168381/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1209025677/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2178420379/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2188226239/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-725930949/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-708867627/5000000000) := imul_px (-725930949/5000000000) (-708867627/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (510894587/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (647530419/2500000000) := imul_nn (510894587/2000000000) (647530419/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (47493409/400000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1523576373/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1696241011/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1861958063/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp106 rp107 h1 h2
  have hx12r : (142159024527668087167/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (56877028307017971877/1638400000000000000) := imul_nn (142159024527668087167/4096000000000000000) (56877028307017971877/1638400000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3450633/1048576) (3459319/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1687/512) (4343/1048576) (by norm_num) hx12
  have hc12r : (-4944503307/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-617266897/625000000) := cos_encl2 _ (1687/512) (isub (-4944503307/5000000000) (-617266897/625000000) (imul_py (-9882680867/10000000000) (-9882596099/10000000000) pt105.1 hd12.1 (by norm_num)) (imul_nx (-6325747/10000000000) (6325747/10000000000) pt105.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-392055881/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-92896631/625000000) := sin_encl2 _ (1687/512) (iadd (-392055881/2500000000) (-92896631/625000000) (imul_py (-1527291361/10000000000) (-1527278259/10000000000) pt105.2 hd12.1 (by norm_num)) (imul_nx (-40932163/10000000000) (40932163/10000000000) pt105.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4944503307/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-617266897/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-392055881/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-92896631/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2799826601/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1384603547/5000000000) := imul_px (-2799826601/10000000000) (-1384603547/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-22200177/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-416756529/10000000000) := imul_px (-22200177/500000000) (-416756529/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-100780711/625000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1245630721/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1474239241/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3307159597/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp109 rp110 h1 h2
  have hx13r : (146738187790963408191/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (5870912584295756027/163840000000000000) := imul_nn (146738187790963408191/4096000000000000000) (5870912584295756027/163840000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4622985/1048576) (4631927/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4519/1024) (4471/1048576) (by norm_num) hx13
  have hc13r : (-1494643109/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-581554621/2000000000) := cos_encl2 _ (4519/1024) (isub (-1494643109/5000000000) (-581554621/2000000000) (imul_py (-368567883/1250000000) (-2948516259/10000000000) pt108.1 hd13.1 (by norm_num)) (imul_nx (-20371577/5000000000) (20371577/5000000000) pt108.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-597999653/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9542763129/10000000000) := sin_encl2 _ (4519/1024) (iadd (-597999653/625000000) (-9542763129/10000000000) (imul_py (-477771111/500000000) (-9555335357/10000000000) pt108.2 hd13.1 (by norm_num)) (imul_nx (-3143057/2500000000) (3143057/2500000000) pt108.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1494643109/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-581554621/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-597999653/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9542763129/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-406315507/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-391295221/5000000000) := imul_px (-406315507/5000000000) (-391295221/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-325129833/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-256831429/1000000000) := imul_px (-325129833/1250000000) (-256831429/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-242512239/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2028221163/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (173719909/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (738845307/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp112 rp113 h1 h2
  have hx14r : (1887222884623820411/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (7550672902198012891/204800000000000000) := imul_nn (1887222884623820411/51200000000000000) (7550672902198012891/204800000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2854163/524288) (2858733/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5579/1024) (2285/524288) (by norm_num) hx14
  have hc14r : (3339914259/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1686126167/2500000000) := cos_encl2 _ (5579/1024) (isub (3339914259/5000000000) (1686126167/2500000000) (imul_nn (3356067359/5000000000) (1678049617/2500000000) pt111.1 hd14.1 (by norm_num)) (imul_nx (-161531/50000000) (161531/50000000) pt111.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7441837057/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3691629609/5000000000) := sin_encl2 _ (5579/1024) (iadd (-7441837057/10000000000) (-3691629609/5000000000) (imul_py (-3706291669/5000000000) (-7412512937/10000000000) pt111.2 hd14.1 (by norm_num)) (imul_px (-29253719/10000000000) (29253719/10000000000) pt111.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3339914259/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1686126167/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7441837057/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3691629609/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (346178283/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (353152383/2000000000) := imul_nn (346178283/2000000000) (353152383/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-974164383/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-956582939/5000000000) := imul_px (-974164383/5000000000) (-956582939/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-27769239/400000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-16403703/625000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-400222237/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1174320571/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp115 rp116 h1 h2
  have hx15r : (154924843954802612639/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (242127191613472451/6400000000000000) := imul_nn (154924843954802612639/4096000000000000000) (242127191613472451/6400000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (130371/1048576) (139965/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (33/256) (4797/1048576) (by norm_num) hx15
  have hc15r : (7928837/8000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4961455867/5000000000) := cos_encl2 _ (33/256) (isub (7928837/8000000) (4961455867/5000000000) (imul_nn (77475993/78125000) (61981443/62500000) pt114.1 hd15.1 (by norm_num)) (imul_px (-2940427/5000000000) (2940427/5000000000) pt114.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (6200569/50000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1330863637/10000000000) := sin_encl2 _ (33/256) (iadd (6200569/50000000) (1330863637/10000000000) (imul_nn (160685249/1250000000) (257099089/2000000000) pt114.2 hd15.1 (by norm_num)) (imul_px (-354439/78125000) (354439/78125000) pt114.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (7928837/8000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4961455867/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (6200569/50000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1330863637/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2479084239/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (501690091/2000000000) := imul_nn (2479084239/10000000000) (501690091/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (310193949/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (168217031/5000000000) := imul_nn (310193949/10000000000) (168217031/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (111553329/625000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2245991207/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1290694999/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-837886509/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp118 rp119 h1 h2
  have hx16r : (79308514105280955989/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (15865445815841708241/409600000000000000) := imul_nn (79308514105280955989/2048000000000000000) (15865445815841708241/409600000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (537737/524288) (542583/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1055/1024) (2423/524288) (by norm_num) hx16
  have hc16r : (5106162499/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1296367677/2500000000) := cos_encl2 _ (1055/1024) (isub (5106162499/10000000000) (1296367677/2500000000) (imul_nn (2572894563/5000000000) (5145844081/10000000000) pt117.1 hd16.1 (by norm_num)) (imul_px (-39626627/10000000000) (39626627/10000000000) pt117.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8550524163/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2149544707/2500000000) := sin_encl2 _ (1055/1024) (iadd (8550524163/10000000000) (2149544707/2500000000) (imul_nn (8574305711/10000000000) (53589983/62500000) pt117.2 hd16.1 (by norm_num)) (imul_px (-5945387/2500000000) (5945387/2500000000) pt117.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5106162499/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1296367677/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8550524163/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2149544707/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (617864947/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (634294949/5000000000) := imul_nn (617864947/5000000000) (634294949/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1034645717/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (16433481/78125000) := imul_nn (1034645717/5000000000) (16433481/78125000) hp16 hs16 (by norm_num)
  have hS16 : (1510291579/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (702916221/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (155719287/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1265599059/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp121 rp122 h1 h2
  have hx17r : (40521325550014571171/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (64849420232123213679/1638400000000000000) := imul_nn (40521325550014571171/1024000000000000000) (64849420232123213679/1638400000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (981501/524288) (986627/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (961/512) (2563/524288) (by norm_num) hx17
  have hc17r : (-61211519/200000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-593463137/2000000000) := cos_encl2 _ (961/512) (isub (-61211519/200000000) (-593463137/2000000000) (imul_py (-120558553/400000000) (-301392781/1000000000) pt120.1 hd17.1 (by norm_num)) (imul_px (-372897/80000000) (372897/80000000) pt120.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4760070779/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4774861613/5000000000) := sin_encl2 _ (961/512) (iadd (4760070779/5000000000) (4774861613/5000000000) (imul_nn (381395017/400000000) (9534989359/10000000000) pt120.2 hd17.1 (by norm_num)) (imul_nx (-14733867/10000000000) (14733867/10000000000) pt120.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-61211519/200000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-593463137/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4760070779/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4774861613/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-363024657/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-696177029/10000000000) := imul_px (-363024657/5000000000) (-696177029/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (558392211/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2265446147/10000000000) := imul_nn (558392211/2500000000) (2265446147/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (573633461/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (704601019/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (3012165279/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1765522603/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp124 rp125 h1 h2
  have hx18r : (20669409737178483727/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3307885958325290317/81920000000000000) := imul_nn (20669409737178483727/512000000000000000) (3307885958325290317/81920000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1400281/524288) (1405479/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (685/256) (2599/524288) (by norm_num) hx18
  have hc18r : (-1119604919/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-445609963/500000000) := cos_encl2 _ (685/256) (isub (-1119604919/1250000000) (-445609963/500000000) (imul_py (-2233643549/2500000000) (-279202013/312500000) pt123.1 hd18.1 (by norm_num)) (imul_px (-5566289/2500000000) (5566289/2500000000) pt123.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (2223566693/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2267884751/5000000000) := sin_encl2 _ (685/256) (iadd (2223566693/5000000000) (2267884751/5000000000) (imul_nn (89828477/200000000) (2245739519/5000000000) pt123.2 hd18.1 (by norm_num)) (imul_nx (-1384077/312500000) (1384077/312500000) pt123.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1119604919/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-445609963/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (2223566693/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2267884751/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1032005521/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2030664433/10000000000) := imul_px (-1032005521/5000000000) (-2030664433/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (506644619/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (261305299/2500000000) := imul_nn (506644619/5000000000) (261305299/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (115261401/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (787739643/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4025454517/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2288133201/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp127 rp128 h1 h2
  have hx19r : (168448409559079032291/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (8424407974270144213/204800000000000000) := imul_nn (168448409559079032291/4096000000000000000) (8424407974270144213/204800000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1796015/524288) (1801297/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3513/1024) (2641/524288) (by norm_num) hx19
  have hc19r : (-1199931177/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2392652219/2500000000) := cos_encl2 _ (3513/1024) (isub (-1199931177/1250000000) (-2392652219/2500000000) (imul_py (-9585089951/10000000000) (-9584968341/10000000000) pt126.1 hd19.1 (by norm_num)) (imul_nx (-2871893/2000000000) (2871893/2000000000) pt126.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2898905901/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2802303637/10000000000) := sin_encl2 _ (3513/1024) (iadd (-2898905901/10000000000) (-2802303637/10000000000) (imul_py (-2850622853/10000000000) (-570117337/2000000000) pt126.2 hd19.1 (by norm_num)) (imul_nx (-6035381/1250000000) (6035381/1250000000) pt126.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1199931177/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2392652219/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2898905901/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2802303637/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2152184643/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-265147219/1250000000) := imul_px (-2152184643/10000000000) (-265147219/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-129986221/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-77635919/1250000000) := imul_px (-129986221/2000000000) (-77635919/1250000000) hp19 hs19 (by norm_num)
  have hS19 : (-1921661841/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1333438109/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (843880853/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (79103581/200000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp130 rp131 h1 h2
  have hx20r : (171382847637696380241/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (68569316009397808543/1638400000000000000) := imul_nn (171382847637696380241/4096000000000000000) (68569316009397808543/1638400000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1085905/262144) (1088559/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (4247/1024) (1327/262144) (by norm_num) hx20
  have hc20r : (-5396306303/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5310725913/10000000000) := cos_encl2 _ (4247/1024) (isub (-5396306303/10000000000) (-5310725913/10000000000) (imul_py (-1070710081/2000000000) (-5353481811/10000000000) pt129.1 hd20.1 (by norm_num)) (imul_nx (-21377949/5000000000) (21377949/5000000000) pt129.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8473371479/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1052382851/1250000000) := sin_encl2 _ (4247/1024) (iadd (-8473371479/10000000000) (-1052382851/1250000000) (imul_py (-8446271253/10000000000) (-4223081517/5000000000) pt129.2 hd20.1 (by norm_num)) (imul_nx (-13550113/5000000000) (13550113/5000000000) pt129.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5396306303/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5310725913/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8473371479/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1052382851/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-589369447/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-14331847/125000000) := imul_px (-589369447/5000000000) (-14331847/125000000) hp20 hc20 (by norm_num)
  have hi20 : (-23135947/125000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-72704619/400000000) := imul_px (-23135947/125000000) (-72704619/400000000) hp20 hs20 (by norm_num)
  have hS20 : (-620080147/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2479985869/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (381161913/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (85502543/400000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp133 rp134 h1 h2
  have hx21r : (174174084139665415529/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (435537962981699753/10240000000000000) := imul_nn (174174084139665415529/4096000000000000000) (435537962981699753/10240000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5058177/1048576) (5069183/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4945/1024) (5503/1048576) (by norm_num) hx21
  have hc21r : (222467639/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1216601557/10000000000) := cos_encl2 _ (4945/1024) (isub (222467639/2000000000) (1216601557/10000000000) (imul_nn (1164461857/10000000000) (232895579/2000000000) pt132.1 hd21.1 (by norm_num)) (imul_nx (-26061831/5000000000) (26061831/5000000000) pt132.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-621129963/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2481430027/2500000000) := sin_encl2 _ (4945/1024) (iadd (-621129963/625000000) (-2481430027/2500000000) (imul_py (-4965984073/5000000000) (-993183137/1000000000) pt132.2 hd21.1 (by norm_num)) (imul_px (-3055631/5000000000) (3055631/5000000000) pt132.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (222467639/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1216601557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-621129963/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2481430027/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (14639027/625000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (64811063/2500000000) := imul_nn (14639027/625000000) (64811063/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-66177941/312500000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2090053337/10000000000) := imul_px (-66177941/312500000) (-2090053337/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2866176303/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2220741617/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-29652323/500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (23755119/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp136 rp137 h1 h2
  have hx22r : (176835447714121951957/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (70750870714939026357/1638400000000000000) := imul_nn (176835447714121951957/4096000000000000000) (70750870714939026357/1638400000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2869549/524288) (2875091/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (2805/512) (2771/524288) (by norm_num) hx22
  have hc22r : (6895310469/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6971578699/10000000000) := cos_encl2 _ (2805/512) (isub (6895310469/10000000000) (6971578699/10000000000) (imul_nn (6933396163/10000000000) (1386698601/2000000000) pt135.1 hd22.1 (by norm_num)) (imul_nx (-19042847/5000000000) (19042847/5000000000) pt135.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3621330951/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-896158823/1250000000) := sin_encl2 _ (2805/512) (iadd (-3621330951/5000000000) (-896158823/1250000000) (imul_py (-7206016567/10000000000) (-7205915919/10000000000) pt135.2 hd22.1 (by norm_num)) (imul_px (-7329067/2000000000) (7329067/2000000000) pt135.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6895310469/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6971578699/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3621330951/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-896158823/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1417785727/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (58035333/400000000) := imul_nn (1417785727/10000000000) (58035333/400000000) hp22 hc22 (by norm_num)
  have hi22 : (-753649771/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1474116293/10000000000) := imul_px (-753649771/5000000000) (-1474116293/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-90524411/625000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-192464573/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1050173001/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-285321211/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3413641/16777216) := rpow_mid 23 (by norm_num) rp139 rp140 h1 h2
  have hx23r : (89689244299518368527/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (71768327108422845783/1638400000000000000) := imul_nn (89689244299518368527/2048000000000000000) (71768327108422845783/1638400000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3195227/524288) (3200677/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (3123/512) (2725/524288) (by norm_num) hx23
  have hc23r : (4911175677/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9841459967/10000000000) := cos_encl2 _ (3123/512) (isub (4911175677/5000000000) (9841459967/10000000000) (imul_nn (9831839259/10000000000) (4915986031/5000000000) pt138.1 hd23.1 (by norm_num)) (imul_nx (-1897581/2000000000) (1897581/2000000000) pt138.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1876567717/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1774339217/10000000000) := sin_encl2 _ (3123/512) (iadd (-1876567717/10000000000) (-1774339217/10000000000) (imul_py (-456366449/2500000000) (-912720569/5000000000) pt138.2 hd23.1 (by norm_num)) (imul_px (-51101921/10000000000) (51101921/10000000000) pt138.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4911175677/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9841459967/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1876567717/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1774339217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (987105207/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (2002430633/10000000000) := imul_nn (987105207/5000000000) (2002430633/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-381823093/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-89156833/2500000000) := imul_px (-381823093/10000000000) (-89156833/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (262909919/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1232572341/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-496433819/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1783233387/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (208791/1048576) := rpow_mid 24 (by norm_num) rp142 rp143 h1 h2
  have hx24r : (181813281580321580209/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (72742474122854667427/1638400000000000000) := imul_nn (181813281580321580209/4096000000000000000) (72742474122854667427/1638400000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (425413/1048576) (436795/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (421/1024) (5691/1048576) (by norm_num) hx24
  have hc24r : (9144861501/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9188377187/10000000000) := cos_encl2 _ (421/1024) (isub (9144861501/10000000000) (9188377187/10000000000) (imul_nn (9166551839/10000000000) (9166686849/10000000000) pt141.1 hd24.1 (by norm_num)) (imul_px (-10845169/5000000000) (10845169/5000000000) pt141.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (3946670203/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (809246179/2000000000) := sin_encl2 _ (421/1024) (iadd (3946670203/10000000000) (809246179/2000000000) (imul_nn (1998210559/5000000000) (199823999/500000000) pt141.2 hd24.1 (by norm_num)) (imul_px (-9950183/2000000000) (9950183/2000000000) pt141.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9144861501/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9188377187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (3946670203/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (809246179/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (899221781/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1829576933/10000000000) := imul_nn (899221781/5000000000) (1829576933/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (388079339/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (805679889/10000000000) := imul_nn (388079339/5000000000) (805679889/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (11621317/50000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1531074637/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1706010417/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-488776749/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3272117/16777216) := rpow_mid 25 (by norm_num) rp145 rp146 h1 h2
  have hx25r : (23018583383103856063/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (73676848755428807011/1638400000000000000) := imul_nn (23018583383103856063/512000000000000000) (73676848755428807011/1638400000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (255701/262144) (258603/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (2009/2048) (1451/262144) (by norm_num) hx25
  have hc25r : (551619103/1000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5608273359/10000000000) := cos_encl2 _ (2009/2048) (isub (551619103/1000000000) (5608273359/10000000000) (imul_nn (556218959/1000000000) (5562274799/10000000000) pt144.1 hd25.1 (by norm_num)) (imul_px (-287491/62500000) (287491/62500000) pt144.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1655877117/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (260659021/312500000) := sin_encl2 _ (2009/2048) (iadd (1655877117/2000000000) (260659021/312500000) (imul_nn (2077543369/2500000000) (8310300781/10000000000) pt144.2 hd25.1 (by norm_num)) (imul_px (-30787891/10000000000) (30787891/10000000000) pt144.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (551619103/1000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5608273359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1655877117/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (260659021/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (531198543/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (546900231/5000000000) := imul_nn (531198543/5000000000) (546900231/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (398644421/2500000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (813395323/5000000000) := imul_nn (398644421/2500000000) (813395323/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (1693330243/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (519493717/1250000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-111432733/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (162309287/2500000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (400949/2097152) := rpow_mid 26 (by norm_num) rp148 rp149 h1 h2
  have hx26r : (186392444843616901233/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (74574571658794278709/1638400000000000000) := imul_nn (186392444843616901233/4096000000000000000) (74574571658794278709/1638400000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1597189/1048576) (1608955/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3131/2048) (5883/1048576) (by norm_num) hx26
  have hc26r : (7273843/200000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (237904591/5000000000) := cos_encl2 _ (3131/2048) (isub (7273843/200000000) (237904591/5000000000) (imul_nn (209873681/5000000000) (41975397/1000000000) pt147.1 hd26.1 (by norm_num)) (imul_px (-14013803/2500000000) (14013803/2500000000) pt147.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4994337091/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9993541463/10000000000) := sin_encl2 _ (3131/2048) (iadd (4994337091/5000000000) (9993541463/10000000000) (imul_nn (4995514599/5000000000) (9991186447/10000000000) pt147.2 hd26.1 (by norm_num)) (imul_px (-294377/1250000000) (294377/1250000000) pt147.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (7273843/200000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (237904591/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4994337091/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9993541463/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (13730781/2000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (11371089/1250000000) := imul_nn (13730781/2000000000) (11371089/1250000000) hp26 hc26 (by norm_num)
  have hi26 : (942777421/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1910639027/10000000000) := imul_nn (942777421/5000000000) (1910639027/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (3455314391/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (265432403/625000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1774122109/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (102395047/400000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1553223/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (196669/1048576) := rpow_mid 27 (by norm_num) rp151 rp152 h1 h2
  have hx27r : (23568941408398449407/512000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (75438410025993686581/1638400000000000000) := imul_nn (23568941408398449407/512000000000000000) (75438410025993686581/1638400000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2150253/1048576) (2161811/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (4211/2048) (5779/1048576) (by norm_num) hx27
  have hc27r : (-471398069/1000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4616414241/10000000000) := cos_encl2 _ (4211/2048) (isub (-471398069/1000000000) (-4616414241/10000000000) (imul_py (-1166308223/2500000000) (-4665162039/10000000000) pt150.1 hd27.1 (by norm_num)) (imul_px (-24373899/5000000000) (24373899/5000000000) pt150.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (4409621697/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8870800573/10000000000) := sin_encl2 _ (4211/2048) (iadd (4409621697/5000000000) (8870800573/10000000000) (imul_nn (8844954817/10000000000) (176901783/200000000) pt150.2 hd27.1 (by norm_num)) (imul_nx (-25711423/10000000000) (25711423/10000000000) pt150.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-471398069/1000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-4616414241/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (4409621697/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (8870800573/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-221036403/2500000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-170953769/2000000000) := imul_px (-221036403/2500000000) (-170953769/2000000000) hp27 hc27 (by norm_num)
  have hi27 : (1632958851/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1663791159/10000000000) := imul_nn (1632958851/10000000000) (1663791159/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (2571168779/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3392149603/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (1330891/3906250) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (2111833667/5000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have e1 := imul_py (-1669573633/10000000000) (-251090701/2000000000) hM hS27 (by norm_num)
  have e2 := imul_nn (47586839511/10000000000) (59006055669/10000000000) hT hI27 (by norm_num)
  have e3 := icmul (-5967982881/2500000000) (-4615751763/2000000000) (((27:ℕ)):ℝ) (by positivity) hr27 (by norm_num)
  have hPR : (11022667177/5000000000) ≤ PRe 27 σ t ∧ PRe 27 σ t ≤ (34671843349/10000000000) := iadd (11022667177/5000000000) (34671843349/10000000000) (iadd (22958632939/5000000000) (14437650541/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17955809897/5000000000) (47389472817/10000000000) hT hS27 (by norm_num)
  have f2 := imul_py (-1039418133/5000000000) (-1330891/8000000) hM hI27 (by norm_num)
  have f3 := icmul (44089888977/10000000000) (44922361293/10000000000) (((27:ℕ)):ℝ) (by positivity) hi27 (by norm_num)
  have hPI : (-7347127749/10000000000) ≤ PIm 27 σ t ∧ PIm 27 σ t ≤ (2689210053/5000000000) := isub (-7347127749/10000000000) (2689210053/5000000000) (isub (4696904193/1250000000) (49468309083/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (131/256) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (1043419/25000000) (435165419/10000000000) hM hr27 (by norm_num)
  have u2 := imul_nn (1425475203/625000000) (11621861523/5000000000) hT hi27 (by norm_num)
  have hY := iadd (725780339/312500000) (4735777693/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-12351812081/10000000000) (-2984647879/2500000000) hT hr27 (by norm_num)
  have v2 := imul_py (-204724303/2500000000) (-199335797/2500000000) hM hi27 (by norm_num)
  have hYI := isub (-11554468893/10000000000) (-347490447/312500000) v1 v2 (by norm_num)
  have hm := imul_py (-2518615723/10000000000) (-1239776611/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-244277718831/1250000000) (-1953261900543/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1091175079/5000000000) (654859543/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (16695874187/1000000000) (43195414643/2500000000) hw hr27 (by norm_num)
  have g2 := imul_nn (445461/12500000) (13619369/250000000) hwi hi27 (by norm_num)
  have hZ := iadd (16731511067/1000000000) (43331608333/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-72373899/2500000000) (-46635123/2500000000) hwi hr27 (by norm_num)
  have g4 := imul_py (-162570843573/5000000000) (-318959630881/10000000000) hw hi27 (by norm_num)
  have hZI := isub (63734027057/2000000000) (162477573327/5000000000) g3 g4 (by norm_num)
  have hPR2 : (10722294783/10000000000) ≤ PRe2 27 σ t ∧ PRe2 27 σ t ≤ (23594316053/10000000000) := PRe2_encl 27 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-803730797/10000000000) ≤ PIm2 27 σ t ∧ PIm2 27 σ t ≤ (12158602537/10000000000) := PIm2_encl 27 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10722294783/10000000000)^2 ≤ PRe2 27 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 27 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 27 σ t (65/128) (131/256) (114445/8192) (196669/1048576) (10722294783/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp27.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (114445/8192) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114445/8192) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp76 rp77 h1 h2
  have hx2r : (7932722907907635723/819200000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (7932722907907635723/819200000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3565299/1048576) (3567885/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3483/1024) (1293/1048576) (by norm_num) hx2
  have hc2r : (-4833823271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9661304441/10000000000) := cos_encl2 _ (3483/1024) (isub (-4833823271/5000000000) (-9661304441/10000000000) (imul_py (-4832239583/5000000000) (-9664471817/10000000000) pt153.1 hd2.1 (by norm_num)) (imul_nx (-197961/625000000) (197961/625000000) pt153.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-51610877/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-127835367/500000000) := sin_encl2 _ (3483/1024) (iadd (-51610877/200000000) (-127835367/500000000) (imul_py (-642156643/2500000000) (-1284312309/5000000000) pt153.2 hd2.1 (by norm_num)) (imul_nx (-5958639/5000000000) (5958639/5000000000) pt153.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4833823271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9661304441/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-51610877/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-127835367/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1359828227/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6776305737/10000000000) := imul_px (-1359828227/2000000000) (-6776305737/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-45371647/250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1793239279/10000000000) := imul_px (-45371647/250000000) (-1793239279/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (640171773/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3223694263/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-45371647/250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1793239279/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp79 rp80 h1 h2
  have hx3r : (12573068337651518621/819200000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (12573068337651518621/819200000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2916267/1048576) (2920533/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1425/512) (2133/1048576) (by norm_num) hx3
  have hc3r : (-9371764623/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2339368687/2500000000) := cos_encl2 _ (1425/512) (isub (-9371764623/10000000000) (-2339368687/2500000000) (imul_py (-4682314687/5000000000) (-9364609997/10000000000) pt154.1 hd3.1 (by norm_num)) (imul_px (-7135249/10000000000) (7135249/10000000000) pt154.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3488608751/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (220419677/625000000) := sin_encl2 _ (1425/512) (iadd (3488608751/10000000000) (220419677/625000000) (imul_nn (1753829081/5000000000) (3507665421/10000000000) pt154.2 hd3.1 (by norm_num)) (imul_nx (-19049411/10000000000) (19049411/10000000000) pt154.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9371764623/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2339368687/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3488608751/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (220419677/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2682275441/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5333430909/10000000000) := imul_px (-2682275441/5000000000) (-5333430909/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (248548009/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (80749963/400000000) := imul_nn (248548009/1250000000) (80749963/400000000) hp3 hs3 (by norm_num)
  have hS3 : (-2163692017/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1054868323/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10844887/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (56377449/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp82 rp83 h1 h2
  have hx4r : (15865445815825914831/819200000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (15865445815825914831/819200000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (271081/524288) (273687/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (133/256) (1303/524288) (by norm_num) hx4
  have hc4r : (8668154431/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8692858697/10000000000) := cos_encl2 _ (133/256) (isub (8668154431/10000000000) (8692858697/10000000000) (imul_nn (8680493159/10000000000) (8680519969/10000000000) pt155.1 hd4.1 (by norm_num)) (imul_px (-1542341/1250000000) (1542341/1250000000) pt155.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (988628823/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4986306413/10000000000) := sin_encl2 _ (133/256) (iadd (988628823/2000000000) (4986306413/10000000000) (imul_nn (4964717597/10000000000) (4964732931/10000000000) pt155.2 hd4.1 (by norm_num)) (imul_px (-10786741/5000000000) (10786741/5000000000) pt155.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8668154431/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8692858697/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (988628823/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4986306413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (426423481/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4299611211/10000000000) := imul_nn (426423481/1000000000) (4299611211/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1215871693/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1233148939/5000000000) := imul_nn (1215871693/5000000000) (1233148939/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2100542793/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (437974913/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1302630789/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1345903837/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp85 rp86 h1 h2
  have hx5r : (36838424377682759463/1638400000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (36838424377682759463/1638400000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3811397/1048576) (3817403/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3725/1024) (3003/1048576) (by norm_num) hx5
  have hc5r : (-2202018977/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8780775569/10000000000) := cos_encl2 _ (3725/1024) (isub (-2202018977/2500000000) (-8780775569/10000000000) (imul_py (-2198610943/2500000000) (-1758881541/2000000000) pt156.1 hd5.1 (by norm_num)) (imul_nx (-1704017/1250000000) (1704017/1250000000) pt156.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-18692199/39062500) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-591851361/1250000000) := sin_encl2 _ (3725/1024) (iadd (-18692199/39062500) (-591851361/1250000000) (imul_py (-4760016677/10000000000) (-951999431/2000000000) pt156.2 hd5.1 (by norm_num)) (imul_nx (-25186267/10000000000) (25186267/10000000000) pt156.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2202018977/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8780775569/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-18692199/39062500) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-591851361/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-777974773/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1926755897/5000000000) := imul_px (-777974773/2000000000) (-1926755897/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2113269239/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-103895433/500000000) := imul_px (-2113269239/10000000000) (-103895433/500000000) hp5 hs5 (by norm_num)
  have hS5 : (-13979149/78125000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1663637229/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (491992339/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (306949507/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp88 rp89 h1 h2
  have hx6r : (41011582491139572569/1638400000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (41011582491139572569/1638400000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3241109/524288) (3244395/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12667/2048) (1643/524288) (by norm_num) hx6
  have hc6r : (1989755071/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9954964497/10000000000) := cos_encl2 _ (12667/2048) (isub (1989755071/2000000000) (9954964497/10000000000) (imul_nn (2487961373/2500000000) (248797359/250000000) pt157.1 hd6.1 (by norm_num)) (imul_nx (-3070137/10000000000) (3070137/10000000000) pt157.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1010880133/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-948501349/10000000000) := sin_encl2 _ (12667/2048) (iadd (-1010880133/10000000000) (-948501349/10000000000) (imul_py (-979693147/10000000000) (-195937667/2000000000) pt157.2 hd6.1 (by norm_num)) (imul_px (-15593493/5000000000) (15593493/5000000000) pt157.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1989755071/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9954964497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1010880133/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-948501349/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (994294119/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2003802579/5000000000) := imul_nn (994294119/2500000000) (2003802579/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-20347679/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-379178051/10000000000) := imul_px (-20347679/500000000) (-379178051/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (546961351/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2343967929/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (85038759/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (234720963/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp91 rp92 h1 h2
  have hx7r : (44539937401705680931/1638400000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (44539937401705680931/1638400000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2151967/1048576) (2159073/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2105/1024) (3553/1048576) (by norm_num) hx7
  have hc7r : (-4690891903/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4630908229/10000000000) := cos_encl2 _ (2105/1024) (isub (-4690891903/10000000000) (-4630908229/10000000000) (imul_py (-932182689/2000000000) (-4660886687/10000000000) pt158.1 hd7.1 (by norm_num)) (imul_px (-14989229/5000000000) (14989229/5000000000) pt158.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2207880547/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8863159103/10000000000) := sin_encl2 _ (2105/1024) (iadd (2207880547/2500000000) (8863159103/10000000000) (imul_nn (35389261/40000000) (8847366041/10000000000) pt158.2 hd7.1 (by norm_num)) (imul_nx (-7896531/5000000000) (7896531/5000000000) pt158.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4690891903/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4630908229/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2207880547/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8863159103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-873120683/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1710856073/10000000000) := imul_px (-873120683/5000000000) (-1710856073/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3262742993/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (4124273/12500000) := imul_nn (3262742993/10000000000) (4124273/12500000) hp7 hs7 (by norm_num)
  have hS7 : (220802019/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (39569491/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (418472719/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3534139363/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp94 rp95 h1 h2
  have hx8r : (47596337447488364989/1638400000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (47596337447488364989/1638400000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4108063/1048576) (4115681/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8031/2048) (3809/1048576) (by norm_num) hx8
  have hc8r : (-3568062577/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1416998997/2000000000) := cos_encl2 _ (8031/2048) (isub (-3568062577/5000000000) (-1416998997/2000000000) (imul_py (-7110583527/10000000000) (-1777634153/2500000000) pt159.1 hd8.1 (by norm_num)) (imul_nx (-25541627/10000000000) (25541627/10000000000) pt159.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7057159543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1401090823/2000000000) := sin_encl2 _ (8031/2048) (iadd (-7057159543/10000000000) (-1401090823/2000000000) (imul_py (-281253201/400000000) (-7031283633/10000000000) pt159.2 hd8.1 (by norm_num)) (imul_nx (-12914759/5000000000) (12914759/5000000000) pt159.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3568062577/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1416998997/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7057159543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1401090823/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-620586387/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2444619503/10000000000) := imul_px (-620586387/2500000000) (-2444619503/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-613719217/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2417174577/10000000000) := imul_px (-613719217/2500000000) (-2417174577/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-204074151/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1811507647/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (223226221/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (558482393/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp97 rp98 h1 h2
  have hx9r : (12573068337656828869/409600000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (12573068337656828869/409600000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2916731/524288) (2920581/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11401/2048) (1925/524288) (by norm_num) hx9
  have hc9r : (3759152507/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7566571291/10000000000) := cos_encl2 _ (11401/2048) (isub (3759152507/5000000000) (7566571291/10000000000) (imul_nn (1885603183/2500000000) (7542463573/10000000000) pt160.1 hd9.1 (by norm_num)) (imul_nx (-12053859/5000000000) (12053859/5000000000) pt160.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6593608523/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1634544437/2500000000) := sin_encl2 _ (11401/2048) (iadd (-6593608523/10000000000) (-1634544437/2500000000) (imul_py (-1313183053/2000000000) (-3282935503/5000000000) pt160.2 hd9.1 (by norm_num)) (imul_px (-13846629/5000000000) (13846629/5000000000) pt160.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3759152507/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7566571291/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6593608523/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1634544437/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (488479099/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2479265639/10000000000) := imul_nn (488479099/2000000000) (2479265639/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2160464287/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2123991491/10000000000) := imul_px (-2160464287/10000000000) (-2123991491/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (80330797/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (83469749/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1267559403/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-201405341/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp100 rp101 h1 h2
  have hx10r : (5270387019351929479/163840000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (5270387019351929479/163840000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (394243/524288) (398333/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (387/512) (2045/524288) (by norm_num) hx10
  have hc10r : (7250013909/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3651788911/5000000000) := cos_encl2 _ (387/512) (isub (7250013909/10000000000) (3651788911/5000000000) (imul_nn (7276768187/10000000000) (909602943/1250000000) pt161.1 hd10.1 (by norm_num)) (imul_px (-13377139/5000000000) (13377139/5000000000) pt161.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3415353553/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6887526193/10000000000) := sin_encl2 _ (387/512) (iadd (3415353553/5000000000) (6887526193/10000000000) (imul_nn (10717329/15625000) (6859142739/10000000000) pt161.2 hd10.1 (by norm_num)) (imul_px (-14191727/5000000000) (14191727/5000000000) pt161.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7250013909/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3651788911/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3415353553/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6887526193/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (11158091/50000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2268419317/10000000000) := imul_nn (11158091/50000000) (2268419317/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (2102551869/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (106959889/500000000) := imul_nn (2102551869/10000000000) (106959889/500000000) hp10 hs10 (by norm_num)
  have hS10 : (526654437/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2936177309/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (417496233/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (45286843/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp103 rp104 h1 h2
  have hx11r : (27442712449530233413/819200000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (27442712449530233413/819200000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (546155/262144) (548245/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4275/2048) (1045/262144) (by norm_num) hx11
  have hc11r : (-2486990297/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4904618523/10000000000) := cos_encl2 _ (4275/2048) (isub (-2486990297/5000000000) (-4904618523/10000000000) (imul_py (-2469659591/5000000000) (-987855987/2000000000) pt162.1 hd11.1 (by norm_num)) (imul_px (-8665353/2500000000) (8665353/2500000000) pt162.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1084405853/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2178673927/2500000000) := sin_encl2 _ (4275/2048) (iadd (1084405853/1250000000) (2178673927/2500000000) (imul_nn (4347468361/5000000000) (869500581/1000000000) pt162.2 hd11.1 (by norm_num)) (imul_nx (-9844949/5000000000) (9844949/5000000000) pt162.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2486990297/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4904618523/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1084405853/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2178673927/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1471878767/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-287564223/2000000000) := imul_px (-1471878767/10000000000) (-287564223/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (158950347/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2578814961/10000000000) := imul_nn (158950347/625000000) (2578814961/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (580696709/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (749178097/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1689099009/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (927746509/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp106 rp107 h1 h2
  have hx12r : (56877028306976085007/1638400000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35556529251829269937/1024000000000000000) := imul_nn (56877028306976085007/1638400000000000000) (35556529251829269937/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3459307/1048576) (3468053/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6765/2048) (4373/1048576) (by norm_num) hx12
  have hc12r : (-4938187083/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-38526819/39062500) := cos_encl2 _ (6765/2048) (isub (-4938187083/5000000000) (-38526819/39062500) (imul_py (-986966283/1000000000) (-9869577/10000000) pt163.1 hd12.1 (by norm_num)) (imul_nx (-838917/1250000000) (838917/1250000000) pt163.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-206304049/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-39202429/250000000) := sin_encl2 _ (6765/2048) (iadd (-206304049/1250000000) (-39202429/250000000) (imul_py (-804635887/5000000000) (-804628889/5000000000) pt163.2 hd12.1 (by norm_num)) (imul_nx (-20580309/5000000000) (20580309/5000000000) pt163.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4938187083/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-38526819/39062500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-206304049/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-39202429/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2796250037/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1382724277/5000000000) := imul_px (-2796250037/10000000000) (-1382724277/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-467278939/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-439678707/10000000000) := imul_px (-467278939/10000000000) (-439678707/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1634856619/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-31677309/250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2910919079/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3271307329/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp109 rp110 h1 h2
  have hx13r : (58709125842915650511/1638400000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3670186035592991087/102400000000000000) := imul_nn (58709125842915650511/1638400000000000000) (3670186035592991087/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2315797/524288) (2320363/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9055/2048) (2283/524288) (by norm_num) hx13
  have hc13r : (-727709733/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2827383713/10000000000) := cos_encl2 _ (9055/2048) (isub (-727709733/2500000000) (-2827383713/10000000000) (imul_py (-717281231/2500000000) (-2869097721/10000000000) pt164.1 hd13.1 (by norm_num)) (imul_nx (-5214251/1250000000) (5214251/1250000000) pt164.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9592061493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1195872949/1250000000) := sin_encl2 _ (9055/2048) (iadd (-9592061493/10000000000) (-1195872949/1250000000) (imul_py (-4789783977/5000000000) (-9579477131/10000000000) pt164.2 hd13.1 (by norm_num)) (imul_nx (-12493539/10000000000) (12493539/10000000000) pt164.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-727709733/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2827383713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9592061493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1195872949/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-791305289/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-760954651/10000000000) := imul_px (-791305289/10000000000) (-760954651/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1303790619/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1287416461/5000000000) := imul_px (-1303790619/5000000000) (-1287416461/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-606540477/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2028047011/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (303337841/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (696474407/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp112 rp113 h1 h2
  have hx14r : (755067290219277131/20480000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4720283916184689871/128000000000000000) := imul_nn (755067290219277131/20480000000000000) (4720283916184689871/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5717455/1048576) (5726769/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (1397/256) (4657/1048576) (by norm_num) hx14
  have hc14r : (1348872651/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6809745983/10000000000) := cos_encl2 _ (1397/256) (isub (1348872651/2000000000) (6809745983/10000000000) (imul_nn (6777021199/10000000000) (6777088039/10000000000) pt165.1 hd14.1 (by norm_num)) (imul_nx (-4082243/1250000000) (4082243/1250000000) pt165.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1845850671/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7323132523/10000000000) := sin_encl2 _ (1397/256) (iadd (-1845850671/2500000000) (-7323132523/10000000000) (imul_py (-1470660773/2000000000) (-3676615671/5000000000) pt165.2 hd14.1 (by norm_num)) (imul_px (-30098819/10000000000) (30098819/10000000000) pt165.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1348872651/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6809745983/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1845850671/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7323132523/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (873806897/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1782842581/10000000000) := imul_nn (873806897/5000000000) (1782842581/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-30203597/156250000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1897585721/10000000000) := imul_px (-30203597/156250000) (-1897585721/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-339274057/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-24520443/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1629692367/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-600555657/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp115 rp116 h1 h2
  have hx15r : (61984561053006991919/1638400000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (151365196592126231/4000000000000000) := imul_nn (61984561053006991919/1638400000000000000) (151365196592126231/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (139665/1048576) (149103/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (141/1024) (4719/1048576) (by norm_num) hx15
  have hc15r : (9899072121/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2477881739/2500000000) := cos_encl2 _ (141/1024) (isub (9899072121/10000000000) (2477881739/2500000000) (imul_nn (9905249383/10000000000) (4952674847/5000000000) pt166.1 hd15.1 (by norm_num)) (imul_px (-3088631/5000000000) (3088631/5000000000) pt166.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1328014247/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (283436801/2000000000) := sin_encl2 _ (141/1024) (iadd (1328014247/10000000000) (283436801/2000000000) (imul_nn (54903687/400000000) (1372606077/10000000000) pt166.2 hd15.1 (by norm_num)) (imul_px (-5572241/1250000000) (5572241/1250000000) pt166.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9899072121/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2477881739/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1328014247/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (283436801/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (619022277/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1252786227/5000000000) := imul_nn (619022277/2500000000) (1252786227/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (332180791/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (71651063/2000000000) := imul_nn (332180791/10000000000) (71651063/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (898770497/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (282546003/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-162188947/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-842855999/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp118 rp119 h1 h2
  have hx16r : (31730891631662427269/819200000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9918243006635458221/256000000000000000) := imul_nn (31730891631662427269/819200000000000000) (9918243006635458221/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1085153/1048576) (1094943/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2129/2048) (4895/1048576) (by norm_num) hx16
  have hc16r : (5025772497/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2553162293/5000000000) := cos_encl2 _ (2129/2048) (isub (5025772497/10000000000) (2553162293/5000000000) (imul_nn (253301047/500000000) (5066076143/10000000000) pt167.1 hd16.1 (by norm_num)) (imul_px (-40248443/10000000000) (40248443/10000000000) pt167.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8598023783/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1729083401/2000000000) := sin_encl2 _ (2129/2048) (iadd (8598023783/10000000000) (1729083401/2000000000) (imul_nn (8621673421/10000000000) (8621767367/10000000000) pt167.2 hd16.1 (by norm_num)) (imul_px (-11824819/5000000000) (11824819/5000000000) pt167.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5025772497/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2553162293/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8598023783/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1729083401/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (608137453/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1249227341/10000000000) := imul_nn (608137453/5000000000) (1249227341/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (2080786701/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (423008413/2000000000) := imul_nn (2080786701/10000000000) (423008413/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (30138159/100000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (701919073/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (6266201/80000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (636093033/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp121 rp122 h1 h2
  have hx17r : (16212355058020303091/409600000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40540449740113201299/1024000000000000000) := imul_nn (16212355058020303091/409600000000000000) (40540449740113201299/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (246655/131072) (247937/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (483/256) (641/131072) (by norm_num) hx17
  have hc17r : (-3153417909/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-382551557/1250000000) := cos_encl2 _ (483/256) (isub (-3153417909/10000000000) (-382551557/1250000000) (imul_py (-606823/1953125) (-621379321/2000000000) pt168.1 hd17.1 (by norm_num)) (imul_px (-46484149/10000000000) (46484149/10000000000) pt168.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (474489699/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4760148103/5000000000) := sin_encl2 _ (483/256) (iadd (474489699/500000000) (4760148103/5000000000) (imul_nn (475249413/500000000) (4752550963/5000000000) pt168.2 hd17.1 (by norm_num)) (imul_nx (-379857/250000000) (379857/250000000) pt168.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3153417909/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-382551557/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (474489699/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4760148103/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-5984591/80000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-89752367/1250000000) := imul_px (-5984591/80000000) (-89752367/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (445289769/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1129232641/5000000000) := imul_nn (445289769/2000000000) (1129232641/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (90629681/400000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2791576429/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (300972397/1000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (882662837/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp124 rp125 h1 h2
  have hx18r : (8269714895807972767/204800000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2067916474187451577/51200000000000000) := imul_nn (8269714895807972767/204800000000000000) (2067916474187451577/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1405211/524288) (1410277/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5499/2048) (2533/524288) (by norm_num) hx18
  have hc18r : (-1799431291/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2238613747/2500000000) := cos_encl2 _ (5499/2048) (isub (-1799431291/2000000000) (-2238613747/2500000000) (imul_py (-89758581/100000000) (-8975753343/10000000000) pt169.1 hd18.1 (by norm_num)) (imul_px (-4259671/2000000000) (4259671/2000000000) pt169.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4364981183/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2225881507/5000000000) := sin_encl2 _ (5499/2048) (iadd (4364981183/10000000000) (2225881507/5000000000) (imul_nn (4408346373/10000000000) (4305076/9765625) pt169.2 hd18.1 (by norm_num)) (imul_nx (-4336519/1000000000) (4336519/1000000000) pt169.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1799431291/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2238613747/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4364981183/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2225881507/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-2073301701/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-408058499/2000000000) := imul_px (-2073301701/10000000000) (-408058499/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (39782827/400000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1025862769/10000000000) := imul_nn (39782827/400000000) (1025862769/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (48110081/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (375641967/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (800858929/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4556514117/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp127 rp128 h1 h2
  have hx19r : (67395263794119106611/1638400000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5266497169113176353/128000000000000000) := imul_nn (67395263794119106611/1638400000000000000) (5266497169113176353/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1801167/524288) (1806385/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3523/1024) (2609/524288) (by norm_num) hx19
  have hc19r : (-149553841/156250000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4771013153/5000000000) := cos_encl2 _ (3523/1024) (isub (-149553841/156250000) (-4771013153/5000000000) (imul_py (-955679523/1000000000) (-95566769/100000000) pt170.1 hd19.1 (by norm_num)) (imul_nx (-7325297/5000000000) (7325297/5000000000) pt170.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2991647051/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2896496159/10000000000) := sin_encl2 _ (3523/1024) (iadd (-2991647051/10000000000) (-2896496159/10000000000) (imul_py (-368011229/1250000000) (-1472026689/5000000000) pt170.2 hd19.1 (by norm_num)) (imul_nx (-47557219/10000000000) (47557219/10000000000) pt170.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-149553841/156250000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4771013153/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2991647051/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2896496159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-67059571/312500000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1057421433/5000000000) := imul_px (-67059571/312500000) (-1057421433/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-167680889/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-641963671/10000000000) := imul_px (-167680889/2500000000) (-641963671/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-488366487/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-340889733/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3333571089/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1957275223/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp130 rp131 h1 h2
  have hx20r : (68569316009355738561/1638400000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (42865933102296878083/1024000000000000000) := imul_nn (68569316009355738561/1638400000000000000) (42865933102296878083/1024000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4353973/1048576) (4364363/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4257/1024) (5195/1048576) (by norm_num) hx20
  have hc20r : (-664114503/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5228645933/10000000000) := cos_encl2 _ (4257/1024) (isub (-664114503/1250000000) (-5228645933/10000000000) (imul_py (-5270813323/10000000000) (-2635374317/5000000000) pt171.1 hd20.1 (by norm_num)) (imul_nx (-42102701/10000000000) (42102701/10000000000) pt171.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8524261833/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-66186959/78125000) := sin_encl2 _ (4257/1024) (iadd (-8524261833/10000000000) (-66186959/78125000) (imul_py (-8498148441/10000000000) (-531127759/625000000) pt171.2 hd20.1 (by norm_num)) (imul_nx (-1632087/625000000) (1632087/625000000) pt171.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-664114503/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5228645933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8524261833/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-66186959/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1160523589/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1128827279/10000000000) := imul_px (-1160523589/10000000000) (-1128827279/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1861991963/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-914514643/5000000000) := imul_px (-1861991963/10000000000) (-914514643/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-3113989537/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2492386211/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (735789563/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (52138029/250000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp133 rp134 h1 h2
  have hx21r : (69686074077029867609/1638400000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (272275447258733093/6400000000000000) := imul_nn (69686074077029867609/1638400000000000000) (272275447258733093/6400000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2534303/524288) (2539617/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (4955/1024) (2657/524288) (by norm_num) hx21
  have hc21r : (1211123053/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1311686153/10000000000) := cos_encl2 _ (4955/1024) (isub (1211123053/10000000000) (1311686153/10000000000) (imul_nn (1261396503/10000000000) (1261412703/10000000000) pt172.1 hd21.1 (by norm_num)) (imul_nx (-1005469/200000000) (1005469/200000000) pt172.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4963257751/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239200359/1250000000) := sin_encl2 _ (4955/1024) (iadd (-4963257751/5000000000) (-1239200359/1250000000) (imul_py (-4960061441/5000000000) (-2479998873/2500000000) pt172.2 hd21.1 (by norm_num)) (imul_px (-319631/500000000) (319631/500000000) pt172.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1211123053/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1311686153/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4963257751/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1239200359/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (7969547/312500000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (279505721/10000000000) := imul_nn (7969547/312500000) (279505721/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-528807493/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1043750909/5000000000) := imul_px (-528807493/2500000000) (-1043750909/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2858964033/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-221288049/1000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-321825423/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-990329/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp136 rp137 h1 h2
  have hx22r : (70750870714896910597/1638400000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (44229726465116978817/1024000000000000000) := imul_nn (70750870714896910597/1638400000000000000) (44229726465116978817/1024000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5749919/1048576) (5760865/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11241/2048) (5473/1048576) (by norm_num) hx22
  have hc22r : (87121039/125000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7044255491/10000000000) := cos_encl2 _ (11241/2048) (isub (87121039/125000000) (7044255491/10000000000) (imul_nn (3503460791/5000000000) (7007017029/10000000000) pt173.1 hd22.1 (by norm_num)) (imul_nx (-18619231/5000000000) (18619231/5000000000) pt173.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3585558221/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3548936787/5000000000) := sin_encl2 _ (11241/2048) (iadd (-3585558221/5000000000) (-3548936787/5000000000) (imul_py (-17836359/25000000) (-445902901/625000000) pt173.2 hd22.1 (by norm_num)) (imul_px (-18286421/5000000000) (18286421/5000000000) pt173.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (87121039/125000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7044255491/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3585558221/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3548936787/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (143307793/1000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (293201677/2000000000) := imul_nn (143307793/1000000000) (293201677/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-186551241/1250000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-145943593/1000000000) := imul_px (-186551241/1250000000) (-145943593/1000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1425886103/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-149374421/2000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1068030387/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-365354147/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3413641/16777216) := rpow_mid 23 (by norm_num) rp139 rp140 h1 h2
  have hx23r : (35884163554190353567/819200000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (44865786735743042523/1024000000000000000) := imul_nn (35884163554190353567/819200000000000000) (44865786735743042523/1024000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3200561/524288) (3206095/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (12513/2048) (2767/524288) (by norm_num) hx23
  have hc23r : (492046713/500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2464818647/2500000000) := cos_encl2 _ (12513/2048) (isub (492046713/500000000) (2464818647/2500000000) (imul_nn (9850035833/10000000000) (1970034603/2000000000) pt174.1 hd23.1 (by norm_num)) (imul_nx (-9101573/10000000000) (9101573/10000000000) pt174.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-888270541/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1672545853/10000000000) := sin_encl2 _ (12513/2048) (iadd (-888270541/5000000000) (-1672545853/10000000000) (imul_py (-1724555477/10000000000) (-862265729/5000000000) pt174.2 hd23.1 (by norm_num)) (imul_px (-10397121/2000000000) (10397121/2000000000) pt174.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (492046713/500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2464818647/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-888270541/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1672545853/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1977945423/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (2006055353/10000000000) := imul_nn (1977945423/10000000000) (2006055353/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-90367697/2500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-168083859/5000000000) := imul_px (-90367697/2500000000) (-168083859/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (13801483/250000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (78698953/625000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1248765781/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-898792153/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (208791/1048576) := rpow_mid 24 (by norm_num) rp142 rp143 h1 h2
  have hx24r : (72742474122812505889/1638400000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (45474772258461594487/1024000000000000000) := imul_nn (72742474122812505889/1638400000000000000) (45474772258461594487/1024000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (109079/262144) (111849/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (863/2048) (1385/262144) (by norm_num) hx24
  have hc24r : (455174423/500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (285838639/312500000) := cos_encl2 _ (863/2048) (isub (455174423/500000000) (285838639/312500000) (imul_nn (9125098773/10000000000) (1825045227/2000000000) pt175.1 hd24.1 (by norm_num)) (imul_px (-21610313/10000000000) (21610313/10000000000) pt175.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4041993677/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2069237199/5000000000) := sin_encl2 _ (863/2048) (iadd (4041993677/10000000000) (2069237199/5000000000) (imul_nn (4090205493/10000000000) (2045131291/5000000000) pt175.2 hd24.1 (by norm_num)) (imul_px (-6026477/1250000000) (6026477/1250000000) pt175.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (455174423/500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (285838639/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4041993677/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (2069237199/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1790307071/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (910652699/5000000000) := imul_nn (1790307071/10000000000) (910652699/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (15898103/200000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (103005911/1250000000) := imul_nn (15898103/200000000) (103005911/1250000000) hp24 hs24 (by norm_num)
  have hS24 : (2342366391/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1540244323/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-425656603/2500000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-486768509/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3272117/16777216) := rpow_mid 25 (by norm_num) rp145 rp146 h1 h2
  have hx25r : (9209606094423327823/204800000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (46058894178051937591/1024000000000000000) := imul_nn (9209606094423327823/204800000000000000) (46058894178051937591/1024000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1034207/1048576) (1045537/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (2031/2048) (5665/1048576) (by norm_num) hx25
  have hc25r : (67842347/125000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1103580387/2000000000) := cos_encl2 _ (2031/2048) (isub (67842347/125000000) (1103580387/2000000000) (imul_nn (5472604913/10000000000) (2736342391/5000000000) pt176.1 hd25.1 (by norm_num)) (imul_px (-45217153/10000000000) (45217153/10000000000) pt176.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1042485309/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (839913769/1000000000) := sin_encl2 _ (2031/2048) (iadd (1042485309/1250000000) (839913769/1000000000) (imul_nn (523090563/625000000) (4184785577/5000000000) pt176.2 hd25.1 (by norm_num)) (imul_px (-3695817/1250000000) (3695817/1250000000) pt176.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (67842347/125000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (1103580387/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1042485309/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (839913769/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (1045293919/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (538087509/5000000000) := imul_nn (1045293919/10000000000) (538087509/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (1606229151/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1638112141/10000000000) := imul_nn (1606229151/10000000000) (1638112141/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (338766031/1000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (259791479/625000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-96397261/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (664575123/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (400949/2097152) := rpow_mid 26 (by norm_num) rp148 rp149 h1 h2
  have hx26r : (74574571658752071393/1638400000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (46620103362562249729/1024000000000000000) := imul_nn (74574571658752071393/1638400000000000000) (46620103362562249729/1024000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1608457/1048576) (1620215/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3153/2048) (5879/1048576) (by norm_num) hx26
  have hc26r : (256360559/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (73688753/2000000000) := cos_encl2 _ (3153/2048) (isub (256360559/10000000000) (73688753/2000000000) (imul_nn (156199853/5000000000) (156202309/5000000000) pt177.1 hd26.1 (by norm_num)) (imul_px (-56039147/10000000000) (56039147/10000000000) pt177.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (312287823/312500000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9996870521/10000000000) := sin_encl2 _ (3153/2048) (iadd (312287823/312500000) (9996870521/10000000000) (imul_nn (249874047/250000000) (9995118977/10000000000) pt177.2 hd26.1 (by norm_num)) (imul_px (-218943/1250000000) (218943/1250000000) pt177.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (256360559/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (73688753/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (312287823/312500000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9996870521/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (24196499/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (70441799/10000000000) := imul_nn (24196499/5000000000) (70441799/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (1886411129/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1911275501/10000000000) := imul_nn (1886411129/10000000000) (1911275501/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (859013327/2500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4227105463/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (447503467/2500000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (20123833/78125000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1553223/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (196669/1048576) := rpow_mid 27 (by norm_num) rp151 rp152 h1 h2
  have hx27r : (9429801253243932047/204800000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (47160129715668821761/1024000000000000000) := imul_nn (9429801253243932047/204800000000000000) (47160129715668821761/1024000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (1080695/524288) (1086601/524288) hx27r (by norm_num)
  have hd27 := dtrig _ (4233/2048) (2953/524288) (by norm_num) hx27
  have hc27r : (-1202377863/2500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-294398003/625000000) := cos_encl2 _ (4233/2048) (isub (-1202377863/2500000000) (-294398003/625000000) (imul_py (-2379988751/5000000000) (-2379950999/5000000000) pt178.1 hd27.1 (by norm_num)) (imul_px (-990679/200000000) (990679/200000000) pt178.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (547969711/625000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (352851003/400000000) := sin_encl2 _ (4233/2048) (iadd (547969711/625000000) (352851003/400000000) (imul_nn (2198581369/2500000000) (351778599/400000000) pt178.2 hd27.1 (by norm_num)) (imul_nx (-268101/100000000) (268101/100000000) pt178.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-1202377863/2500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-294398003/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (547969711/625000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (352851003/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-902063187/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-872165201/10000000000) := imul_px (-902063187/10000000000) (-872165201/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (1623380963/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1654502247/10000000000) := imul_nn (1623380963/10000000000) (1654502247/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (2533990121/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (1677470131/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3413394831/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4230352871/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1524585/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (772281/4194304) := rpow_mid 28 (by norm_num) rp180 rp181 h1 h2
  have hx28r : (38135414516689295681/819200000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (5960064292013734017/128000000000000000) := imul_nn (38135414516689295681/819200000000000000) (5960064292013734017/128000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (673625/262144) (676519/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (2637/1024) (1447/262144) (by norm_num) hx28
  have hc28r : (-8468015533/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8408648263/10000000000) := cos_encl2 _ (2637/1024) (isub (-8468015533/10000000000) (-8408648263/10000000000) (imul_py (-527399761/625000000) (-421913381/500000000) pt179.1 hd28.1 (by norm_num)) (imul_px (-29619357/10000000000) (29619357/10000000000) pt179.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (5319294139/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2706266769/5000000000) := sin_encl2 _ (2637/1024) (iadd (5319294139/10000000000) (2706266769/5000000000) (imul_nn (1341468241/2500000000) (5365954713/10000000000) pt179.2 hd28.1 (by norm_num)) (imul_nx (-1863153/400000000) (1863153/400000000) pt179.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-8468015533/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-8408648263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (5319294139/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (2706266769/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-1559183003/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1528227211/10000000000) := imul_px (-1559183003/10000000000) (-1528227211/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (966753489/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (996588901/10000000000) := imul_nn (966753489/10000000000) (996588901/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (487403559/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (1826713051/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (27375927/62500000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (1306735443/2500000000) := SI_step 27 hI27 hi28 (by norm_num)
  have e1 := imul_py (-89908533/1000000000) (-237990019/5000000000) hM hS28 (by norm_num)
  have e2 := imul_nn (61192147763/10000000000) (14607873011/2000000000) hT hI28 (by norm_num)
  have e3 := icmul (-10914281021/2500000000) (-10697590477/2500000000) (((28:ℕ)):ℝ) (by positivity) hr28 (by norm_num)
  have hPR : (16635938349/10000000000) ≤ PRe 28 σ t ∧ PRe 28 σ t ≤ (29773023109/10000000000) := iadd (16635938349/10000000000) (29773023109/10000000000) (iadd (60293062433/10000000000) (72563385017/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1702297983/1250000000) (25525817429/10000000000) hT hS28 (by norm_num)
  have f2 := imul_py (-643158851/2500000000) (-267343037/1250000000) hM hI28 (by norm_num)
  have f3 := icmul (6767274423/2500000000) (6976122307/2500000000) (((28:ℕ)):ℝ) (by positivity) hi28 (by norm_num)
  have hPI : (-3036840267/2500000000) ≤ PIm 28 σ t ∧ PIm 28 σ t ≤ (1029355141/10000000000) := isub (-3036840267/2500000000) (1029355141/10000000000) (isub (98482051/62500000) (28098452833/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (131/256) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (186551173/2500000000) (153482077/2000000000) hM hr28 (by norm_num)
  have u2 := imul_nn (6752935977/5000000000) (1740745921/1250000000) hT hi28 (by norm_num)
  have hY := iadd (7126038323/5000000000) (14693377753/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5446862693/2500000000) (-10674924509/5000000000) hT hr28 (by norm_num)
  have v2 := imul_py (-2452543/50000000) (-236023801/5000000000) hM hi28 (by norm_num)
  have hYI := isub (-2131540317/1000000000) (-10429670209/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2518615723/10000000000) (-1239776611/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1955142755509/10000000000) (-977091344073/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1091432571/5000000000) (3275070191/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (37330439491/1250000000) (304842535283/10000000000) hw hr28 (by norm_num)
  have g2 := imul_nn (211029249/10000000000) (326389861/10000000000) hwi hi28 (by norm_num)
  have hZ := iadd (298854545177/10000000000) (38146115643/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-255321689/5000000000) (-33359139/1000000000) hwi hr28 (by norm_num)
  have g4 := imul_py (-97423678501/5000000000) (-18892129319/1000000000) hw hi28 (by norm_num)
  have hZI := isub (47102662453/2500000000) (48628441403/2500000000) g3 g4 (by norm_num)
  have hPR2 : (10178697523/10000000000) ≤ PRe2 28 σ t ∧ PRe2 28 σ t ≤ (4711045127/2000000000) := PRe2_encl 28 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-578472439/5000000000) ≤ PIm2 28 σ t ∧ PIm2 28 σ t ≤ (12265966743/10000000000) := PIm2_encl 28 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10178697523/10000000000)^2 ≤ PRe2 28 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 28 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 28 σ t (65/128) (131/256) (14309/1024) (772281/4194304) (10178697523/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp28.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (57209/4096) ≤ t) (h4 : t ≤ (114445/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57209/4096) ≤ t ∧ t ≤ (114445/8192) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19827128526300315963/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (7932722907928464713/819200000000000000) := imul_nn (19827128526300315963/2048000000000000000) (7932722907928464713/819200000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3563091/1048576) (3565997/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3481/1024) (1453/1048576) (by norm_num) hx2
  have hc2r : (-9673010733/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4832967569/5000000000) := cos_encl2 _ (3481/1024) (isub (-9673010733/10000000000) (-4832967569/5000000000) (imul_py (-4834738789/5000000000) (-9669468293/10000000000) pt75.1 hd2.1 (by norm_num)) (imul_nx (-706631/2000000000) (706631/2000000000) pt75.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-640786159/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2536344413/10000000000) := sin_encl2 _ (3481/1024) (iadd (-640786159/2500000000) (-2536344413/10000000000) (imul_py (-2549745749/10000000000) (-25497433/100000000) pt75.2 hd2.1 (by norm_num)) (imul_nx (-13398887/10000000000) (13398887/10000000000) pt75.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9673010733/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4832967569/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-640786159/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2536344413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6784519253/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-422576387/625000000) := imul_px (-6784519253/10000000000) (-422576387/625000000) hp2 hc2 (by norm_num)
  have hi2 : (-71910203/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-221768353/1250000000) := imul_px (-71910203/400000000) (-221768353/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (3215480747/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (202423613/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-71910203/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-221768353/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31425255211180293101/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (25146136675344718111/1638400000000000000) := imul_nn (31425255211180293101/2048000000000000000) (25146136675344718111/1638400000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (22757/8192) (22787/8192) hx3r (by norm_num)
  have hd3 := dtrig _ (5693/2048) (15/8192) (by norm_num) hx3
  have hc3r : (-9359066903/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9346088627/10000000000) := cos_encl2 _ (5693/2048) (isub (-9359066903/10000000000) (-9346088627/10000000000) (imul_py (-1870517121/2000000000) (-374102797/400000000) pt78.1 hd3.1 (by norm_num)) (imul_px (-3240649/5000000000) (3240649/5000000000) pt78.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3522521849/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (444597247/1250000000) := sin_encl2 _ (5693/2048) (iadd (3522521849/10000000000) (444597247/1250000000) (imul_nn (707929389/2000000000) (44245661/125000000) pt78.2 hd3.1 (by norm_num)) (imul_nx (-2140637/1250000000) (2140637/1250000000) pt78.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9359066903/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9346088627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3522521849/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (444597247/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1333585293/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-21216519/40000000) := imul_px (-1333585293/2500000000) (-21216519/40000000) hp3 hc3 (by norm_num)
  have hi3 : (399823149/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2027239189/10000000000) := imul_nn (399823149/2000000000) (2027239189/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-84754417/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1032675971/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (20136067/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (50618473/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39654257052627234111/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1586544581584676671/81920000000000000) := imul_nn (39654257052627234111/2048000000000000000) (1586544581584676671/81920000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (537737/1048576) (542583/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1055/2048) (2423/1048576) (by norm_num) hx4
  have hc4r : (8690846507/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1089204721/1250000000) := cos_encl2 _ (1055/2048) (isub (8690846507/10000000000) (1089204721/1250000000) (imul_nn (217555763/250000000) (1740450751/2000000000) pt81.1 hd4.1 (by norm_num)) (imul_px (-11384013/10000000000) (11384013/10000000000) pt81.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2453208193/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (309165441/625000000) := sin_encl2 _ (1055/2048) (iadd (2453208193/5000000000) (309165441/625000000) (imul_nn (615815643/1250000000) (2463269149/5000000000) pt81.2 hd4.1 (by norm_num)) (imul_px (-10054379/5000000000) (10054379/5000000000) pt81.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8690846507/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1089204721/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2453208193/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (309165441/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (850461707/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4286612601/10000000000) := imul_nn (850461707/2000000000) (4286612601/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2400640289/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2433468107/10000000000) := imul_nn (2400640289/10000000000) (2433468107/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (213344811/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2221260659/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2602000959/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (335820059/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (92074333532389050903/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (3683842437772448611/163840000000000000) := imul_nn (92074333532389050903/4096000000000000000) (3683842437772448611/163840000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3805835/1048576) (3811701/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7439/2048) (2933/1048576) (by norm_num) hx5
  have hc5r : (-4416532673/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8806666731/10000000000) := cos_encl2 _ (7439/2048) (isub (-4416532673/5000000000) (-8806666731/10000000000) (imul_py (-8819883291/10000000000) (-4409924393/5000000000) pt84.1 hd5.1 (by norm_num)) (imul_nx (-2636411/2000000000) (2636411/2000000000) pt84.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2368691397/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4688023693/10000000000) := sin_encl2 _ (7439/2048) (iadd (-2368691397/5000000000) (-4688023693/10000000000) (imul_py (-2356356231/5000000000) (-188507761/400000000) pt84.2 hd5.1 (by norm_num)) (imul_nx (-6167583/2500000000) (6167583/2500000000) pt84.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4416532673/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8806666731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2368691397/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4688023693/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3876462203/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-768130501/2000000000) := imul_px (-3876462203/10000000000) (-768130501/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1039519387/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-204448181/1000000000) := imul_px (-1039519387/5000000000) (-204448181/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1743014093/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-809695923/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (104592437/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (321039331/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102504767475014365289/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (8202316498236264421/327680000000000000) := imul_nn (102504767475014365289/4096000000000000000) (8202316498236264421/327680000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3238013/524288) (3241347/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12655/2048) (1667/524288) (by norm_num) hx6
  have hc6r : (9942632557/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9949283503/10000000000) := cos_encl2 _ (12655/2048) (isub (9942632557/10000000000) (9949283503/10000000000) (imul_nn (2486483223/2500000000) (155405987/156250000) pt87.1 hd6.1 (by norm_num)) (imul_nx (-660067/2000000000) (660067/2000000000) pt87.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-106961163/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-251589719/2500000000) := sin_encl2 _ (12655/2048) (iadd (-106961163/1000000000) (-251589719/2500000000) (imul_py (-1037987877/10000000000) (-1037982629/10000000000) pt87.2 hd6.1 (by norm_num)) (imul_px (-31623753/10000000000) (31623753/10000000000) pt87.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9942632557/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9949283503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-106961163/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-251589719/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (493374861/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1988691291/5000000000) := imul_nn (493374861/1250000000) (1988691291/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-213797037/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-199750787/5000000000) := imul_px (-213797037/5000000000) (-199750787/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (440796959/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (147374421/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (95368111/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (3790267/156250000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (111323573717251968211/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (11134984350436863339/409600000000000000) := imul_nn (111323573717251968211/4096000000000000000) (11134984350436863339/409600000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1072621/524288) (1076243/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4197/2048) (1811/524288) (by norm_num) hx7
  have hc7r : (-463532211/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2286985093/5000000000) := cos_encl2 _ (4197/2048) (isub (-463532211/1000000000) (-2286985093/5000000000) (imul_py (-1151164971/2500000000) (-1151158103/2500000000) pt90.1 hd7.1 (by norm_num)) (imul_px (-15331113/5000000000) (15331113/5000000000) pt90.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1107601883/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2223169733/2500000000) := sin_encl2 _ (4197/2048) (iadd (1107601883/1250000000) (2223169733/2500000000) (imul_nn (8876720519/10000000000) (8876773477/10000000000) pt90.2 hd7.1 (by norm_num)) (imul_nx (-3181091/2000000000) (3181091/2000000000) pt90.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-463532211/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2286985093/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1107601883/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2223169733/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1712488133/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-419256209/2500000000) := imul_px (-1712488133/10000000000) (-419256209/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (3248776517/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (205333723/625000000) := imul_nn (3248776517/10000000000) (205333723/625000000) hp7 hs7 (by norm_num)
  have hS7 : (245748331/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6809659/100000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (836036157/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (220494791/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (118962771157908247309/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (47596337447530160303/1638400000000000000) := imul_nn (118962771157908247309/4096000000000000000) (47596337447530160303/1638400000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4100877/1048576) (4108531/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8017/2048) (3827/1048576) (by norm_num) hx8
  have hc8r : (-7183967073/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7132950743/10000000000) := cos_encl2 _ (8017/2048) (isub (-7183967073/10000000000) (-7132950743/10000000000) (imul_py (-7158482747/10000000000) (-7158435069/10000000000) pt93.1 hd8.1 (by norm_num)) (imul_nx (-12742163/5000000000) (12742163/5000000000) pt93.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-700868501/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6956385707/10000000000) := sin_encl2 _ (8017/2048) (iadd (-700868501/1000000000) (-6956385707/10000000000) (imul_py (-1745639653/2500000000) (-1396502421/2000000000) pt93.2 hd8.1 (by norm_num)) (imul_nx (-13063199/5000000000) (13063199/5000000000) pt93.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7183967073/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7132950743/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-700868501/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6956385707/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1239385577/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1220627859/5000000000) := imul_px (-1239385577/5000000000) (-1220627859/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2418291461/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-595206563/2500000000) := imul_px (-2418291461/10000000000) (-595206563/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-496818623/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-880144909/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (925853167/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (286772601/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31425255211193565589/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (50292273350669133679/1638400000000000000) := imul_nn (31425255211193565589/1024000000000000000) (50292273350669133679/1638400000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (22757/4096) (22787/4096) hx9r (by norm_num)
  have hd9 := dtrig _ (5693/1024) (15/4096) (by norm_num) hx9
  have hc9r : (7469874487/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7518418257/10000000000) := cos_encl2 _ (5693/1024) (isub (7469874487/10000000000) (7518418257/10000000000) (imul_nn (1498824249/2000000000) (7494171499/10000000000) pt96.1 hd9.1 (by norm_num)) (imul_nx (-12123379/5000000000) (12123379/5000000000) pt96.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6648425789/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3296746219/5000000000) := sin_encl2 _ (5693/1024) (iadd (-6648425789/10000000000) (-3296746219/5000000000) (imul_py (-6620981313/10000000000) (-3310468457/5000000000) pt96.2 hd9.1 (by norm_num)) (imul_px (-6861119/2500000000) (6861119/2500000000) pt96.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7469874487/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7518418257/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6648425789/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3296746219/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (601480891/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (97697381/400000000) := imul_nn (601480891/2500000000) (97697381/400000000) hp9 hc9 (by norm_num)
  have hi9 : (-2159808637/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2123655337/10000000000) := imul_px (-2159808637/10000000000) (-2123655337/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (26165567/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (682144707/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-123395547/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-976564933/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13172859058504282999/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (26351935096780567941/819200000000000000) := imul_nn (13172859058504282999/409600000000000000) (26351935096780567941/819200000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (390135/524288) (394249/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (383/512) (2057/524288) (by norm_num) hx10
  have hc10r : (7303444157/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1839218847/2500000000) := cos_encl2 _ (383/512) (isub (7303444157/10000000000) (1839218847/2500000000) (imul_nn (7330131563/10000000000) (3665093991/5000000000) pt99.1 hd10.1 (by norm_num)) (imul_px (-13343703/5000000000) (13343703/5000000000) pt99.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3386636039/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1707710797/2500000000) := sin_encl2 _ (383/512) (iadd (3386636039/5000000000) (1707710797/2500000000) (imul_nn (212563483/312500000) (680208381/1000000000) pt99.2 hd10.1 (by norm_num)) (imul_px (-14379689/5000000000) (14379689/5000000000) pt99.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7303444157/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1839218847/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3386636039/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1707710797/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1113967453/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2264513299/10000000000) := imul_nn (1113967453/5000000000) (2264513299/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (413240903/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2102595793/10000000000) := imul_nn (413240903/2000000000) (2102595793/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1323291989/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1473329003/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (166449809/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (56301543/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68590595330734200853/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (54885424899102330807/1638400000000000000) := imul_nn (68590595330734200853/2048000000000000000) (54885424899102330807/1638400000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1088197/524288) (1092411/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4259/2048) (2107/524288) (by norm_num) hx11
  have hc11r : (-2453168381/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1209025677/2500000000) := cos_encl2 _ (4259/2048) (isub (-2453168381/5000000000) (-1209025677/2500000000) (imul_py (-1217809851/2500000000) (-2435600033/5000000000) pt102.1 hd11.1 (by norm_num)) (imul_px (-17548679/5000000000) (17548679/5000000000) pt102.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2178420379/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2188226239/2500000000) := sin_encl2 _ (4259/2048) (iadd (2178420379/2500000000) (2188226239/2500000000) (imul_nn (8733257973/10000000000) (8733328499/10000000000) pt102.2 hd11.1 (by norm_num)) (imul_nx (-19576457/10000000000) (19576457/10000000000) pt102.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2453168381/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1209025677/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2178420379/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2188226239/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1438326291/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-702258823/5000000000) := imul_px (-1438326291/10000000000) (-702258823/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (39541523/156250000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2565974153/10000000000) := imul_nn (39541523/156250000) (2565974153/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1208257687/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (38553509/250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3362906517/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3692005013/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (142159024527668087167/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (56877028307017971877/1638400000000000000) := imul_nn (142159024527668087167/4096000000000000000) (56877028307017971877/1638400000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3450633/1048576) (3459319/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1687/512) (4343/1048576) (by norm_num) hx12
  have hc12r : (-4944503307/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-617266897/625000000) := cos_encl2 _ (1687/512) (isub (-4944503307/5000000000) (-617266897/625000000) (imul_py (-9882680867/10000000000) (-9882596099/10000000000) pt105.1 hd12.1 (by norm_num)) (imul_nx (-6325747/10000000000) (6325747/10000000000) pt105.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-392055881/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-92896631/625000000) := sin_encl2 _ (1687/512) (iadd (-392055881/2500000000) (-92896631/625000000) (imul_py (-1527291361/10000000000) (-1527278259/10000000000) pt105.2 hd12.1 (by norm_num)) (imul_nx (-40932163/10000000000) (40932163/10000000000) pt105.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4944503307/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-617266897/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-392055881/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-92896631/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1386390581/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-685614317/2500000000) := imul_px (-1386390581/5000000000) (-685614317/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-219857303/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-25795673/625000000) := imul_px (-219857303/5000000000) (-25795673/625000000) hp12 hs12 (by norm_num)
  have hS12 : (-62580939/400000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-300079227/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2923191911/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (655854849/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (146738187790963408191/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (5870912584295756027/163840000000000000) := imul_nn (146738187790963408191/4096000000000000000) (5870912584295756027/163840000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4622985/1048576) (4631927/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4519/1024) (4471/1048576) (by norm_num) hx13
  have hc13r : (-1494643109/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-581554621/2000000000) := cos_encl2 _ (4519/1024) (isub (-1494643109/5000000000) (-581554621/2000000000) (imul_py (-368567883/1250000000) (-2948516259/10000000000) pt108.1 hd13.1 (by norm_num)) (imul_nx (-20371577/5000000000) (20371577/5000000000) pt108.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-597999653/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9542763129/10000000000) := sin_encl2 _ (4519/1024) (iadd (-597999653/625000000) (-9542763129/10000000000) (imul_py (-477771111/500000000) (-9555335357/10000000000) pt108.2 hd13.1 (by norm_num)) (imul_nx (-3143057/2500000000) (3143057/2500000000) pt108.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1494643109/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-581554621/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-597999653/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9542763129/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-20113239/250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-774788587/10000000000) := imul_px (-20113239/250000000) (-774788587/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1287553917/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2542710073/10000000000) := imul_px (-1287553917/5000000000) (-2542710073/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-473810607/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-395021099/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (348084077/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (184141043/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1887222884623820411/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (7550672902198012891/204800000000000000) := imul_nn (1887222884623820411/51200000000000000) (7550672902198012891/204800000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2854163/524288) (2858733/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5579/1024) (2285/524288) (by norm_num) hx14
  have hc14r : (3339914259/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1686126167/2500000000) := cos_encl2 _ (5579/1024) (isub (3339914259/5000000000) (1686126167/2500000000) (imul_nn (3356067359/5000000000) (1678049617/2500000000) pt111.1 hd14.1 (by norm_num)) (imul_nx (-161531/50000000) (161531/50000000) pt111.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7441837057/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3691629609/5000000000) := sin_encl2 _ (5579/1024) (iadd (-7441837057/10000000000) (-3691629609/5000000000) (imul_py (-3706291669/5000000000) (-7412512937/10000000000) pt111.2 hd14.1 (by norm_num)) (imul_px (-29253719/10000000000) (29253719/10000000000) pt111.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3339914259/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1686126167/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7441837057/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3691629609/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (34262799/200000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (54614139/312500000) := imul_nn (34262799/200000000) (54614139/312500000) hp14 hc14 (by norm_num)
  have hi14 : (-60260841/312500000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-946772533/5000000000) := imul_px (-60260841/312500000) (-946772533/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-131182617/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-227453047/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-316052567/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-578490447/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (154924843954802612639/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (242127191613472451/6400000000000000) := imul_nn (154924843954802612639/4096000000000000000) (242127191613472451/6400000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (130371/1048576) (139965/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (33/256) (4797/1048576) (by norm_num) hx15
  have hc15r : (7928837/8000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4961455867/5000000000) := cos_encl2 _ (33/256) (isub (7928837/8000000) (4961455867/5000000000) (imul_nn (77475993/78125000) (61981443/62500000) pt114.1 hd15.1 (by norm_num)) (imul_px (-2940427/5000000000) (2940427/5000000000) pt114.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (6200569/50000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1330863637/10000000000) := sin_encl2 _ (33/256) (iadd (6200569/50000000) (1330863637/10000000000) (imul_nn (160685249/1250000000) (257099089/2000000000) pt114.2 hd15.1 (by norm_num)) (imul_px (-354439/78125000) (354439/78125000) pt114.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (7928837/8000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4961455867/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (6200569/50000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1330863637/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (613249537/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2482055151/10000000000) := imul_nn (613249537/2500000000) (2482055151/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (153464971/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (332893917/10000000000) := imul_nn (153464971/5000000000) (332893917/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1797085063/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (281825263/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1273332893/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-824086977/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79308514105280955989/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (15865445815841708241/409600000000000000) := imul_nn (79308514105280955989/2048000000000000000) (15865445815841708241/409600000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (537737/524288) (542583/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1055/1024) (2423/524288) (by norm_num) hx16
  have hc16r : (5106162499/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1296367677/2500000000) := cos_encl2 _ (1055/1024) (isub (5106162499/10000000000) (1296367677/2500000000) (imul_nn (2572894563/5000000000) (5145844081/10000000000) pt117.1 hd16.1 (by norm_num)) (imul_px (-39626627/10000000000) (39626627/10000000000) pt117.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8550524163/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2149544707/2500000000) := sin_encl2 _ (1055/1024) (iadd (8550524163/10000000000) (2149544707/2500000000) (imul_nn (8574305711/10000000000) (53589983/62500000) pt117.2 hd16.1 (by norm_num)) (imul_px (-5945387/2500000000) (5945387/2500000000) pt117.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5106162499/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1296367677/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8550524163/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2149544707/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1222418799/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (627462313/5000000000) := imul_nn (1222418799/10000000000) (627462313/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (102350067/500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1040413393/5000000000) := imul_nn (102350067/500000000) (1040413393/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (1509751931/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (350952673/1000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (773668447/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1256739809/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40521325550014571171/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (64849420232123213679/1638400000000000000) := imul_nn (40521325550014571171/1024000000000000000) (64849420232123213679/1638400000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (981501/524288) (986627/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (961/512) (2563/524288) (by norm_num) hx17
  have hc17r : (-61211519/200000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-593463137/2000000000) := cos_encl2 _ (961/512) (isub (-61211519/200000000) (-593463137/2000000000) (imul_py (-120558553/400000000) (-301392781/1000000000) pt120.1 hd17.1 (by norm_num)) (imul_px (-372897/80000000) (372897/80000000) pt120.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4760070779/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4774861613/5000000000) := sin_encl2 _ (961/512) (iadd (4760070779/5000000000) (4774861613/5000000000) (imul_nn (381395017/400000000) (9534989359/10000000000) pt120.2 hd17.1 (by norm_num)) (imul_nx (-14733867/10000000000) (14733867/10000000000) pt120.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-61211519/200000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-593463137/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4760070779/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4774861613/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-718058207/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-43032167/625000000) := imul_px (-718058207/10000000000) (-43032167/625000000) hp17 hc17 (by norm_num)
  have hi17 : (2208985439/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2240511997/10000000000) := imul_nn (2208985439/10000000000) (2240511997/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (460289131/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1410506029/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1491326943/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1748625903/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3822731/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20669409737178483727/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3307885958325290317/81920000000000000) := imul_nn (20669409737178483727/512000000000000000) (3307885958325290317/81920000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1400281/524288) (1405479/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (685/256) (2599/524288) (by norm_num) hx18
  have hc18r : (-1119604919/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-445609963/500000000) := cos_encl2 _ (685/256) (isub (-1119604919/1250000000) (-445609963/500000000) (imul_py (-2233643549/2500000000) (-279202013/312500000) pt123.1 hd18.1 (by norm_num)) (imul_px (-5566289/2500000000) (5566289/2500000000) pt123.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (2223566693/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2267884751/5000000000) := sin_encl2 _ (685/256) (iadd (2223566693/5000000000) (2267884751/5000000000) (imul_nn (89828477/200000000) (2245739519/5000000000) pt123.2 hd18.1 (by norm_num)) (imul_nx (-1384077/312500000) (1384077/312500000) pt123.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1119604919/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-445609963/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (2223566693/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2267884751/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-127552403/625000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-501966507/2500000000) := imul_px (-127552403/625000000) (-501966507/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (250478243/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1033486527/10000000000) := imul_nn (250478243/2500000000) (1033486527/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (260607207/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (81314603/1000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1992283429/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4530738333/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (232401/1048576) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (168448409559079032291/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (8424407974270144213/204800000000000000) := imul_nn (168448409559079032291/4096000000000000000) (8424407974270144213/204800000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1796015/524288) (1801297/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3513/1024) (2641/524288) (by norm_num) hx19
  have hc19r : (-1199931177/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2392652219/2500000000) := cos_encl2 _ (3513/1024) (isub (-1199931177/1250000000) (-2392652219/2500000000) (imul_py (-9585089951/10000000000) (-9584968341/10000000000) pt126.1 hd19.1 (by norm_num)) (imul_nx (-2871893/2000000000) (2871893/2000000000) pt126.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2898905901/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2802303637/10000000000) := sin_encl2 _ (3513/1024) (iadd (-2898905901/10000000000) (-2802303637/10000000000) (imul_py (-2850622853/10000000000) (-570117337/2000000000) pt126.2 hd19.1 (by norm_num)) (imul_nx (-6035381/1250000000) (6035381/1250000000) pt126.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1199931177/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2392652219/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2898905901/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2802303637/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1063786337/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-209692039/1000000000) := imul_px (-1063786337/5000000000) (-209692039/1000000000) hp19 hc19 (by norm_num)
  have hi19 : (-321249309/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-306992361/5000000000) := imul_px (-321249309/5000000000) (-306992361/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1866965467/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-32094359/250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (41775853/125000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3916753611/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1811043/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (171382847637696380241/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (68569316009397808543/1638400000000000000) := imul_nn (171382847637696380241/4096000000000000000) (68569316009397808543/1638400000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1085905/262144) (1088559/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (4247/1024) (1327/262144) (by norm_num) hx20
  have hc20r : (-5396306303/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5310725913/10000000000) := cos_encl2 _ (4247/1024) (isub (-5396306303/10000000000) (-5310725913/10000000000) (imul_py (-1070710081/2000000000) (-5353481811/10000000000) pt129.1 hd20.1 (by norm_num)) (imul_nx (-21377949/5000000000) (21377949/5000000000) pt129.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8473371479/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1052382851/1250000000) := sin_encl2 _ (4247/1024) (iadd (-8473371479/10000000000) (-1052382851/1250000000) (imul_py (-8446271253/10000000000) (-4223081517/5000000000) pt129.2 hd20.1 (by norm_num)) (imul_nx (-13550113/5000000000) (13550113/5000000000) pt129.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5396306303/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5310725913/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8473371479/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1052382851/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1165025563/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-226641783/2000000000) := imul_px (-1165025563/10000000000) (-226641783/2000000000) hp20 hc20 (by norm_num)
  have hi20 : (-365868571/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-898234741/5000000000) := imul_px (-365868571/2000000000) (-898234741/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-303199103/1000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-96679331/400000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (302545077/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2120284129/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1766387/8388608) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (174174084139665415529/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (435537962981699753/10240000000000000) := imul_nn (174174084139665415529/4096000000000000000) (435537962981699753/10240000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5058177/1048576) (5069183/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4945/1024) (5503/1048576) (by norm_num) hx21
  have hc21r : (222467639/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1216601557/10000000000) := cos_encl2 _ (4945/1024) (isub (222467639/2000000000) (1216601557/10000000000) (imul_nn (1164461857/10000000000) (232895579/2000000000) pt132.1 hd21.1 (by norm_num)) (imul_nx (-26061831/5000000000) (26061831/5000000000) pt132.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-621129963/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2481430027/2500000000) := sin_encl2 _ (4945/1024) (iadd (-621129963/625000000) (-2481430027/2500000000) (imul_py (-4965984073/5000000000) (-993183137/1000000000) pt132.2 hd21.1 (by norm_num)) (imul_px (-3055631/5000000000) (3055631/5000000000) pt132.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (222467639/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1216601557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-621129963/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2481430027/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (57863831/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (256179473/10000000000) := imul_nn (57863831/2500000000) (256179473/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2092658791/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2065343777/10000000000) := imul_px (-2092658791/10000000000) (-2065343777/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1400267853/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1080401901/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-289966703/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (858443/156250000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (862417/4194304) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (176835447714121951957/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (70750870714939026357/1638400000000000000) := imul_nn (176835447714121951957/4096000000000000000) (70750870714939026357/1638400000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2869549/524288) (2875091/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (2805/512) (2771/524288) (by norm_num) hx22
  have hc22r : (6895310469/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6971578699/10000000000) := cos_encl2 _ (2805/512) (isub (6895310469/10000000000) (6971578699/10000000000) (imul_nn (6933396163/10000000000) (1386698601/2000000000) pt135.1 hd22.1 (by norm_num)) (imul_nx (-19042847/5000000000) (19042847/5000000000) pt135.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3621330951/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-896158823/1250000000) := sin_encl2 _ (2805/512) (iadd (-3621330951/5000000000) (-896158823/1250000000) (imul_py (-7206016567/10000000000) (-7205915919/10000000000) pt135.2 hd22.1 (by norm_num)) (imul_px (-7329067/2000000000) (7329067/2000000000) pt135.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6895310469/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6971578699/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3621330951/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-896158823/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (280153963/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (143346977/1000000000) := imul_nn (280153963/2000000000) (143346977/1000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1489208877/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-291284863/2000000000) := imul_px (-1489208877/10000000000) (-291284863/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1399765891/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-45458377/625000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2069142283/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1401483963/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3372085/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (89689244299518368527/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (71768327108422845783/1638400000000000000) := imul_nn (89689244299518368527/2048000000000000000) (71768327108422845783/1638400000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3195227/524288) (3200677/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (3123/512) (2725/524288) (by norm_num) hx23
  have hc23r : (4911175677/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9841459967/10000000000) := cos_encl2 _ (3123/512) (isub (4911175677/5000000000) (9841459967/10000000000) (imul_nn (9831839259/10000000000) (4915986031/5000000000) pt138.1 hd23.1 (by norm_num)) (imul_nx (-1897581/2000000000) (1897581/2000000000) pt138.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1876567717/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1774339217/10000000000) := sin_encl2 _ (3123/512) (iadd (-1876567717/10000000000) (-1774339217/10000000000) (imul_py (-456366449/2500000000) (-912720569/5000000000) pt138.2 hd23.1 (by norm_num)) (imul_px (-51101921/10000000000) (51101921/10000000000) pt138.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4911175677/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9841459967/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1876567717/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1774339217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (975088979/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1978054019/10000000000) := imul_nn (975088979/5000000000) (1978054019/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-75434993/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-88071509/2500000000) := imul_px (-75434993/2000000000) (-88071509/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (550412067/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1250719987/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-38223707/156250000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1753769999/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (206215/1048576) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (181813281580321580209/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (72742474122854667427/1638400000000000000) := imul_nn (181813281580321580209/4096000000000000000) (72742474122854667427/1638400000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (425413/1048576) (436795/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (421/1024) (5691/1048576) (by norm_num) hx24
  have hc24r : (9144861501/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9188377187/10000000000) := cos_encl2 _ (421/1024) (isub (9144861501/10000000000) (9188377187/10000000000) (imul_nn (9166551839/10000000000) (9166686849/10000000000) pt141.1 hd24.1 (by norm_num)) (imul_px (-10845169/5000000000) (10845169/5000000000) pt141.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (3946670203/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (809246179/2000000000) := sin_encl2 _ (421/1024) (iadd (3946670203/10000000000) (809246179/2000000000) (imul_nn (1998210559/5000000000) (199823999/500000000) pt141.2 hd24.1 (by norm_num)) (imul_px (-9950183/2000000000) (9950183/2000000000) pt141.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9144861501/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9188377187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (3946670203/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (809246179/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (222031893/1250000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (225875521/1250000000) := imul_nn (222031893/1250000000) (225875521/1250000000) hp24 hc24 (by norm_num)
  have hi24 : (47911423/625000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (159147931/2000000000) := imul_nn (47911423/625000000) (159147931/2000000000) hp24 hs24 (by norm_num)
  have hS24 : (2326667211/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (611544831/2000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-20996681/125000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-119753793/1250000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (6311/32768) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (23018583383103856063/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (73676848755428807011/1638400000000000000) := imul_nn (23018583383103856063/512000000000000000) (73676848755428807011/1638400000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (255701/262144) (258603/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (2009/2048) (1451/262144) (by norm_num) hx25
  have hc25r : (551619103/1000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5608273359/10000000000) := cos_encl2 _ (2009/2048) (isub (551619103/1000000000) (5608273359/10000000000) (imul_nn (556218959/1000000000) (5562274799/10000000000) pt144.1 hd25.1 (by norm_num)) (imul_px (-287491/62500000) (287491/62500000) pt144.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1655877117/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (260659021/312500000) := sin_encl2 _ (2009/2048) (iadd (1655877117/2000000000) (260659021/312500000) (imul_nn (2077543369/2500000000) (8310300781/10000000000) pt144.2 hd25.1 (by norm_num)) (imul_px (-30787891/10000000000) (30787891/10000000000) pt144.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (551619103/1000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5608273359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1655877117/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (260659021/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (524561247/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (1080133459/10000000000) := imul_nn (524561247/5000000000) (1080133459/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (787326763/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1606463947/10000000000) := imul_nn (787326763/5000000000) (1606463947/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (675157941/2000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (2068928807/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-52540477/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (648433603/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (791757/4194304) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26r : (186392444843616901233/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (74574571658794278709/1638400000000000000) := imul_nn (186392444843616901233/4096000000000000000) (74574571658794278709/1638400000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1597189/1048576) (1608955/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3131/2048) (5883/1048576) (by norm_num) hx26
  have hc26r : (7273843/200000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (237904591/5000000000) := cos_encl2 _ (3131/2048) (isub (7273843/200000000) (237904591/5000000000) (imul_nn (209873681/5000000000) (41975397/1000000000) pt147.1 hd26.1 (by norm_num)) (imul_px (-14013803/2500000000) (14013803/2500000000) pt147.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4994337091/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9993541463/10000000000) := sin_encl2 _ (3131/2048) (iadd (4994337091/5000000000) (9993541463/10000000000) (imul_nn (4995514599/5000000000) (9991186447/10000000000) pt147.2 hd26.1 (by norm_num)) (imul_px (-294377/1250000000) (294377/1250000000) pt147.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (7273843/200000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (237904591/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4994337091/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9993541463/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (16946417/2500000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (89818299/10000000000) := imul_nn (16946417/2500000000) (89818299/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (465427257/2500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (377295323/2000000000) := imul_nn (465427257/2500000000) (377295323/2000000000) hp26 hs26 (by norm_num)
  have hS26 : (3443575373/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4227675913/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (878314037/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1267455109/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-12901843/62500000) (-1667981821/10000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (12267448179/5000000000) (35413549793/10000000000) hT hI26 (by norm_num)
  have e3 := icmul (220303421/1250000000) (1167637887/5000000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (12116514423/5000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (18040421873/5000000000) := iadd (12116514423/5000000000) (18040421873/5000000000) (iadd (11235300739/5000000000) (8436391993/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1923862339/400000000) (59062056869/10000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-123774913/1000000000) (-850866723/10000000000) hM hI26 (by norm_num)
  have f3 := icmul (6050554341/1250000000) (4904839199/1000000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (-12620849/1250000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (11895371271/10000000000) := isub (-12620849/1250000000) (11895371271/10000000000) (isub (24473712599/5000000000) (60299805999/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (131/256) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (3/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-2741037/625000000) (-16416841/5000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (26002566353/10000000000) (26354713893/10000000000) hT hi26 (by norm_num)
  have hY := iadd (25958709761/10000000000) (26321880211/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (189353041/2000000000) (1254791899/10000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-23028279/250000000) (-90176531/1000000000) hM hi26 (by norm_num)
  have hYI := isub (369706103/2000000000) (2175923059/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-629425049/2500000000) (-495727539/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1954220835121/10000000000) (-244157623127/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (1636762619/5000000000) (2182865143/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-17552479129/10000000000) (-827519379/625000000) hw hr26 (by norm_num)
  have g2 := imul_nn (152358787/2500000000) (82358481/1000000000) hwi hi26 (by norm_num)
  have hZ := iadd (-16943043981/10000000000) (-6208362627/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (22189809/10000000000) (39212247/10000000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-368659190601/10000000000) (-45455045123/1250000000) hw hi26 (by norm_num)
  have hZI := isub (363662550793/10000000000) (11521825089/312500000) g3 g4 (by norm_num)
  have hPR2 : (11017784111/10000000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (2306169167/1000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-2917903/1250000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (2430566333/2000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11017784111/10000000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 26 σ t (131/256) (33/64) (114445/8192) (791757/4194304) (11017784111/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (114445/8192) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114445/8192) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (7932722907907635723/819200000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (7932722907907635723/819200000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3565299/1048576) (3567885/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3483/1024) (1293/1048576) (by norm_num) hx2
  have hc2r : (-4833823271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9661304441/10000000000) := cos_encl2 _ (3483/1024) (isub (-4833823271/5000000000) (-9661304441/10000000000) (imul_py (-4832239583/5000000000) (-9664471817/10000000000) pt153.1 hd2.1 (by norm_num)) (imul_nx (-197961/625000000) (197961/625000000) pt153.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-51610877/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-127835367/500000000) := sin_encl2 _ (3483/1024) (iadd (-51610877/200000000) (-127835367/500000000) (imul_py (-642156643/2500000000) (-1284312309/5000000000) pt153.2 hd2.1 (by norm_num)) (imul_nx (-5958639/5000000000) (5958639/5000000000) pt153.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4833823271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9661304441/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-51610877/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-127835367/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6780756881/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6757983067/10000000000) := imul_px (-6780756881/10000000000) (-6757983067/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1809958649/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-894195241/5000000000) := imul_px (-1809958649/10000000000) (-894195241/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3219243119/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3242016933/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1809958649/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-894195241/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (12573068337651518621/819200000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (12573068337651518621/819200000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2916267/1048576) (2920533/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1425/512) (2133/1048576) (by norm_num) hx3
  have hc3r : (-9371764623/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2339368687/2500000000) := cos_encl2 _ (1425/512) (isub (-9371764623/10000000000) (-2339368687/2500000000) (imul_py (-4682314687/5000000000) (-9364609997/10000000000) pt154.1 hd3.1 (by norm_num)) (imul_px (-7135249/10000000000) (7135249/10000000000) pt154.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3488608751/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (220419677/625000000) := sin_encl2 _ (1425/512) (iadd (3488608751/10000000000) (220419677/625000000) (imul_nn (1753829081/5000000000) (3507665421/10000000000) pt154.2 hd3.1 (by norm_num)) (imul_nx (-19049411/10000000000) (19049411/10000000000) pt154.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9371764623/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2339368687/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3488608751/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (220419677/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5341578429/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5310591647/10000000000) := imul_px (-5341578429/10000000000) (-5310591647/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (30935457/156250000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2010104247/10000000000) := imul_nn (30935457/156250000) (2010104247/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-212233531/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1034287357/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (169910599/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (44342753/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (15865445815825914831/819200000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (15865445815825914831/819200000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (271081/524288) (273687/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (133/256) (1303/524288) (by norm_num) hx4
  have hc4r : (8668154431/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8692858697/10000000000) := cos_encl2 _ (133/256) (isub (8668154431/10000000000) (8692858697/10000000000) (imul_nn (8680493159/10000000000) (8680519969/10000000000) pt155.1 hd4.1 (by norm_num)) (imul_px (-1542341/1250000000) (1542341/1250000000) pt155.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (988628823/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4986306413/10000000000) := sin_encl2 _ (133/256) (iadd (988628823/2000000000) (4986306413/10000000000) (imul_nn (4964717597/10000000000) (4964732931/10000000000) pt155.2 hd4.1 (by norm_num)) (imul_px (-10786741/5000000000) (10786741/5000000000) pt155.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8668154431/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8692858697/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (988628823/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4986306413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4241205623/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1069097621/2500000000) := imul_nn (4241205623/10000000000) (1069097621/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (2418610649/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (306622281/1250000000) := imul_nn (2418610649/10000000000) (306622281/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (2118870313/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (220781577/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (80891289/312500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2674692013/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (36838424377682759463/1638400000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (36838424377682759463/1638400000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3811397/1048576) (3817403/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3725/1024) (3003/1048576) (by norm_num) hx5
  have hc5r : (-2202018977/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8780775569/10000000000) := cos_encl2 _ (3725/1024) (isub (-2202018977/2500000000) (-8780775569/10000000000) (imul_py (-2198610943/2500000000) (-1758881541/2000000000) pt156.1 hd5.1 (by norm_num)) (imul_nx (-1704017/1250000000) (1704017/1250000000) pt156.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-18692199/39062500) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-591851361/1250000000) := sin_encl2 _ (3725/1024) (iadd (-18692199/39062500) (-591851361/1250000000) (imul_py (-4760016677/10000000000) (-951999431/2000000000) pt156.2 hd5.1 (by norm_num)) (imul_nx (-25186267/10000000000) (25186267/10000000000) pt156.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2202018977/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8780775569/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-18692199/39062500) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-591851361/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1932747693/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3829361177/10000000000) := imul_px (-1932747693/5000000000) (-3829361177/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1050012517/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-516221513/2500000000) := imul_px (-1050012517/5000000000) (-516221513/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-1746625073/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1621545407/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (244248107/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (609805961/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (41011582491139572569/1638400000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (41011582491139572569/1638400000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3241109/524288) (3244395/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12667/2048) (1643/524288) (by norm_num) hx6
  have hc6r : (1989755071/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9954964497/10000000000) := cos_encl2 _ (12667/2048) (isub (1989755071/2000000000) (9954964497/10000000000) (imul_nn (2487961373/2500000000) (248797359/250000000) pt157.1 hd6.1 (by norm_num)) (imul_nx (-3070137/10000000000) (3070137/10000000000) pt157.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1010880133/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-948501349/10000000000) := sin_encl2 _ (12667/2048) (iadd (-1010880133/10000000000) (-948501349/10000000000) (imul_py (-979693147/10000000000) (-195937667/2000000000) pt157.2 hd6.1 (by norm_num)) (imul_px (-15593493/5000000000) (15593493/5000000000) pt157.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1989755071/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9954964497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1010880133/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-948501349/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3949437439/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3979653649/10000000000) := imul_nn (3949437439/10000000000) (3979653649/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-80823047/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-376533453/10000000000) := imul_px (-80823047/2000000000) (-376533453/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1101406183/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1179054121/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (84380979/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (58318127/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (44539937401705680931/1638400000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (44539937401705680931/1638400000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2151967/1048576) (2159073/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2105/1024) (3553/1048576) (by norm_num) hx7
  have hc7r : (-4690891903/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4630908229/10000000000) := cos_encl2 _ (2105/1024) (isub (-4690891903/10000000000) (-4630908229/10000000000) (imul_py (-932182689/2000000000) (-4660886687/10000000000) pt158.1 hd7.1 (by norm_num)) (imul_px (-14989229/5000000000) (14989229/5000000000) pt158.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2207880547/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8863159103/10000000000) := sin_encl2 _ (2105/1024) (iadd (2207880547/2500000000) (8863159103/10000000000) (imul_nn (35389261/40000000) (8847366041/10000000000) pt158.2 hd7.1 (by norm_num)) (imul_nx (-7896531/5000000000) (7896531/5000000000) pt158.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4690891903/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4630908229/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2207880547/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8863159103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-866509007/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-212237613/1250000000) := imul_px (-866509007/5000000000) (-212237613/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (3238036421/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (818608417/2500000000) := imul_nn (3238036421/10000000000) (818608417/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (29362147/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (330103669/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (16612087/50000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (54807909/156250000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (47596337447488364989/1638400000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (47596337447488364989/1638400000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4108063/1048576) (4115681/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8031/2048) (3809/1048576) (by norm_num) hx8
  have hc8r : (-3568062577/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1416998997/2000000000) := cos_encl2 _ (8031/2048) (isub (-3568062577/5000000000) (-1416998997/2000000000) (imul_py (-7110583527/10000000000) (-1777634153/2500000000) pt159.1 hd8.1 (by norm_num)) (imul_nx (-25541627/10000000000) (25541627/10000000000) pt159.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7057159543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1401090823/2000000000) := sin_encl2 _ (8031/2048) (iadd (-7057159543/10000000000) (-1401090823/2000000000) (imul_py (-281253201/400000000) (-7031283633/10000000000) pt159.2 hd8.1 (by norm_num)) (imul_nx (-12914759/5000000000) (12914759/5000000000) pt159.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3568062577/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1416998997/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7057159543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1401090823/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2462263677/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2424842837/10000000000) := imul_px (-2462263677/10000000000) (-2424842837/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-4755893/19531250) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2397619937/10000000000) := imul_px (-4755893/19531250) (-2397619937/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-79698773/400000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1764635499/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (110925023/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1110086239/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (12573068337656828869/409600000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (12573068337656828869/409600000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2916731/524288) (2920581/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11401/2048) (1925/524288) (by norm_num) hx9
  have hc9r : (3759152507/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7566571291/10000000000) := cos_encl2 _ (11401/2048) (isub (3759152507/5000000000) (7566571291/10000000000) (imul_nn (1885603183/2500000000) (7542463573/10000000000) pt160.1 hd9.1 (by norm_num)) (imul_nx (-12053859/5000000000) (12053859/5000000000) pt160.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6593608523/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1634544437/2500000000) := sin_encl2 _ (11401/2048) (iadd (-6593608523/10000000000) (-1634544437/2500000000) (imul_py (-1313183053/2000000000) (-3282935503/5000000000) pt160.2 hd9.1 (by norm_num)) (imul_px (-13846629/5000000000) (13846629/5000000000) pt160.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3759152507/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7566571291/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6593608523/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1634544437/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2421522239/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2458077527/10000000000) := imul_nn (2421522239/10000000000) (2458077527/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2142000691/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2105839387/10000000000) := imul_px (-2142000691/10000000000) (-2105839387/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (214526457/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (173360507/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1254600507/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-248938287/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (5270387019351929479/163840000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (5270387019351929479/163840000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (394243/524288) (398333/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (387/512) (2045/524288) (by norm_num) hx10
  have hc10r : (7250013909/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3651788911/5000000000) := cos_encl2 _ (387/512) (isub (7250013909/10000000000) (3651788911/5000000000) (imul_nn (7276768187/10000000000) (909602943/1250000000) pt161.1 hd10.1 (by norm_num)) (imul_px (-13377139/5000000000) (13377139/5000000000) pt161.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3415353553/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6887526193/10000000000) := sin_encl2 _ (387/512) (iadd (3415353553/5000000000) (6887526193/10000000000) (imul_nn (10717329/15625000) (6859142739/10000000000) pt161.2 hd10.1 (by norm_num)) (imul_px (-14191727/5000000000) (14191727/5000000000) pt161.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7250013909/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3651788911/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3415353553/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6887526193/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (552908967/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1124053911/5000000000) := imul_nn (552908967/2500000000) (1124053911/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1041862611/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2120043339/10000000000) := imul_nn (1041862611/5000000000) (2120043339/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1320344391/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (58830997/200000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (165824943/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1124290191/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (27442712449530233413/819200000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (27442712449530233413/819200000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (546155/262144) (548245/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4275/2048) (1045/262144) (by norm_num) hx11
  have hc11r : (-2486990297/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4904618523/10000000000) := cos_encl2 _ (4275/2048) (isub (-2486990297/5000000000) (-4904618523/10000000000) (imul_py (-2469659591/5000000000) (-987855987/2000000000) pt162.1 hd11.1 (by norm_num)) (imul_px (-8665353/2500000000) (8665353/2500000000) pt162.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1084405853/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2178673927/2500000000) := sin_encl2 _ (4275/2048) (iadd (1084405853/1250000000) (2178673927/2500000000) (imul_nn (4347468361/5000000000) (869500581/1000000000) pt162.2 hd11.1 (by norm_num)) (imul_nx (-9844949/5000000000) (9844949/5000000000) pt162.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2486990297/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4904618523/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1084405853/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2178673927/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1423981/9765625) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-712208123/5000000000) := imul_px (-1423981/9765625) (-712208123/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (78734223/312500000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (51095457/200000000) := imul_nn (78734223/312500000) (51095457/200000000) hp11 hs11 (by norm_num)
  have hS11 : (591266119/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (379283401/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3348619851/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3679063041/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (56877028306976085007/1638400000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35556529251829269937/1024000000000000000) := imul_nn (56877028306976085007/1638400000000000000) (35556529251829269937/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3459307/1048576) (3468053/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6765/2048) (4373/1048576) (by norm_num) hx12
  have hc12r : (-4938187083/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-38526819/39062500) := cos_encl2 _ (6765/2048) (isub (-4938187083/5000000000) (-38526819/39062500) (imul_py (-986966283/1000000000) (-9869577/10000000) pt163.1 hd12.1 (by norm_num)) (imul_nx (-838917/1250000000) (838917/1250000000) pt163.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-206304049/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-39202429/250000000) := sin_encl2 _ (6765/2048) (iadd (-206304049/1250000000) (-39202429/250000000) (imul_py (-804635887/5000000000) (-804628889/5000000000) pt163.2 hd12.1 (by norm_num)) (imul_nx (-20580309/5000000000) (20580309/5000000000) pt163.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4938187083/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-38526819/39062500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-206304049/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-39202429/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1384619573/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-547747007/2000000000) := imul_px (-1384619573/5000000000) (-547747007/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-115691293/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-108857881/2500000000) := imul_px (-115691293/2500000000) (-108857881/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-396676727/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1221601431/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2885854679/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3243631517/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (58709125842915650511/1638400000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3670186035592991087/102400000000000000) := imul_nn (58709125842915650511/1638400000000000000) (3670186035592991087/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2315797/524288) (2320363/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9055/2048) (2283/524288) (by norm_num) hx13
  have hc13r : (-727709733/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2827383713/10000000000) := cos_encl2 _ (9055/2048) (isub (-727709733/2500000000) (-2827383713/10000000000) (imul_py (-717281231/2500000000) (-2869097721/10000000000) pt164.1 hd13.1 (by norm_num)) (imul_nx (-5214251/1250000000) (5214251/1250000000) pt164.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9592061493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1195872949/1250000000) := sin_encl2 _ (9055/2048) (iadd (-9592061493/10000000000) (-1195872949/1250000000) (imul_py (-4789783977/5000000000) (-9579477131/10000000000) pt164.2 hd13.1 (by norm_num)) (imul_nx (-12493539/10000000000) (12493539/10000000000) pt164.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-727709733/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2827383713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9592061493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1195872949/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-783416439/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-753368489/10000000000) := imul_px (-783416439/10000000000) (-753368489/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1290792591/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2549163719/10000000000) := imul_px (-1290792591/5000000000) (-2549163719/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2370123347/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-6171781/31250000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (304269497/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (347233899/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (755067290219277131/20480000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4720283916184689871/128000000000000000) := imul_nn (755067290219277131/20480000000000000) (4720283916184689871/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5717455/1048576) (5726769/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (1397/256) (4657/1048576) (by norm_num) hx14
  have hc14r : (1348872651/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6809745983/10000000000) := cos_encl2 _ (1397/256) (isub (1348872651/2000000000) (6809745983/10000000000) (imul_nn (6777021199/10000000000) (6777088039/10000000000) pt165.1 hd14.1 (by norm_num)) (imul_nx (-4082243/1250000000) (4082243/1250000000) pt165.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1845850671/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7323132523/10000000000) := sin_encl2 _ (1397/256) (iadd (-1845850671/2500000000) (-7323132523/10000000000) (imul_py (-1470660773/2000000000) (-3676615671/5000000000) pt165.2 hd14.1 (by norm_num)) (imul_px (-30098819/10000000000) (30098819/10000000000) pt165.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1348872651/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6809745983/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1845850671/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7323132523/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (172969083/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (110284871/625000000) := imul_nn (172969083/1000000000) (110284871/625000000) hp14 hc14 (by norm_num)
  have hi14 : (-382641051/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1878124693/10000000000) := imul_px (-382641051/2000000000) (-1878124693/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-640432517/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-13150749/625000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-804467879/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-236731379/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (61984561053006991919/1638400000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (151365196592126231/4000000000000000) := imul_nn (61984561053006991919/1638400000000000000) (151365196592126231/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (139665/1048576) (149103/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (141/1024) (4719/1048576) (by norm_num) hx15
  have hc15r : (9899072121/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2477881739/2500000000) := cos_encl2 _ (141/1024) (isub (9899072121/10000000000) (2477881739/2500000000) (imul_nn (9905249383/10000000000) (4952674847/5000000000) pt166.1 hd15.1 (by norm_num)) (imul_px (-3088631/5000000000) (3088631/5000000000) pt166.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1328014247/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (283436801/2000000000) := sin_encl2 _ (141/1024) (iadd (1328014247/10000000000) (283436801/2000000000) (imul_nn (54903687/400000000) (1372606077/10000000000) pt166.2 hd15.1 (by norm_num)) (imul_px (-5572241/1250000000) (5572241/1250000000) pt166.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9899072121/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2477881739/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1328014247/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (283436801/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1225017267/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1239603717/5000000000) := imul_nn (1225017267/5000000000) (1239603717/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (328685429/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (177242777/5000000000) := imul_nn (328685429/10000000000) (177242777/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1809602017/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (45375909/200000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1280250329/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-829171341/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (31730891631662427269/819200000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9918243006635458221/256000000000000000) := imul_nn (31730891631662427269/819200000000000000) (9918243006635458221/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1085153/1048576) (1094943/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2129/2048) (4895/1048576) (by norm_num) hx16
  have hc16r : (5025772497/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2553162293/5000000000) := cos_encl2 _ (2129/2048) (isub (5025772497/10000000000) (2553162293/5000000000) (imul_nn (253301047/500000000) (5066076143/10000000000) pt167.1 hd16.1 (by norm_num)) (imul_px (-40248443/10000000000) (40248443/10000000000) pt167.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8598023783/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1729083401/2000000000) := sin_encl2 _ (2129/2048) (iadd (8598023783/10000000000) (1729083401/2000000000) (imul_nn (8621673421/10000000000) (8621767367/10000000000) pt167.2 hd16.1 (by norm_num)) (imul_px (-11824819/5000000000) (11824819/5000000000) pt167.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5025772497/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2553162293/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8598023783/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1729083401/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1203173377/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1235770643/10000000000) := imul_nn (1203173377/10000000000) (1235770643/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (2058372781/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (523064699/2500000000) := imul_nn (2058372781/10000000000) (523064699/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (1506387697/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3504566093/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (194530613/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (252617491/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (16212355058020303091/409600000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40540449740113201299/1024000000000000000) := imul_nn (16212355058020303091/409600000000000000) (40540449740113201299/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (246655/131072) (247937/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (483/256) (641/131072) (by norm_num) hx17
  have hc17r : (-3153417909/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-382551557/1250000000) := cos_encl2 _ (483/256) (isub (-3153417909/10000000000) (-382551557/1250000000) (imul_py (-606823/1953125) (-621379321/2000000000) pt168.1 hd17.1 (by norm_num)) (imul_px (-46484149/10000000000) (46484149/10000000000) pt168.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (474489699/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4760148103/5000000000) := sin_encl2 _ (483/256) (iadd (474489699/500000000) (4760148103/5000000000) (imul_nn (475249413/500000000) (4752550963/5000000000) pt168.2 hd17.1 (by norm_num)) (imul_nx (-379857/250000000) (379857/250000000) pt168.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3153417909/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-382551557/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (474489699/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4760148103/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-739840359/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-710116179/10000000000) := imul_px (-739840359/10000000000) (-710116179/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (440388761/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (446721593/2000000000) := imul_nn (440388761/2000000000) (446721593/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (454587007/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1397224957/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2980066257/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (174834771/500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3822731/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (8269714895807972767/204800000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2067916474187451577/51200000000000000) := imul_nn (8269714895807972767/204800000000000000) (2067916474187451577/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1405211/524288) (1410277/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5499/2048) (2533/524288) (by norm_num) hx18
  have hc18r : (-1799431291/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2238613747/2500000000) := cos_encl2 _ (5499/2048) (isub (-1799431291/2000000000) (-2238613747/2500000000) (imul_py (-89758581/100000000) (-8975753343/10000000000) pt169.1 hd18.1 (by norm_num)) (imul_px (-4259671/2000000000) (4259671/2000000000) pt169.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4364981183/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2225881507/5000000000) := sin_encl2 _ (5499/2048) (iadd (4364981183/10000000000) (2225881507/5000000000) (imul_nn (4408346373/10000000000) (4305076/9765625) pt169.2 hd18.1 (by norm_num)) (imul_nx (-4336519/1000000000) (4336519/1000000000) pt169.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1799431291/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2238613747/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4364981183/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2225881507/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1025012401/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-403477199/2000000000) := imul_px (-1025012401/5000000000) (-403477199/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (245851141/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (253586359/2500000000) := imul_nn (245851141/2500000000) (253586359/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (222910233/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (777063919/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3963470821/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (563880107/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (232401/1048576) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (67395263794119106611/1638400000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5266497169113176353/128000000000000000) := imul_nn (67395263794119106611/1638400000000000000) (5266497169113176353/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1801167/524288) (1806385/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3523/1024) (2609/524288) (by norm_num) hx19
  have hc19r : (-149553841/156250000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4771013153/5000000000) := cos_encl2 _ (3523/1024) (isub (-149553841/156250000) (-4771013153/5000000000) (imul_py (-955679523/1000000000) (-95566769/100000000) pt170.1 hd19.1 (by norm_num)) (imul_nx (-7325297/5000000000) (7325297/5000000000) pt170.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2991647051/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2896496159/10000000000) := sin_encl2 _ (3523/1024) (iadd (-2991647051/10000000000) (-2896496159/10000000000) (imul_py (-368011229/1250000000) (-1472026689/5000000000) pt170.2 hd19.1 (by norm_num)) (imul_nx (-47557219/10000000000) (47557219/10000000000) pt170.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-149553841/156250000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4771013153/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2991647051/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2896496159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1060683051/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2090657949/10000000000) := imul_px (-1060683051/5000000000) (-2090657949/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-66305329/1000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-19831947/312500000) := imul_px (-66305329/1000000000) (-19831947/312500000) hp19 hs19 (by norm_num)
  have hS19 : (-1898455869/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-131359403/1000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3300417531/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (484552319/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1811043/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (68569316009355738561/1638400000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (42865933102296878083/1024000000000000000) := imul_nn (68569316009355738561/1638400000000000000) (42865933102296878083/1024000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4353973/1048576) (4364363/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4257/1024) (5195/1048576) (by norm_num) hx20
  have hc20r : (-664114503/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5228645933/10000000000) := cos_encl2 _ (4257/1024) (isub (-664114503/1250000000) (-5228645933/10000000000) (imul_py (-5270813323/10000000000) (-2635374317/5000000000) pt171.1 hd20.1 (by norm_num)) (imul_nx (-42102701/10000000000) (42102701/10000000000) pt171.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8524261833/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-66186959/78125000) := sin_encl2 _ (4257/1024) (iadd (-8524261833/10000000000) (-66186959/78125000) (imul_py (-8498148441/10000000000) (-531127759/625000000) pt171.2 hd20.1 (by norm_num)) (imul_nx (-1632087/625000000) (1632087/625000000) pt171.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-664114503/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5228645933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8524261833/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-66186959/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1147022173/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1115694593/10000000000) := imul_px (-1147022173/10000000000) (-1115694593/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-920164867/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-903875253/5000000000) := imul_px (-920164867/5000000000) (-903875253/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1522739021/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2429288623/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1460087797/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1034334023/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1766387/8388608) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (69686074077029867609/1638400000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (272275447258733093/6400000000000000) := imul_nn (69686074077029867609/1638400000000000000) (272275447258733093/6400000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2534303/524288) (2539617/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (4955/1024) (2657/524288) (by norm_num) hx21
  have hc21r : (1211123053/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1311686153/10000000000) := cos_encl2 _ (4955/1024) (isub (1211123053/10000000000) (1311686153/10000000000) (imul_nn (1261396503/10000000000) (1261412703/10000000000) pt172.1 hd21.1 (by norm_num)) (imul_nx (-1005469/200000000) (1005469/200000000) pt172.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4963257751/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239200359/1250000000) := sin_encl2 _ (4955/1024) (iadd (-4963257751/5000000000) (-1239200359/1250000000) (imul_py (-4960061441/5000000000) (-2479998873/2500000000) pt172.2 hd21.1 (by norm_num)) (imul_px (-319631/500000000) (319631/500000000) pt172.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1211123053/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1311686153/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4963257751/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1239200359/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (252010477/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (69050353/2500000000) := imul_nn (252010477/10000000000) (69050353/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-1045111891/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2062822423/10000000000) := imul_px (-1045111891/5000000000) (-2062822423/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-558693513/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2153087211/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-126027197/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (5845623/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (862417/4194304) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (70750870714896910597/1638400000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (44229726465116978817/1024000000000000000) := imul_nn (70750870714896910597/1638400000000000000) (44229726465116978817/1024000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5749919/1048576) (5760865/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11241/2048) (5473/1048576) (by norm_num) hx22
  have hc22r : (87121039/125000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7044255491/10000000000) := cos_encl2 _ (11241/2048) (isub (87121039/125000000) (7044255491/10000000000) (imul_nn (3503460791/5000000000) (7007017029/10000000000) pt173.1 hd22.1 (by norm_num)) (imul_nx (-18619231/5000000000) (18619231/5000000000) pt173.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3585558221/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3548936787/5000000000) := sin_encl2 _ (11241/2048) (iadd (-3585558221/5000000000) (-3548936787/5000000000) (imul_py (-17836359/25000000) (-445902901/625000000) pt173.2 hd22.1 (by norm_num)) (imul_px (-18286421/5000000000) (18286421/5000000000) pt173.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (87121039/125000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7044255491/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3585558221/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3548936787/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (353969621/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (724206649/5000000000) := imul_nn (353969621/2500000000) (724206649/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1474497969/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-720960071/5000000000) := imul_px (-1474497969/10000000000) (-720960071/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1377589081/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-704673913/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1052316977/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1436074519/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3372085/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (35884163554190353567/819200000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (44865786735743042523/1024000000000000000) := imul_nn (35884163554190353567/819200000000000000) (44865786735743042523/1024000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3200561/524288) (3206095/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (12513/2048) (2767/524288) (by norm_num) hx23
  have hc23r : (492046713/500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2464818647/2500000000) := cos_encl2 _ (12513/2048) (isub (492046713/500000000) (2464818647/2500000000) (imul_nn (9850035833/10000000000) (1970034603/2000000000) pt174.1 hd23.1 (by norm_num)) (imul_nx (-9101573/10000000000) (9101573/10000000000) pt174.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-888270541/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1672545853/10000000000) := sin_encl2 _ (12513/2048) (iadd (-888270541/5000000000) (-1672545853/10000000000) (imul_py (-1724555477/10000000000) (-862265729/5000000000) pt174.2 hd23.1 (by norm_num)) (imul_px (-10397121/2000000000) (10397121/2000000000) pt174.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (492046713/500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2464818647/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-888270541/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1672545853/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (781547/4000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (990817307/5000000000) := imul_nn (781547/4000000) (990817307/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-357070419/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-332075481/10000000000) := imul_px (-357070419/10000000000) (-332075481/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (576278419/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1276960701/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2461704373/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-35363/200000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (206215/1048576) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (72742474122812505889/1638400000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (45474772258461594487/1024000000000000000) := imul_nn (72742474122812505889/1638400000000000000) (45474772258461594487/1024000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (109079/262144) (111849/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (863/2048) (1385/262144) (by norm_num) hx24
  have hc24r : (455174423/500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (285838639/312500000) := cos_encl2 _ (863/2048) (isub (455174423/500000000) (285838639/312500000) (imul_nn (9125098773/10000000000) (1825045227/2000000000) pt175.1 hd24.1 (by norm_num)) (imul_px (-21610313/10000000000) (21610313/10000000000) pt175.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4041993677/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2069237199/5000000000) := sin_encl2 _ (863/2048) (iadd (4041993677/10000000000) (2069237199/5000000000) (imul_nn (4090205493/10000000000) (2045131291/5000000000) pt175.2 hd24.1 (by norm_num)) (imul_px (-6026477/1250000000) (6026477/1250000000) pt175.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (455174423/500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (285838639/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4041993677/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (2069237199/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (884109519/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (359766937/2000000000) := imul_nn (884109519/5000000000) (359766937/2000000000) hp24 hc24 (by norm_num)
  have hi24 : (392548977/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (406940221/5000000000) := imul_nn (392548977/5000000000) (406940221/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (2344497457/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1537897693/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1676606419/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-477134779/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (6311/32768) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (9209606094423327823/204800000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (46058894178051937591/1024000000000000000) := imul_nn (9209606094423327823/204800000000000000) (46058894178051937591/1024000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1034207/1048576) (1045537/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (2031/2048) (5665/1048576) (by norm_num) hx25
  have hc25r : (67842347/125000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1103580387/2000000000) := cos_encl2 _ (2031/2048) (isub (67842347/125000000) (1103580387/2000000000) (imul_nn (5472604913/10000000000) (2736342391/5000000000) pt176.1 hd25.1 (by norm_num)) (imul_px (-45217153/10000000000) (45217153/10000000000) pt176.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1042485309/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (839913769/1000000000) := sin_encl2 _ (2031/2048) (iadd (1042485309/1250000000) (839913769/1000000000) (imul_nn (523090563/625000000) (4184785577/5000000000) pt176.2 hd25.1 (by norm_num)) (imul_px (-3695817/1250000000) (3695817/1250000000) pt176.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (67842347/125000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (1103580387/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1042485309/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (839913769/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (103223303/1000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (212545649/2000000000) := imul_nn (103223303/1000000000) (212545649/2000000000) hp25 hc25 (by norm_num)
  have hi25 : (99134963/625000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1617643981/10000000000) := imul_nn (99134963/625000000) (1617643981/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (3376730487/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4138523631/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-90447011/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (663374423/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (791757/4194304) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26r : (74574571658752071393/1638400000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (46620103362562249729/1024000000000000000) := imul_nn (74574571658752071393/1638400000000000000) (46620103362562249729/1024000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1608457/1048576) (1620215/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3153/2048) (5879/1048576) (by norm_num) hx26
  have hc26r : (256360559/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (73688753/2000000000) := cos_encl2 _ (3153/2048) (isub (256360559/10000000000) (73688753/2000000000) (imul_nn (156199853/5000000000) (156202309/5000000000) pt177.1 hd26.1 (by norm_num)) (imul_px (-56039147/10000000000) (56039147/10000000000) pt177.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (312287823/312500000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9996870521/10000000000) := sin_encl2 _ (3153/2048) (iadd (312287823/312500000) (9996870521/10000000000) (imul_nn (249874047/250000000) (9995118977/10000000000) pt177.2 hd26.1 (by norm_num)) (imul_px (-218943/1250000000) (218943/1250000000) pt177.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (256360559/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (73688753/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (312287823/312500000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9996870521/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (373289/78125000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (2782039/400000000) := imul_nn (373289/78125000) (2782039/400000000) hp26 hc26 (by norm_num)
  have hi26 : (372510897/2000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1887105039/10000000000) := imul_nn (372510897/2000000000) (1887105039/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (3424511479/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (2104037303/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (886053737/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1275239731/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3106451/16777216) := rpow_mid 27 (by norm_num) rp182 rp183 h1 h2
  have hx27r : (9429801253243932047/204800000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (47160129715668821761/1024000000000000000) := imul_nn (9429801253243932047/204800000000000000) (47160129715668821761/1024000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (1080695/524288) (1086601/524288) hx27r (by norm_num)
  have hd27 := dtrig _ (4233/2048) (2953/524288) (by norm_num) hx27
  have hc27r : (-1202377863/2500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-294398003/625000000) := cos_encl2 _ (4233/2048) (isub (-1202377863/2500000000) (-294398003/625000000) (imul_py (-2379988751/5000000000) (-2379950999/5000000000) pt178.1 hd27.1 (by norm_num)) (imul_px (-990679/200000000) (990679/200000000) pt178.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (547969711/625000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (352851003/400000000) := sin_encl2 _ (4233/2048) (iadd (547969711/625000000) (352851003/400000000) (imul_nn (2198581369/2500000000) (351778599/400000000) pt178.2 hd27.1 (by norm_num)) (imul_nx (-268101/100000000) (268101/100000000) pt178.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-1202377863/2500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-294398003/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (547969711/625000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (352851003/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-890523891/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-861008649/10000000000) := imul_px (-890523891/10000000000) (-861008649/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (1602615017/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (25520901/156250000) := imul_nn (1602615017/10000000000) (25520901/156250000) hp27 hs27 (by norm_num)
  have hS27 : (633496897/2500000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3347065957/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3374722491/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (2091908563/5000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1504869/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3049175/16777216) := rpow_mid 28 (by norm_num) rp184 rp185 h1 h2
  have hx28r : (38135414516689295681/819200000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (5960064292013734017/128000000000000000) := imul_nn (38135414516689295681/819200000000000000) (5960064292013734017/128000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (673625/262144) (676519/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (2637/1024) (1447/262144) (by norm_num) hx28
  have hc28r : (-8468015533/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8408648263/10000000000) := cos_encl2 _ (2637/1024) (isub (-8468015533/10000000000) (-8408648263/10000000000) (imul_py (-527399761/625000000) (-421913381/500000000) pt179.1 hd28.1 (by norm_num)) (imul_px (-29619357/10000000000) (29619357/10000000000) pt179.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (5319294139/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2706266769/5000000000) := sin_encl2 _ (2637/1024) (iadd (5319294139/10000000000) (2706266769/5000000000) (imul_nn (1341468241/2500000000) (5365954713/10000000000) pt179.2 hd28.1 (by norm_num)) (imul_nx (-1863153/400000000) (1863153/400000000) pt179.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-8468015533/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-8408648263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (5319294139/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (2706266769/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-769509711/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-150846411/1000000000) := imul_px (-769509711/5000000000) (-150846411/1000000000) hp28 hc28 (by norm_num)
  have hi28 : (95425139/1000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (983700869/10000000000) := imul_nn (95425139/1000000000) (983700869/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (497484083/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (1838601847/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (4328973881/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (1033503599/2000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have e1 := imul_py (-897754809/10000000000) (-96387541/2000000000) hM hS28 (by norm_num)
  have e2 := imul_nn (60477223609/10000000000) (14441799803/2000000000) hT hI28 (by norm_num)
  have e3 := icmul (-5386567977/1250000000) (-1055924877/250000000) (((28:ℕ)):ℝ) (by positivity) hr28 (by norm_num)
  have hPR : (2060865623/1250000000) ≤ PRe 28 σ t ∧ PRe 28 σ t ≤ (2949006623/1000000000) := iadd (2060865623/1250000000) (2949006623/1000000000) (iadd (2327323/390625) (7172706131/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (13900040497/10000000000) (25691947099/10000000000) hT hS28 (by norm_num)
  have f2 := imul_py (-1261601073/5000000000) (-2096846723/10000000000) hM hI28 (by norm_num)
  have f3 := icmul (667975973/250000000) (6885906083/2500000000) (((28:ℕ)):ℝ) (by positivity) hi28 (by norm_num)
  have hPI : (-1443342139/1250000000) ≤ PIm 28 σ t ∧ PIm 28 σ t ≤ (59844413/400000000) := isub (-1443342139/1250000000) (59844413/400000000) (isub (799844361/500000000) (5643029849/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (131/256) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (3/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (730662303/10000000000) (93934291/1250000000) hM hr28 (by norm_num)
  have u2 := imul_nn (13331213419/10000000000) (13745874741/10000000000) hT hi28 (by norm_num)
  have hY := iadd (7030937861/5000000000) (14497349069/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4301138459/2000000000) (-21073751839/10000000000) hT hr28 (by norm_num)
  have v2 := imul_py (-48032269/1000000000) (-462215517/10000000000) hM hi28 (by norm_num)
  have hYI := isub (-10521738389/5000000000) (-20593429149/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-629425049/2500000000) (-495727539/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-977570919991/5000000000) (-1954181772619/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1637148857/5000000000) (2183380127/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (294781306841/10000000000) (6018002529/200000000) hw hr28 (by norm_num)
  have g2 := imul_nn (156225157/5000000000) (214779293/5000000000) hwi hi28 (by norm_num)
  have hZ := iadd (59018751431/2000000000) (75332421259/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-134410577/2000000000) (-246958029/5000000000) hwi hr28 (by norm_num)
  have g4 := imul_py (-192327472701/10000000000) (-186478067283/10000000000) hw hi28 (by norm_num)
  have hZI := isub (92903007199/5000000000) (191833556643/10000000000) g3 g4 (by norm_num)
  have hPR2 : (5058252839/5000000000) ≤ PRe2 28 σ t ∧ PRe2 28 σ t ≤ (5838985727/2500000000) := PRe2_encl 28 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-21782139/312500000) ≤ PIm2 28 σ t ∧ PIm2 28 σ t ≤ (12588781919/10000000000) := PIm2_encl 28 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5058252839/5000000000)^2 ≤ PRe2 28 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 28 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 28 σ t (131/256) (33/64) (14309/1024) (3049175/16777216) (5058252839/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp28.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (57155/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (57155/4096) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp187 rp188 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3961682710495446727/409600000000000000) := imul_nn (2474882008185959487/256000000000000000) (3961682710495446727/409600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1774359/524288) (1776873/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (867/256) (1257/524288) (by norm_num) hx2
  have hc2r : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9695221123/10000000000) := cos_encl2 _ (867/256) (isub (-970688563/1000000000) (-9695221123/10000000000) (imul_py (-4850533659/5000000000) (-1940207887/2000000000) pt186.1 hd2.1 (by norm_num)) (imul_nx (-727289/1250000000) (727289/1250000000) pt186.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240352089/1000000000) := sin_encl2 _ (867/256) (iadd (-306255651/1250000000) (-240352089/1000000000) (imul_py (-2426786537/10000000000) (-2426779561/10000000000) pt186.2 hd2.1 (by norm_num)) (imul_nx (-23258671/10000000000) (23258671/10000000000) pt186.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9695221123/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-240352089/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3394934767/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1352673913/2000000000) := imul_px (-3394934767/5000000000) (-1352673913/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1713782149/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-335338407/2000000000) := imul_px (-1713782149/10000000000) (-335338407/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (1605065233/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (647326087/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1713782149/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-335338407/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp190 rp191 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12558237071775327569/819200000000000000) := imul_nn (3922595176686159049/256000000000000000) (12558237071775327569/819200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (361237/131072) (362219/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (1413/512) (491/131072) (by norm_num) hx3
  have hc3r : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9265830587/10000000000) := cos_encl2 _ (1413/512) (isub (-74350499/80000000) (-9265830587/10000000000) (imul_py (-9279854037/10000000000) (-371191557/400000000) pt189.1 hd3.1 (by norm_num)) (imul_px (-6979169/5000000000) (6979169/5000000000) pt189.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (37609281/100000000) := sin_encl2 _ (1413/512) (iadd (92284417/250000000) (37609281/100000000) (imul_nn (3726139317/10000000000) (3726165463/10000000000) pt189.2 hd3.1 (by norm_num)) (imul_nx (-34762637/10000000000) (34762637/10000000000) pt189.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9265830587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (37609281/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1318616123/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2618031227/5000000000) := imul_px (-1318616123/2500000000) (-2618031227/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2085973691/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (106720907/500000000) := imul_nn (2085973691/10000000000) (106720907/500000000) hp3 hs3 (by norm_num)
  have hS3 : (-1032167013/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1999432019/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (186095771/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (91545221/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp193 rp194 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (792336542098581809/40960000000000000) := imul_nn (4949764016375239539/256000000000000000) (792336542098581809/40960000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (509039/1048576) (519057/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (251/512) (5009/1048576) (by norm_num) hx4
  have hc4r : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8844716779/10000000000) := cos_encl2 _ (251/512) (isub (8799633191/10000000000) (8844716779/10000000000) (imul_nn (1764424931/2000000000) (1764445063/2000000000) pt192.1 hd4.1 (by norm_num)) (imul_px (-2811433/1250000000) (2811433/1250000000) pt192.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1187617523/2500000000) := sin_encl2 _ (251/512) (iadd (1166532407/2500000000) (1187617523/2500000000) (imul_nn (4708272999/10000000000) (4708326721/10000000000) pt192.2 hd4.1 (by norm_num)) (imul_px (-42143371/10000000000) (42143371/10000000000) pt192.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8844716779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1187617523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (428228371/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (173103909/400000000) := imul_nn (428228371/1000000000) (173103909/400000000) hp4 hc4 (by norm_num)
  have hi4 : (2270741343/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (464867877/2000000000) := imul_nn (2270741343/10000000000) (464867877/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (554487421/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1164082853/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (528586577/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (278206549/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp196 rp197 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1839748477704437069/81920000000000000) := imul_nn (11492996132685245547/512000000000000000) (1839748477704437069/81920000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3772461/1048576) (3783635/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7379/2048) (5587/1048576) (by norm_num) hx5
  have hc5r : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8930296553/10000000000) := cos_encl2 _ (7379/2048) (isub (-561116831/625000000) (-8930296553/10000000000) (imul_py (-2238536619/2500000000) (-8954019373/10000000000) pt195.1 hd5.1 (by norm_num)) (imul_nx (-1186141/500000000) (1186141/500000000) pt195.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404559583/10000000000) := sin_encl2 _ (7379/2048) (iadd (-1125010341/2500000000) (-4404559583/10000000000) (imul_py (-2226166037/5000000000) (-4452268873/10000000000) pt195.2 hd5.1 (by norm_num)) (imul_nx (-4770929/1000000000) (4770929/1000000000) pt195.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8930296553/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4404559583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1957658943/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3870160357/10000000000) := imul_px (-1957658943/5000000000) (-3870160357/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-490625667/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-9544113/50000000) := imul_px (-490625667/2500000000) (-9544113/50000000) hp5 hs5 (by norm_num)
  have hS5 : (-848684101/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1541994651/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (680430217/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (87324289/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp199 rp200 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4096320498551214059/163840000000000000) := imul_nn (12794954369750871061/512000000000000000) (4096320498551214059/163840000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (100607/16384) (100801/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (3147/512) (97/16384) (by norm_num) hx6
  have hc6r : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9914777763/10000000000) := cos_encl2 _ (3147/512) (isub (4949233997/5000000000) (9914777763/10000000000) (imul_nn (9906536067/10000000000) (990670969/1000000000) pt198.1 hd6.1 (by norm_num)) (imul_nx (-8068073/10000000000) (8068073/10000000000) pt198.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-260816009/2000000000) := sin_encl2 _ (3147/512) (iadd (-568563/4000000) (-260816009/2000000000) (imul_py (-272551143/2000000000) (-136273183/1000000000) pt198.2 hd6.1 (by norm_num)) (imul_px (-11730357/2000000000) (11730357/2000000000) pt198.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9914777763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-260816009/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3902060129/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (983986031/2500000000) := imul_nn (3902060129/10000000000) (983986031/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-564266859/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-257039713/5000000000) := imul_px (-564266859/10000000000) (-257039713/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2204691927/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2393949473/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (58081679/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (44895433/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp202 rp203 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (5560924728465366981/204800000000000000) := imul_nn (13895744374397320439/512000000000000000) (5560924728465366981/204800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2104625/1048576) (2118351/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1031/512) (6863/1048576) (by norm_num) hx7
  have hc7r : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2113082797/5000000000) := cos_encl2 _ (1031/512) (isub (-543066221/1250000000) (-2113082797/5000000000) (imul_py (-535674197/1250000000) (-2142650893/5000000000) pt201.1 hd7.1 (by norm_num)) (imul_px (-924003/156250000) (924003/156250000) pt201.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9063279337/10000000000) := sin_encl2 _ (1031/512) (iadd (4503494717/5000000000) (9063279337/10000000000) (imul_nn (4517518811/5000000000) (9035231149/10000000000) pt201.2 hd7.1 (by norm_num)) (imul_nx (-7012047/2500000000) (7012047/2500000000) pt201.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2113082797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9063279337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-199112859/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-384442611/2500000000) := imul_px (-199112859/1250000000) (-384442611/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (819340951/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3323011801/10000000000) := imul_nn (819340951/2500000000) (3323011801/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (122357811/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (856179029/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1696763581/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (736435053/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp205 rp206 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (23770096262952390337/819200000000000000) := imul_nn (14849292049129032041/512000000000000000) (23770096262952390337/819200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1014349/262144) (1018035/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7939/2048) (1843/262144) (by norm_num) hx8
  have hc8r : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1474368463/2000000000) := cos_encl2 _ (7939/2048) (isub (-7466303427/10000000000) (-1474368463/2000000000) (imul_py (-148383291/200000000) (-927372649/1250000000) pt204.1 hd8.1 (by norm_num)) (imul_nx (-47138877/10000000000) (47138877/10000000000) pt204.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3326298661/5000000000) := sin_encl2 _ (7939/2048) (iadd (-675708371/1000000000) (-3326298661/5000000000) (imul_py (-6704923369/10000000000) (-6704757663/10000000000) pt204.2 hd8.1 (by norm_num)) (imul_nx (-52160341/10000000000) (52160341/10000000000) pt204.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1474368463/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3326298661/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-511069611/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-500521041/2000000000) := imul_px (-511069611/2000000000) (-500521041/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-462523413/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2258434727/10000000000) := imul_px (-462523413/2000000000) (-2258434727/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1943559/10000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-25725409/156250000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1080910097/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (711870269/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp208 rp209 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (25116474143540515841/819200000000000000) := imul_nn (3922595176687815761/128000000000000000) (25116474143540515841/819200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5780307/1048576) (5796013/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11305/2048) (7853/1048576) (by norm_num) hx9
  have hc9r : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3639140221/5000000000) := cos_encl2 _ (11305/2048) (isub (7174545121/10000000000) (3639140221/5000000000) (imul_nn (144526229/200000000) (7226514113/10000000000) pt207.1 hd9.1 (by norm_num)) (imul_nx (-51766329/10000000000) (51766329/10000000000) pt207.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857811887/10000000000) := sin_encl2 _ (11305/2048) (iadd (-6966247417/10000000000) (-6857811887/10000000000) (imul_py (-276485063/400000000) (-6911932729/10000000000) pt207.2 hd9.1 (by norm_num)) (imul_px (-27060421/5000000000) (27060421/5000000000) pt207.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3639140221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6857811887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (229105417/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2344216447/10000000000) := imul_nn (229105417/1000000000) (2344216447/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-448743131/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-547477863/2500000000) := imul_px (-448743131/2000000000) (-547477863/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (34749517/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (697790271/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-581402779/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-383085457/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp211 rp212 h1 h2
  have hx10r : (1644276014906379851/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13160425099012568139/409600000000000000) := imul_nn (1644276014906379851/51200000000000000) (13160425099012568139/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (366391/524288) (374473/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1447/2048) (4041/524288) (by norm_num) hx10
  have hc10r : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3828072921/5000000000) := cos_encl2 _ (1447/2048) (isub (3777921611/5000000000) (3828072921/5000000000) (imul_nn (7605881567/10000000000) (7606107497/10000000000) pt210.1 hd10.1 (by norm_num)) (imul_px (-10007669/2000000000) (10007669/2000000000) pt210.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (818838351/1250000000) := sin_encl2 _ (1447/2048) (iadd (6433264363/10000000000) (818838351/1250000000) (imul_nn (3245944583/5000000000) (1298416401/2000000000) pt210.2 hd10.1 (by norm_num)) (imul_px (-58624803/10000000000) (58624803/10000000000) pt210.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3828072921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (818838351/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1142145553/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2335529769/10000000000) := imul_nn (1142145553/5000000000) (2335529769/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (194491179/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (999156173/5000000000) := imul_nn (194491179/1000000000) (999156173/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (657946569/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (75833001/250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (97763279/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (154017679/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp214 rp215 h1 h2
  have hx11r : (8561685071523238097/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (27410340863368375353/819200000000000000) := imul_nn (8561685071523238097/256000000000000000) (27410340863368375353/819200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2126671/1048576) (2143409/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2085/1024) (8369/1048576) (by norm_num) hx11
  have hc11r : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4415765883/10000000000) := cos_encl2 _ (2085/1024) (isub (-113964047/250000000) (-4415765883/10000000000) (imul_py (-4487235343/10000000000) (-224354621/500000000) pt213.1 hd11.1 (by norm_num)) (imul_px (-71326537/10000000000) (71326537/10000000000) pt213.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4486260123/5000000000) := sin_encl2 _ (2085/1024) (iadd (8900607657/10000000000) (4486260123/5000000000) (imul_nn (8936421631/10000000000) (279272071/312500000) pt213.2 hd11.1 (by norm_num)) (imul_nx (-17906987/5000000000) (17906987/5000000000) pt213.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4415765883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4486260123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-16548933/125000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1270485581/10000000000) := imul_px (-16548933/125000000) (-1270485581/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2560845387/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (521166597/2000000000) := imul_nn (2560845387/10000000000) (521166597/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (326967909/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1762834459/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3342951619/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3837974417/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp217 rp218 h1 h2
  have hx12r : (17744718386129416883/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (28404967913736835883/819200000000000000) := imul_nn (17744718386129416883/512000000000000000) (28404967913736835883/819200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3399193/1048576) (3416551/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (13/4) (8679/1048576) (by norm_num) hx12
  have hc12r : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4966000493/5000000000) := cos_encl2 _ (13/4) (isub (-9950252007/10000000000) (-4966000493/5000000000) (imul_py (-9941296761/10000000000) (-1242619529/1250000000) pt216.1 hd12.1 (by norm_num)) (imul_nx (-4477623/5000000000) (4477623/5000000000) pt216.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249907693/2500000000) := sin_encl2 _ (13/4) (iadd (-1164234857/10000000000) (-249907693/2500000000) (imul_py (-540975673/5000000000) (-1081914283/10000000000) pt216.2 hd12.1 (by norm_num)) (imul_nx (-82283511/10000000000) (82283511/10000000000) pt216.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4966000493/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-249907693/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2763003569/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1365645873/5000000000) := imul_px (-2763003569/10000000000) (-1365645873/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-161643397/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-68724401/2500000000) := imul_px (-161643397/5000000000) (-68724401/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-1455131933/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-968457287/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (120786593/400000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3563076813/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp220 rp221 h1 h2
  have hx13r : (18316303361626137459/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2931993610515303733/81920000000000000) := imul_nn (18316303361626137459/512000000000000000) (2931993610515303733/81920000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4569799/1048576) (4587833/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8943/2048) (9017/1048576) (by norm_num) hx13
  have hc13r : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-826856553/2500000000) := cos_encl2 _ (8943/2048) (isub (-433670349/1250000000) (-826856553/2500000000) (imul_py (-677691429/2000000000) (-3388331859/10000000000) pt219.1 hd13.1 (by norm_num)) (imul_nx (-80905647/10000000000) (80905647/10000000000) pt219.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9378933373/10000000000) := sin_encl2 _ (8943/2048) (iadd (-4718778917/5000000000) (-9378933373/10000000000) (imul_py (-9408419537/10000000000) (-940807167/1000000000) pt219.2 hd13.1 (by norm_num)) (imul_nx (-29138297/10000000000) (29138297/10000000000) pt219.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-826856553/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9378933373/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-924427597/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-872492217/10000000000) := imul_px (-924427597/10000000000) (-872492217/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-502936097/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-618535823/2500000000) := imul_px (-502936097/2000000000) (-618535823/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-237955953/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-7191209/39062500) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (25249217/500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1088933521/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp223 rp224 h1 h2
  have hx14r : (235568854884698239/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3770883041855279189/102400000000000000) := imul_nn (235568854884698239/6400000000000000) (3770883041855279189/102400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5653577/1048576) (5671863/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2765/512) (9143/1048576) (by norm_num) hx14
  have hc14r : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6417306033/10000000000) := cos_encl2 _ (2765/512) (isub (125646927/200000000) (6417306033/10000000000) (imul_nn (793713187/1250000000) (6349946887/10000000000) pt222.1 hd14.1 (by norm_num)) (imul_nx (-33679573/5000000000) (33679573/5000000000) pt222.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383475167/500000000) := sin_encl2 _ (2765/512) (iadd (-7780533027/10000000000) (-383475167/500000000) (imul_py (-3862582509/5000000000) (-7724871349/10000000000) pt222.2 hd14.1 (by norm_num)) (imul_px (-55368009/10000000000) (55368009/10000000000) pt222.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6417306033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-383475167/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1594675407/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (411453531/2500000000) := imul_nn (1594675407/10000000000) (411453531/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-997717039/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1946783523/10000000000) := imul_px (-997717039/5000000000) (-1946783523/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-784884123/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-9756769/500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-745224869/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-428925001/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp226 rp227 h1 h2
  have hx15r : (19338186486064176211/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (120920788471912429/3200000000000000) := imul_nn (19338186486064176211/512000000000000000) (120920788471912429/3200000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (73963/1048576) (92949/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (163/2048) (9493/1048576) (by norm_num) hx15
  have hc15r : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246942731/1250000000) := cos_encl2 _ (163/2048) (isub (9960737643/10000000000) (1246942731/1250000000) (imul_nn (9967935491/10000000000) (1246043/1250000) pt225.1 hd15.1 (by norm_num)) (imul_px (-899731/1250000000) (899731/1250000000) pt225.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (885304143/10000000000) := sin_encl2 _ (163/2048) (iadd (176195033/2500000000) (885304143/10000000000) (imul_nn (397512923/5000000000) (795058429/10000000000) pt225.2 hd15.1 (by norm_num)) (imul_px (-45122857/5000000000) (45122857/5000000000) pt225.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1246942731/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (885304143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2439355439/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (19751711/80000000) := imul_nn (2439355439/10000000000) (19751711/80000000) hp15 hc15 (by norm_num)
  have hi15 : (172598587/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (54778577/2500000000) := imul_nn (172598587/10000000000) (54778577/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (413617829/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (454765699/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1317851151/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-319367847/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp229 rp230 h1 h2
  have hx16r : (9899528032753785361/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (7923365420983291839/204800000000000000) := imul_nn (9899528032753785361/256000000000000000) (7923365420983291839/204800000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (127239/131072) (129657/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (2007/2048) (1209/131072) (by norm_num) hx16
  have hc16r : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5646991233/10000000000) := cos_encl2 _ (2007/2048) (isub (2746773573/5000000000) (5646991233/10000000000) (imul_nn (1114030141/2000000000) (2785193837/5000000000) pt228.1 hd16.1 (by norm_num)) (imul_px (-76603559/10000000000) (76603559/10000000000) pt228.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8356245821/10000000000) := sin_encl2 _ (2007/2048) (iadd (515820669/625000000) (8356245821/10000000000) (imul_nn (1660902323/2000000000) (830486491/1000000000) pt228.2 hd16.1 (by norm_num)) (imul_px (-51380911/10000000000) (51380911/10000000000) pt228.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5646991233/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8356245821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1300991889/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (337973813/2500000000) := imul_nn (1300991889/10000000000) (337973813/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (977260759/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2000493463/10000000000) := imul_nn (977260759/5000000000) (2000493463/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (591092641/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3625723747/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (636670367/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1361757769/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp232 rp233 h1 h2
  have hx17r : (5057994122474681479/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (32386461735916835841/819200000000000000) := imul_nn (5057994122474681479/128000000000000000) (32386461735916835841/819200000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (238055/131072) (240537/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3739/2048) (1241/131072) (by norm_num) hx17
  have hc17r : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1214814183/5000000000) := cos_encl2 _ (3739/2048) (isub (-2612985009/10000000000) (-1214814183/5000000000) (imul_py (-504272639/2000000000) (-126062509/500000000) pt231.1 hd17.1 (by norm_num)) (imul_px (-45810907/5000000000) (45810907/5000000000) pt231.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (388031589/400000000) := sin_encl2 _ (3739/2048) (iadd (2413152763/2500000000) (388031589/400000000) (imul_nn (9676483517/10000000000) (483845863/500000000) pt231.2 hd17.1 (by norm_num)) (imul_nx (-4774493/2000000000) (4774493/2000000000) pt231.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1214814183/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (388031589/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-6062991/100000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-139387217/2500000000) := imul_px (-6062991/100000000) (-139387217/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (8860289/40000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1125452319/5000000000) := imul_nn (8860289/40000000) (1125452319/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (469832821/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3068174879/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2851742617/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3612662407/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp235 rp236 h1 h2
  have hx18r : (2580018090391224323/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1651991978226064643/40960000000000000) := imul_nn (2580018090391224323/64000000000000000) (1651991978226064643/40960000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2740309/1048576) (2760619/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1343/512) (10155/1048576) (by norm_num) hx18
  have hc18r : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-172740053/200000000) := cos_encl2 _ (1343/512) (isub (-1746681351/2000000000) (-172740053/200000000) (imul_py (-2171352089/2500000000) (-8685001049/10000000000) pt234.1 hd18.1 (by norm_num)) (imul_px (-47998399/10000000000) (47998399/10000000000) pt234.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5040290499/10000000000) := sin_encl2 _ (1343/512) (iadd (76122333/156250000) (5040290499/10000000000) (imul_nn (2477971847/5000000000) (4956176117/10000000000) pt234.2 hd18.1 (by norm_num)) (imul_nx (-42057191/5000000000) (42057191/5000000000) pt234.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-172740053/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (5040290499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1967587733/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1924019567/10000000000) := imul_px (-1967587733/10000000000) (-1924019567/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1085271743/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1135549281/10000000000) := imul_nn (1085271743/10000000000) (1135549281/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (95394093/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (71509707/625000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (98425359/250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (593526461/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp238 rp239 h1 h2
  have hx19r : (21026238750220828359/512000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (4207235246357727227/102400000000000000) := imul_nn (21026238750220828359/512000000000000000) (4207235246357727227/102400000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1765647/524288) (1775857/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6917/2048) (5105/524288) (by norm_num) hx19
  have hc19r : (-974591597/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1939990081/2000000000) := cos_encl2 _ (6917/2048) (isub (-974591597/1000000000) (-1939990081/2000000000) (imul_py (-194463273/200000000) (-388908109/400000000) pt237.1 hd19.1 (by norm_num)) (imul_nx (-71101/31250000) (71101/31250000) pt237.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1215678923/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2241897897/10000000000) := sin_encl2 _ (6917/2048) (iadd (-1215678923/5000000000) (-2241897897/10000000000) (imul_py (-2336683257/10000000000) (-1168286243/5000000000) pt237.2 hd19.1 (by norm_num)) (imul_nx (-94674589/10000000000) (94674589/10000000000) pt237.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-974591597/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1939990081/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1215678923/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2241897897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2135333079/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1050477459/5000000000) := imul_px (-2135333079/10000000000) (-1050477459/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-21308449/400000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-19423301/400000000) := imul_px (-21308449/400000000) (-19423301/400000000) hp19 hs19 (by norm_num)
  have hS19 : (-1753756707/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-478399803/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (680860627/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4262629163/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp241 rp242 h1 h2
  have hx20r : (21392524165442322909/512000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (34244215619005913297/819200000000000000) := imul_nn (21392524165442322909/512000000000000000) (34244215619005913297/819200000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4281501/1048576) (4302691/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8383/2048) (10595/1048576) (by norm_num) hx20
  have hc20r : (-588553331/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5720663177/10000000000) := cos_encl2 _ (8383/2048) (isub (-588553331/1000000000) (-5720663177/10000000000) (imul_py (-1450811591/2500000000) (-5802950123/10000000000) pt240.1 hd20.1 (by norm_num)) (imul_nx (-41143473/5000000000) (41143473/5000000000) pt240.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8202489427/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4042399809/5000000000) := sin_encl2 _ (8383/2048) (iadd (-8202489427/10000000000) (-4042399809/5000000000) (imul_py (-254495387/312500000) (-8143436661/10000000000) pt240.2 hd20.1 (by norm_num)) (imul_nx (-58637043/10000000000) (58637043/10000000000) pt240.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-588553331/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5720663177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8202489427/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4042399809/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-627931873/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-301620103/2500000000) := imul_px (-627931873/5000000000) (-301620103/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-875129623/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1705073707/10000000000) := imul_px (-875129623/5000000000) (-1705073707/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-3009620453/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1081640009/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1654043889/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (9990451/39062500) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp244 rp245 h1 h2
  have hx21r : (21740934727776236821/512000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (217512099910166887/5120000000000000) := imul_nn (21740934727776236821/512000000000000000) (217512099910166887/5120000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2497523/524288) (2508301/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (9777/2048) (5389/524288) (by norm_num) hx21
  have hc21r : (256177377/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (71757217/1000000000) := cos_encl2 _ (9777/2048) (isub (256177377/5000000000) (71757217/1000000000) (imul_nn (307473609/5000000000) (307489853/5000000000) pt243.1 hd21.1 (by norm_num)) (imul_nx (-6412029/625000000) (6412029/625000000) pt243.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9987393279/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9974223631/10000000000) := sin_encl2 _ (9777/2048) (iadd (-9987393279/10000000000) (-9974223631/10000000000) (imul_py (-1996214417/2000000000) (-399221793/400000000) pt243.2 hd21.1 (by norm_num)) (imul_px (-3160597/5000000000) (3160597/5000000000) pt243.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (256177377/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (71757217/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9987393279/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9974223631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (10535041/1000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (149312627/10000000000) := imul_nn (10535041/1000000000) (149312627/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-519544927/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1025450183/5000000000) := imul_px (-519544927/2500000000) (-1025450183/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2904270043/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2013967391/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-424135819/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (50665509/1000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1704133/8388608) := rpow_mid 22 (by norm_num) rp247 rp248 h1 h2
  have hx22r : (22073134159425000593/512000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (35333706284349163803/819200000000000000) := imul_nn (22073134159425000593/512000000000000000) (35333706284349163803/819200000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2837695/524288) (2848577/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5553/1024) (5441/524288) (by norm_num) hx22
  have hc22r : (6442823241/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (264020627/400000000) := cos_encl2 _ (5553/1024) (isub (6442823241/10000000000) (264020627/400000000) (imul_nn (203796683/312500000) (326092253/500000000) pt246.1 hd22.1 (by norm_num)) (imul_nx (-15734123/2000000000) (15734123/2000000000) pt246.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3824142817/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7512511513/10000000000) := sin_encl2 _ (5553/1024) (iadd (-3824142817/5000000000) (-7512511513/10000000000) (imul_py (-7580602683/10000000000) (-236881077/312500000) pt246.2 hd22.1 (by norm_num)) (imul_px (-67682951/10000000000) (67682951/10000000000) pt246.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6442823241/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (264020627/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3824142817/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7512511513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1293139427/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (268176951/2000000000) := imul_nn (1293139427/10000000000) (268176951/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-776868817/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1507836623/10000000000) := imul_px (-776868817/5000000000) (-1507836623/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-201391327/1250000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-168270659/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1977873453/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1001181533/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (832759/4194304) := rpow_mid 23 (by norm_num) rp250 rp251 h1 h2
  have hx23r : (11195282097971659523/256000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (35841834382296367257/819200000000000000) := imul_nn (11195282097971659523/256000000000000000) (35841834382296367257/819200000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6325487/1048576) (6347537/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (1547/256) (11025/1048576) (by norm_num) hx23
  have hc23r : (4843656547/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4868939773/5000000000) := cos_encl2 _ (1547/256) (isub (4843656547/5000000000) (4868939773/5000000000) (imul_nn (9712327881/10000000000) (9712864759/10000000000) pt249.1 hd23.1 (by norm_num)) (imul_nx (-25014787/10000000000) (25014787/10000000000) pt249.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-248125329/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18214997/80000000) := sin_encl2 _ (1547/256) (iadd (-248125329/1000000000) (-18214997/80000000) (imul_py (-2379129711/10000000000) (-594749551/2500000000) pt249.2 hd23.1 (by norm_num)) (imul_px (-102123579/10000000000) (102123579/10000000000) pt249.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4843656547/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4868939773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-248125329/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-18214997/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1899952869/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1933409413/10000000000) := imul_nn (1899952869/10000000000) (1933409413/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-19705639/400000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-89311751/2000000000) := imul_px (-19705639/400000000) (-89311751/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (288822253/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1260326777/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-617628607/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-11310471/78125000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (804631/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3258733/16777216) := rpow_mid 24 (by norm_num) rp253 rp254 h1 h2
  have hx24r : (22694482402507934141/512000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (36328333334717624333/819200000000000000) := imul_nn (22694482402507934141/512000000000000000) (36328333334717624333/819200000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (359513/1048576) (381863/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (181/512) (11175/1048576) (by norm_num) hx24
  have hc24r : (1168023239/1250000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1883701903/2000000000) := cos_encl2 _ (181/512) (isub (1168023239/1250000000) (1883701903/2000000000) (imul_nn (4690540663/5000000000) (9381614101/10000000000) pt252.1 hd24.1 (by norm_num)) (imul_px (-18447707/5000000000) (18447707/5000000000) pt252.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (168090113/500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1780982207/5000000000) := sin_encl2 _ (181/512) (iadd (168090113/500000000) (1780982207/5000000000) (imul_nn (692357007/2000000000) (3461981639/10000000000) pt252.2 hd24.1 (by norm_num)) (imul_px (-3999311/400000000) (3999311/400000000) pt252.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1168023239/1250000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1883701903/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (168090113/500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1780982207/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1792579091/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1829410063/10000000000) := imul_nn (1792579091/10000000000) (1829410063/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (128984943/2000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (691860377/10000000000) := imul_nn (128984943/2000000000) (691860377/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (4065237/19531250) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (77243421/250000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1825589713/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-755879911/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3150983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1595429/8388608) := rpow_mid 25 (by norm_num) rp256 rp257 h1 h2
  have hx25r : (2873249033172134387/64000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (36794969554078670669/819200000000000000) := imul_nn (2873249033172134387/64000000000000000) (36794969554078670669/819200000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (956525/1048576) (978835/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (945/1024) (11155/1048576) (by norm_num) hx25
  have hc25r : (2975163471/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (612031131/1000000000) := cos_encl2 _ (945/1024) (isub (2975163471/5000000000) (612031131/1000000000) (imul_nn (6035148363/10000000000) (6035489889/10000000000) pt255.1 hd25.1 (by norm_num)) (imul_px (-84821421/10000000000) (84821421/10000000000) pt255.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (3954300511/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8037466143/10000000000) := sin_encl2 _ (945/1024) (iadd (3954300511/5000000000) (8037466143/10000000000) (imul_nn (3986403997/5000000000) (7973259171/10000000000) pt255.2 hd25.1 (by norm_num)) (imul_px (-16051743/2500000000) (16051743/2500000000) pt255.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (2975163471/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (612031131/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (3954300511/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8037466143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (1117550077/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (1164021749/10000000000) := imul_nn (1117550077/10000000000) (1164021749/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (742669921/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (764322673/5000000000) := imul_nn (742669921/5000000000) (764322673/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (3198951421/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4253758589/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-340249871/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (154553087/2000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3087427/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (48859/262144) := rpow_mid 26 (by norm_num) rp259 rp260 h1 h2
  have hx26r : (23266067378004654717/512000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (37243301526133837211/819200000000000000) := imul_nn (23266067378004654717/512000000000000000) (37243301526133837211/819200000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1530119/1048576) (1553145/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3011/2048) (11513/1048576) (by norm_num) hx26
  have hc26r : (178963529/2000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (222672277/2000000000) := cos_encl2 _ (3011/2048) (isub (178963529/2000000000) (222672277/2000000000) (imul_nn (251014813/2500000000) (502059889/5000000000) pt258.1 hd26.1 (by norm_num)) (imul_px (-109241607/10000000000) (109241607/10000000000) pt258.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9937834851/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1245060543/1250000000) := sin_encl2 _ (3011/2048) (iadd (9937834851/10000000000) (1245060543/1250000000) (imul_nn (4974429869/5000000000) (9949459457/10000000000) pt258.2 hd26.1 (by norm_num)) (imul_px (-11024887/10000000000) (11024887/10000000000) pt258.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (178963529/2000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (222672277/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9937834851/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (1245060543/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (164668807/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (207510849/10000000000) := imul_nn (164668807/10000000000) (207510849/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (365761991/2000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1856457919/10000000000) := imul_nn (365761991/2000000000) (1856457919/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (840905057/2500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (2230634719/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (372140021/2500000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1314611677/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (378435/2097152) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (1533357/8388608) := rpow_mid 27 (by norm_num) rp262 rp263 h1 h2
  have hx27r : (2941946382516270643/64000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (37674711215305772699/819200000000000000) := imul_nn (2941946382516270643/64000000000000000) (37674711215305772699/819200000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2082063/1048576) (2105073/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (4089/2048) (11505/1048576) (by norm_num) hx27
  have hc27r : (-211514421/500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4030192193/10000000000) := cos_encl2 _ (4089/2048) (isub (-211514421/500000000) (-4030192193/10000000000) (imul_py (-516295577/1250000000) (-4130115997/10000000000) pt261.1 hd27.1 (by norm_num)) (imul_px (-24980951/2500000000) (24980951/2500000000) pt261.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (1812255651/2000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1144057919/1250000000) := sin_encl2 _ (4089/2048) (iadd (1812255651/2000000000) (1144057919/1250000000) (imul_nn (9106596711/10000000000) (142299139/156250000) pt261.2 hd27.1 (by norm_num)) (imul_nx (-5664807/1250000000) (5664807/1250000000) pt261.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-211514421/500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-4030192193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (1812255651/2000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (1144057919/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-773256107/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-727255717/10000000000) := imul_px (-773256107/10000000000) (-727255717/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (327024921/2000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (66919297/400000000) := imul_nn (327024921/2000000000) (66919297/400000000) hp27 hs27 (by norm_num)
  have hS27 : (2590364121/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3734013721/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3123684689/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4302205779/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (46419/262144) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3009743/16777216) := rpow_mid 28 (by norm_num) rp265 rp266 h1 h2
  have hx28r : (11897636203577188189/256000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4761303719477880603/102400000000000000) := imul_nn (11897636203577188189/256000000000000000) (4761303719477880603/102400000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (2613931/1048576) (2637141/1048576) hx28r (by norm_num)
  have hd28 := dtrig _ (641/256) (11605/1048576) (by norm_num) hx28
  have hc28r : (-8100641187/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7968372319/10000000000) := cos_encl2 _ (641/256) (isub (-8100641187/10000000000) (-7968372319/10000000000) (imul_py (-1004344099/1250000000) (-4017130357/5000000000) pt264.1 hd28.1 (by norm_num)) (imul_px (-13177679/2000000000) (13177679/2000000000) pt264.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (2932046417/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (755288117/1250000000) := sin_encl2 _ (641/256) (iadd (2932046417/5000000000) (755288117/1250000000) (imul_nn (5953016581/10000000000) (5953381189/10000000000) pt264.2 hd28.1 (by norm_num)) (imul_nx (-88923747/10000000000) (88923747/10000000000) pt264.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-8100641187/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7968372319/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (2932046417/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (755288117/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-1453211791/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-282199001/2000000000) := imul_px (-1453211791/10000000000) (-282199001/2000000000) hp28 hc28 (by norm_num)
  have hi28 : (1038380909/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (541978627/5000000000) := imul_nn (1038380909/10000000000) (541978627/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (113715233/1000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (580754679/2500000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (2081032799/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (5386163033/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2917145/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1477887/8388608) := rpow_mid 29 (by norm_num) rp268 rp269 h1 h2
  have hx29r : (3005732440240831931/64000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (307932469060685469/6553600000000000) := imul_nn (3005732440240831931/64000000000000000) (307932469060685469/6553600000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (390837/131072) (393803/131072) hx29r (by norm_num)
  have hd29 := dtrig _ (3065/1024) (1483/131072) (by norm_num) hx29
  have hc29r : (-2476694763/2500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9872681617/10000000000) := cos_encl2 _ (3065/1024) (isub (-2476694763/2500000000) (-9872681617/10000000000) (imul_py (-1978009371/2000000000) (-4944706907/5000000000) pt267.1 hd29.1 (by norm_num)) (imul_px (-16732197/10000000000) (16732197/10000000000) pt267.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (1366847323/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (795370859/5000000000) := sin_encl2 _ (3065/1024) (iadd (1366847323/10000000000) (795370859/5000000000) (imul_nn (1478747191/10000000000) (29576837/200000000) pt267.2 hd29.1 (by norm_num)) (imul_nx (-27974967/2500000000) (27974967/2500000000) pt267.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-2476694763/2500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9872681617/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (1366847323/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (795370859/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-1745355127/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1716616381/10000000000) := imul_px (-1745355127/10000000000) (-1716616381/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (237661113/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (280253471/10000000000) := imul_nn (237661113/10000000000) (280253471/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-608202797/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (121280467/2000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (4399726711/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (708302063/1250000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (358277/2097152) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2904555/16777216) := rpow_mid 30 (by norm_num) rp271 rp272 h1 h2
  have hx30r : (24287950502442693469/512000000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (38879087269790404567/819200000000000000) := imul_nn (24287950502442693469/512000000000000000) (38879087269790404567/819200000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (3622915/1048576) (3646461/1048576) hx30r (by norm_num)
  have hd30 := dtrig _ (7099/2048) (11773/1048576) (by norm_num) hx30
  have hc30r : (-9513234423/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4720498019/5000000000) := cos_encl2 _ (7099/2048) (isub (-9513234423/10000000000) (-4720498019/5000000000) (imul_py (-947741391/1000000000) (-9476816551/10000000000) pt270.1 hd30.1 (by norm_num)) (imul_nx (-35820513/10000000000) (35820513/10000000000) pt270.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-3296804521/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1541893029/5000000000) := sin_encl2 _ (7099/2048) (iadd (-3296804521/10000000000) (-1541893029/5000000000) (imul_py (-638079167/2000000000) (-398774343/1250000000) pt270.2 hd30.1 (by norm_num)) (imul_nx (-53204343/5000000000) (53204343/5000000000) pt270.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-9513234423/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-4720498019/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-3296804521/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1541893029/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-329395683/2000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1612897747/10000000000) := imul_px (-329395683/2000000000) (-1612897747/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-570759181/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-526833351/10000000000) := imul_px (-570759181/10000000000) (-526833351/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-563795303/2500000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-251623853/2500000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (382896753/1000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (5139583153/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1408901/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (713965/4194304) := rpow_mid 31 (by norm_num) rp274 rp275 h1 h2
  have hx31r : (24522102627221665059/512000000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (1226684616702500459/25600000000000000) := imul_nn (24522102627221665059/512000000000000000) (1226684616702500459/25600000000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (4102479/1048576) (4126385/1048576) hx31r (by norm_num)
  have hd31 := dtrig _ (2009/512) (11953/1048576) (by norm_num) hx31
  have hc31r : (-3586872847/5000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-280503419/400000000) := cos_encl2 _ (2009/512) (isub (-3586872847/5000000000) (-280503419/400000000) (imul_py (-354669801/500000000) (-7092935149/10000000000) pt273.1 hd31.1 (by norm_num)) (imul_nx (-40174837/5000000000) (40174837/5000000000) pt273.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-7129528407/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-348367569/500000000) := sin_encl2 _ (2009/512) (iadd (-7129528407/10000000000) (-348367569/500000000) (imul_py (-1762167219/2500000000) (-7048210911/10000000000) pt273.2 hd31.1 (by norm_num)) (imul_nx (-80859531/10000000000) (80859531/10000000000) pt273.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-3586872847/5000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-280503419/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-7129528407/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-348367569/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-305283269/2500000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-147224049/1250000000) := imul_px (-305283269/2500000000) (-147224049/1250000000) hp31 hc31 (by norm_num)
  have hi31 : (-606803149/5000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1170195141/10000000000) := imul_px (-606803149/5000000000) (-1170195141/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-217269643/625000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-546071951/2500000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (163460077/625000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (992347003/2500000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2771705/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2809489/16777216) := rpow_mid 32 (by norm_num) rp276 rp277 h1 h2
  have hx32r : (24748820081886080839/512000000000000000) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (39616827104913990099/819200000000000000) := imul_nn (24748820081886080839/512000000000000000) (39616827104913990099/819200000000000000) hT hL32 (by norm_num)
  have hx32 := ared 7 (4566797/1048576) (4590835/1048576) hx32r (by norm_num)
  have hd32 := dtrig _ (8943/2048) (12019/1048576) (by norm_num) hx32
  have hc32r : (-3496298441/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-410049157/1250000000) := cos_encl2 _ (8943/2048) (isub (-3496298441/10000000000) (-410049157/1250000000) (imul_py (-677691429/2000000000) (-423529319/1250000000) pt219.1 hd32.1 (by norm_num)) (imul_nx (-6740081/625000000) (6740081/625000000) pt219.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32r : (-7557807/8000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9368962273/10000000000) := sin_encl2 _ (8943/2048) (iadd (-7557807/8000000) (-9368962273/10000000000) (imul_py (-9408419537/10000000000) (-4703900743/5000000000) pt219.2 hd32.1 (by norm_num)) (imul_nx (-38839213/10000000000) (38839213/10000000000) pt219.1 hd32.2 (by norm_num)) (by norm_num))
  have hc32 : (-3496298441/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-410049157/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc32r; exact hc32r
  have hs32 : (-7557807/8000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-9368962273/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs32r; exact hs32r
  have hr32 : (-585485221/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-270971131/5000000000) := imul_px (-585485221/10000000000) (-270971131/5000000000) hp32 hc32 (by norm_num)
  have hi32 : (-791012333/5000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-154781339/1000000000) := imul_px (-791012333/5000000000) (-154781339/1000000000) hp32 hs32 (by norm_num)
  have hS32 : (-4061799509/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-1363115033/5000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (516668283/5000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (1210787311/5000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have e1 := imul_nx (20466693/156250000) (983717069/5000000000) hM hS32 (by norm_num)
  have e2 := imul_nn (7206109783/5000000000) (8447576753/2500000000) hT hI32 (by norm_num)
  have e3 := icmul (-585485221/312500000) (-270971131/156250000) (((32:ℕ)):ℝ) (by positivity) hr32 (by norm_num)
  have hPR : (-1506719577/5000000000) ≤ PRe 32 σ t ∧ PRe 32 σ t ≤ (9207794383/5000000000) := iadd (-1506719577/5000000000) (9207794383/5000000000) (iadd (7861043959/5000000000) (715154823/200000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2267110849/400000000) (-7604690977/2000000000) hT hS32 (by norm_num)
  have f2 := imul_py (-18327347/156250000) (-62060741/1250000000) hM hI32 (by norm_num)
  have f3 := icmul (-791012333/156250000) (-154781339/31250000) (((32:ℕ)):ℝ) (by positivity) hi32 (by norm_num)
  have hPI : (-6651256817/10000000000) ≤ PIm 32 σ t ∧ PIm 32 σ t ≤ (2754856927/2000000000) := isub (-6651256817/10000000000) (2754856927/2000000000) (isub (-56181285297/10000000000) (-36850504677/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (133/256) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (260386321/10000000000) (70898601/2500000000) hM hr32 (by norm_num)
  have u2 := imul_px (-5518836657/2500000000) (-2698470561/1250000000) hT hi32 (by norm_num)
  have hY := iadd (-21814960307/10000000000) (-5326042521/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-8169777297/10000000000) (-7558612681/10000000000) hT hr32 (by norm_num)
  have v2 := imul_nx (185918991/2500000000) (383146599/5000000000) hM hi32 (by norm_num)
  have hYI := isub (-1787214099/2000000000) (-1660457729/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2516479493/10000000000) (-77419281/312500000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-974808924497/5000000000) (-389547920227/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4358520507/10000000000) (1362681389/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (52778120261/5000000000) (114147243719/10000000000) hw hr32 (by norm_num)
  have g2 := imul_px (-215579557/2500000000) (-16865441/250000000) hwi hi32 (by norm_num)
  have hZ := iadd (52346961147/5000000000) (113472626079/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-159565963/5000000000) (-118103323/5000000000) hwi hr32 (by norm_num)
  have g4 := imul_nx (301473743487/10000000000) (308434352639/10000000000) hw hi32 (by norm_num)
  have hZI := isub (-61750696913/2000000000) (-301709950133/10000000000) g3 g4 (by norm_num)
  have hPR2 : (791128631/1000000000) ≤ PRe2 32 σ t ∧ PRe2 32 σ t ≤ (29618570551/10000000000) := PRe2_encl 32 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-826039507/2500000000) ≤ PIm2 32 σ t ∧ PIm2 32 σ t ≤ (2182077111/1250000000) := PIm2_encl 32 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (791128631/1000000000)^2 ≤ PRe2 32 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 32 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 32 σ t (33/64) (133/256) (57155/4096) (2809489/16777216) (791128631/1000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp32.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (57155/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (57155/4096) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp278 rp279 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3961682710495446727/409600000000000000) := imul_nn (2474882008185959487/256000000000000000) (3961682710495446727/409600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1774359/524288) (1776873/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (867/256) (1257/524288) (by norm_num) hx2
  have hc2r : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9695221123/10000000000) := cos_encl2 _ (867/256) (isub (-970688563/1000000000) (-9695221123/10000000000) (imul_py (-4850533659/5000000000) (-1940207887/2000000000) pt186.1 hd2.1 (by norm_num)) (imul_nx (-727289/1250000000) (727289/1250000000) pt186.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240352089/1000000000) := sin_encl2 _ (867/256) (iadd (-306255651/1250000000) (-240352089/1000000000) (imul_py (-2426786537/10000000000) (-2426779561/10000000000) pt186.2 hd2.1 (by norm_num)) (imul_nx (-23258671/10000000000) (23258671/10000000000) pt186.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9695221123/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-240352089/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6771509599/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-421567623/625000000) := imul_px (-6771509599/10000000000) (-421567623/625000000) hp2 hc2 (by norm_num)
  have hi2 : (-34182961/200000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1672158397/10000000000) := imul_px (-34182961/200000000) (-1672158397/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3228490401/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (203432377/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-34182961/200000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1672158397/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp280 rp281 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12558237071775327569/819200000000000000) := imul_nn (3922595176686159049/256000000000000000) (12558237071775327569/819200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (361237/131072) (362219/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (1413/512) (491/131072) (by norm_num) hx3
  have hc3r : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9265830587/10000000000) := cos_encl2 _ (1413/512) (isub (-74350499/80000000) (-9265830587/10000000000) (imul_py (-9279854037/10000000000) (-371191557/400000000) pt189.1 hd3.1 (by norm_num)) (imul_px (-6979169/5000000000) (6979169/5000000000) pt189.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (37609281/100000000) := sin_encl2 _ (1413/512) (iadd (92284417/250000000) (37609281/100000000) (imul_nn (3726139317/10000000000) (3726165463/10000000000) pt189.2 hd3.1 (by norm_num)) (imul_nx (-34762637/10000000000) (34762637/10000000000) pt189.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9265830587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (37609281/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1312969389/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-208545629/400000000) := imul_px (-1312969389/2500000000) (-208545629/400000000) hp3 hc3 (by norm_num)
  have hi3 : (207704119/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1062638941/5000000000) := imul_nn (207704119/1000000000) (1062638941/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-404677431/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1958722693/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (18394657/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (90623897/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp282 rp283 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (792336542098581809/40960000000000000) := imul_nn (4949764016375239539/256000000000000000) (792336542098581809/40960000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (509039/1048576) (519057/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (251/512) (5009/1048576) (by norm_num) hx4
  have hc4r : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8844716779/10000000000) := cos_encl2 _ (251/512) (isub (8799633191/10000000000) (8844716779/10000000000) (imul_nn (1764424931/2000000000) (1764445063/2000000000) pt192.1 hd4.1 (by norm_num)) (imul_px (-2811433/1250000000) (2811433/1250000000) pt192.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1187617523/2500000000) := sin_encl2 _ (251/512) (iadd (1166532407/2500000000) (1187617523/2500000000) (imul_nn (4708272999/10000000000) (4708326721/10000000000) pt192.2 hd4.1 (by norm_num)) (imul_px (-42143371/10000000000) (42143371/10000000000) pt192.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8844716779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1187617523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (170366279/400000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4304225979/10000000000) := imul_nn (170366279/400000000) (4304225979/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1129239033/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2311786493/10000000000) := imul_nn (1129239033/5000000000) (2311786493/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (111788491/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1172751643/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1313185603/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1382452989/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp284 rp285 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1839748477704437069/81920000000000000) := imul_nn (11492996132685245547/512000000000000000) (1839748477704437069/81920000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3772461/1048576) (3783635/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7379/2048) (5587/1048576) (by norm_num) hx5
  have hc5r : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8930296553/10000000000) := cos_encl2 _ (7379/2048) (isub (-561116831/625000000) (-8930296553/10000000000) (imul_py (-2238536619/2500000000) (-8954019373/10000000000) pt195.1 hd5.1 (by norm_num)) (imul_nx (-1186141/500000000) (1186141/500000000) pt195.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404559583/10000000000) := sin_encl2 _ (7379/2048) (iadd (-1125010341/2500000000) (-4404559583/10000000000) (imul_py (-2226166037/5000000000) (-4452268873/10000000000) pt195.2 hd5.1 (by norm_num)) (imul_nx (-4770929/1000000000) (4770929/1000000000) pt195.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8930296553/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4404559583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1945389917/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-961476407/2500000000) := imul_px (-1945389917/5000000000) (-961476407/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-390040657/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-379371959/2000000000) := imul_px (-390040657/2000000000) (-379371959/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-827505007/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-750201171/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (676167921/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (868046183/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp286 rp287 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4096320498551214059/163840000000000000) := imul_nn (12794954369750871061/512000000000000000) (4096320498551214059/163840000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (100607/16384) (100801/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (3147/512) (97/16384) (by norm_num) hx6
  have hc6r : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9914777763/10000000000) := cos_encl2 _ (3147/512) (isub (4949233997/5000000000) (9914777763/10000000000) (imul_nn (9906536067/10000000000) (990670969/1000000000) pt198.1 hd6.1 (by norm_num)) (imul_nx (-8068073/10000000000) (8068073/10000000000) pt198.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-260816009/2000000000) := sin_encl2 _ (3147/512) (iadd (-568563/4000000) (-260816009/2000000000) (imul_py (-272551143/2000000000) (-136273183/1000000000) pt198.2 hd6.1 (by norm_num)) (imul_px (-11730357/2000000000) (11730357/2000000000) pt198.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9914777763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-260816009/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (774968853/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1954246267/5000000000) := imul_nn (774968853/2000000000) (1954246267/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-56033133/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-255246927/5000000000) := imul_px (-56033133/1000000000) (-255246927/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2219834251/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (150505637/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (115836591/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (357552329/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp288 rp289 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (5560924728465366981/204800000000000000) := imul_nn (13895744374397320439/512000000000000000) (5560924728465366981/204800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2104625/1048576) (2118351/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1031/512) (6863/1048576) (by norm_num) hx7
  have hc7r : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2113082797/5000000000) := cos_encl2 _ (1031/512) (isub (-543066221/1250000000) (-2113082797/5000000000) (imul_py (-535674197/1250000000) (-2142650893/5000000000) pt201.1 hd7.1 (by norm_num)) (imul_px (-924003/156250000) (924003/156250000) pt201.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9063279337/10000000000) := sin_encl2 _ (1031/512) (iadd (4503494717/5000000000) (9063279337/10000000000) (imul_nn (4517518811/5000000000) (9035231149/10000000000) pt201.2 hd7.1 (by norm_num)) (imul_nx (-7012047/2500000000) (7012047/2500000000) pt201.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2113082797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9063279337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-395210197/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1526125653/10000000000) := imul_px (-395210197/2500000000) (-1526125653/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3252545913/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1648924327/5000000000) := imul_nn (3252545913/10000000000) (1648924327/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (638993463/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (881964539/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (421047813/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3655400983/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp290 rp291 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (23770096262952390337/819200000000000000) := imul_nn (14849292049129032041/512000000000000000) (23770096262952390337/819200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1014349/262144) (1018035/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7939/2048) (1843/262144) (by norm_num) hx8
  have hc8r : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1474368463/2000000000) := cos_encl2 _ (7939/2048) (isub (-7466303427/10000000000) (-1474368463/2000000000) (imul_py (-148383291/200000000) (-927372649/1250000000) pt204.1 hd8.1 (by norm_num)) (imul_nx (-47138877/10000000000) (47138877/10000000000) pt204.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3326298661/5000000000) := sin_encl2 _ (7939/2048) (iadd (-675708371/1000000000) (-3326298661/5000000000) (imul_py (-6704923369/10000000000) (-6704757663/10000000000) pt204.2 hd8.1 (by norm_num)) (imul_nx (-52160341/10000000000) (52160341/10000000000) pt204.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1474368463/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3326298661/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1267337623/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2482359593/10000000000) := imul_px (-1267337623/5000000000) (-2482359593/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2293907953/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2240164409/10000000000) := imul_px (-2293907953/10000000000) (-2240164409/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1895681783/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-800197527/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1074474551/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (707618287/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp292 rp293 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (25116474143540515841/819200000000000000) := imul_nn (3922595176687815761/128000000000000000) (25116474143540515841/819200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5780307/1048576) (5796013/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11305/2048) (7853/1048576) (by norm_num) hx9
  have hc9r : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3639140221/5000000000) := cos_encl2 _ (11305/2048) (isub (7174545121/10000000000) (3639140221/5000000000) (imul_nn (144526229/200000000) (7226514113/10000000000) pt207.1 hd9.1 (by norm_num)) (imul_nx (-51766329/10000000000) (51766329/10000000000) pt207.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857811887/10000000000) := sin_encl2 _ (11305/2048) (iadd (-6966247417/10000000000) (-6857811887/10000000000) (imul_py (-276485063/400000000) (-6911932729/10000000000) pt207.2 hd9.1 (by norm_num)) (imul_px (-27060421/5000000000) (27060421/5000000000) pt207.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3639140221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6857811887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2271474419/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2324182237/10000000000) := imul_nn (2271474419/10000000000) (2324182237/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-556135087/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-542799021/2500000000) := imul_px (-556135087/2500000000) (-542799021/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (93948159/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (723787183/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1150065797/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-75595951/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp294 rp295 h1 h2
  have hx10r : (1644276014906379851/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13160425099012568139/409600000000000000) := imul_nn (1644276014906379851/51200000000000000) (13160425099012568139/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (366391/524288) (374473/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1447/2048) (4041/524288) (by norm_num) hx10
  have hc10r : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3828072921/5000000000) := cos_encl2 _ (1447/2048) (isub (3777921611/5000000000) (3828072921/5000000000) (imul_nn (7605881567/10000000000) (7606107497/10000000000) pt210.1 hd10.1 (by norm_num)) (imul_px (-10007669/2000000000) (10007669/2000000000) pt210.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (818838351/1250000000) := sin_encl2 _ (1447/2048) (iadd (6433264363/10000000000) (818838351/1250000000) (imul_nn (3245944583/5000000000) (1298416401/2000000000) pt210.2 hd10.1 (by norm_num)) (imul_px (-58624803/10000000000) (58624803/10000000000) pt210.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3828072921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (818838351/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (565959351/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2314616991/10000000000) := imul_nn (565959351/2500000000) (2314616991/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (963748457/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1980419077/10000000000) := imul_nn (963748457/5000000000) (1980419077/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (65990751/250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1519202087/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (777431117/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1224459567/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp296 rp297 h1 h2
  have hx11r : (8561685071523238097/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (27410340863368375353/819200000000000000) := imul_nn (8561685071523238097/256000000000000000) (27410340863368375353/819200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2126671/1048576) (2143409/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2085/1024) (8369/1048576) (by norm_num) hx11
  have hc11r : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4415765883/10000000000) := cos_encl2 _ (2085/1024) (isub (-113964047/250000000) (-4415765883/10000000000) (imul_py (-4487235343/10000000000) (-224354621/500000000) pt213.1 hd11.1 (by norm_num)) (imul_px (-71326537/10000000000) (71326537/10000000000) pt213.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4486260123/5000000000) := sin_encl2 _ (2085/1024) (iadd (8900607657/10000000000) (4486260123/5000000000) (imul_nn (8936421631/10000000000) (279272071/312500000) pt213.2 hd11.1 (by norm_num)) (imul_nx (-17906987/5000000000) (17906987/5000000000) pt213.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4415765883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4486260123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-327892901/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-78665049/625000000) := imul_px (-327892901/2500000000) (-78665049/625000000) hp11 hc11 (by norm_num)
  have hi11 : (507394101/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2581538449/10000000000) := imul_nn (507394101/2000000000) (2581538449/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (332014609/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (177976339/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1657200811/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (59468719/156250000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp298 rp299 h1 h2
  have hx12r : (17744718386129416883/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (28404967913736835883/819200000000000000) := imul_nn (17744718386129416883/512000000000000000) (28404967913736835883/819200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3399193/1048576) (3416551/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (13/4) (8679/1048576) (by norm_num) hx12
  have hc12r : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4966000493/5000000000) := cos_encl2 _ (13/4) (isub (-9950252007/10000000000) (-4966000493/5000000000) (imul_py (-9941296761/10000000000) (-1242619529/1250000000) pt216.1 hd12.1 (by norm_num)) (imul_nx (-4477623/5000000000) (4477623/5000000000) pt216.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249907693/2500000000) := sin_encl2 _ (13/4) (iadd (-1164234857/10000000000) (-249907693/2500000000) (imul_py (-540975673/5000000000) (-1081914283/10000000000) pt216.2 hd12.1 (by norm_num)) (imul_nx (-82283511/10000000000) (82283511/10000000000) pt216.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4966000493/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-249907693/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2736313727/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2704908377/10000000000) := imul_px (-2736313727/10000000000) (-2704908377/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-160081967/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-34030273/1250000000) := imul_px (-160081967/5000000000) (-34030273/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-1408255291/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-925144987/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (374279711/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (441719479/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (553225/2097152) := rpow_mid 13 (by norm_num) rp300 rp301 h1 h2
  have hx13r : (18316303361626137459/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2931993610515303733/81920000000000000) := imul_nn (18316303361626137459/512000000000000000) (2931993610515303733/81920000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4569799/1048576) (4587833/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8943/2048) (9017/1048576) (by norm_num) hx13
  have hc13r : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-826856553/2500000000) := cos_encl2 _ (8943/2048) (isub (-433670349/1250000000) (-826856553/2500000000) (imul_py (-677691429/2000000000) (-3388331859/10000000000) pt219.1 hd13.1 (by norm_num)) (imul_nx (-80905647/10000000000) (80905647/10000000000) pt219.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9378933373/10000000000) := sin_encl2 _ (8943/2048) (iadd (-4718778917/5000000000) (-9378933373/10000000000) (imul_py (-9408419537/10000000000) (-940807167/1000000000) pt219.2 hd13.1 (by norm_num)) (imul_nx (-29138297/10000000000) (29138297/10000000000) pt219.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-826856553/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9378933373/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-228802947/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-53987131/625000000) := imul_px (-228802947/2500000000) (-53987131/625000000) hp13 hc13 (by norm_num)
  have hi13 : (-2489611117/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2449477859/10000000000) := imul_px (-2489611117/10000000000) (-2449477859/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2323467079/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1788939083/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (504626571/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1084277973/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4258639/16777216) := rpow_mid 14 (by norm_num) rp302 rp303 h1 h2
  have hx14r : (235568854884698239/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3770883041855279189/102400000000000000) := imul_nn (235568854884698239/6400000000000000) (3770883041855279189/102400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5653577/1048576) (5671863/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2765/512) (9143/1048576) (by norm_num) hx14
  have hc14r : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6417306033/10000000000) := cos_encl2 _ (2765/512) (isub (125646927/200000000) (6417306033/10000000000) (imul_nn (793713187/1250000000) (6349946887/10000000000) pt222.1 hd14.1 (by norm_num)) (imul_nx (-33679573/5000000000) (33679573/5000000000) pt222.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383475167/500000000) := sin_encl2 _ (2765/512) (iadd (-7780533027/10000000000) (-383475167/500000000) (imul_py (-3862582509/5000000000) (-7724871349/10000000000) pt222.2 hd14.1 (by norm_num)) (imul_px (-55368009/10000000000) (55368009/10000000000) pt222.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6417306033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-383475167/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (789160311/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (814467363/5000000000) := imul_nn (789160311/5000000000) (814467363/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-987484497/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1926817563/10000000000) := imul_px (-987484497/5000000000) (-1926817563/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-745146457/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-160004357/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1470342423/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-84253959/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (513587/2097152) := rpow_mid 15 (by norm_num) rp304 rp305 h1 h2
  have hx15r : (19338186486064176211/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (120920788471912429/3200000000000000) := imul_nn (19338186486064176211/512000000000000000) (120920788471912429/3200000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (73963/1048576) (92949/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (163/2048) (9493/1048576) (by norm_num) hx15
  have hc15r : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246942731/1250000000) := cos_encl2 _ (163/2048) (isub (9960737643/10000000000) (1246942731/1250000000) (imul_nn (9967935491/10000000000) (1246043/1250000) pt225.1 hd15.1 (by norm_num)) (imul_px (-899731/1250000000) (899731/1250000000) pt225.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (885304143/10000000000) := sin_encl2 _ (163/2048) (iadd (176195033/2500000000) (885304143/10000000000) (imul_nn (397512923/5000000000) (795058429/10000000000) pt225.2 hd15.1 (by norm_num)) (imul_px (-45122857/5000000000) (45122857/5000000000) pt225.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1246942731/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (885304143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (301710893/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2442983919/10000000000) := imul_nn (301710893/1250000000) (2442983919/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (85391203/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (216808653/10000000000) := imul_nn (85391203/5000000000) (216808653/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1668540687/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1141489781/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1299560017/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-625730937/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (124163/524288) := rpow_mid 16 (by norm_num) rp306 rp307 h1 h2
  have hx16r : (9899528032753785361/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (7923365420983291839/204800000000000000) := imul_nn (9899528032753785361/256000000000000000) (7923365420983291839/204800000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (127239/131072) (129657/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (2007/2048) (1209/131072) (by norm_num) hx16
  have hc16r : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5646991233/10000000000) := cos_encl2 _ (2007/2048) (isub (2746773573/5000000000) (5646991233/10000000000) (imul_nn (1114030141/2000000000) (2785193837/5000000000) pt228.1 hd16.1 (by norm_num)) (imul_px (-76603559/10000000000) (76603559/10000000000) pt228.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8356245821/10000000000) := sin_encl2 _ (2007/2048) (iadd (515820669/625000000) (8356245821/10000000000) (imul_nn (1660902323/2000000000) (830486491/1000000000) pt228.2 hd16.1 (by norm_num)) (imul_px (-51380911/10000000000) (51380911/10000000000) pt228.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5646991233/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8356245821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (257395549/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1337332483/10000000000) := imul_nn (257395549/2000000000) (1337332483/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1933467623/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (24736799/125000000) := imul_nn (1933467623/10000000000) (24736799/125000000) hp16 hs16 (by norm_num)
  have hS16 : (92359951/312500000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (724062409/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (316953803/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1353212983/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3850025/16777216) := rpow_mid 17 (by norm_num) rp308 rp309 h1 h2
  have hx17r : (5057994122474681479/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (32386461735916835841/819200000000000000) := imul_nn (5057994122474681479/128000000000000000) (32386461735916835841/819200000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (238055/131072) (240537/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3739/2048) (1241/131072) (by norm_num) hx17
  have hc17r : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1214814183/5000000000) := cos_encl2 _ (3739/2048) (isub (-2612985009/10000000000) (-1214814183/5000000000) (imul_py (-504272639/2000000000) (-126062509/500000000) pt231.1 hd17.1 (by norm_num)) (imul_px (-45810907/5000000000) (45810907/5000000000) pt231.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (388031589/400000000) := sin_encl2 _ (3739/2048) (iadd (2413152763/2500000000) (388031589/400000000) (imul_nn (9676483517/10000000000) (483845863/500000000) pt231.2 hd17.1 (by norm_num)) (imul_nx (-4774493/2000000000) (4774493/2000000000) pt231.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1214814183/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (388031589/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-599626161/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-275706121/5000000000) := imul_px (-599626161/10000000000) (-275706121/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1095346099/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2226131139/10000000000) := imul_nn (1095346099/5000000000) (2226131139/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2355892271/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3068899803/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (706149951/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1789672061/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3737377/16777216) := rpow_mid 18 (by norm_num) rp310 rp311 h1 h2
  have hx18r : (2580018090391224323/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1651991978226064643/40960000000000000) := imul_nn (2580018090391224323/64000000000000000) (1651991978226064643/40960000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2740309/1048576) (2760619/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1343/512) (10155/1048576) (by norm_num) hx18
  have hc18r : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-172740053/200000000) := cos_encl2 _ (1343/512) (isub (-1746681351/2000000000) (-172740053/200000000) (imul_py (-2171352089/2500000000) (-8685001049/10000000000) pt234.1 hd18.1 (by norm_num)) (imul_px (-47998399/10000000000) (47998399/10000000000) pt234.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5040290499/10000000000) := sin_encl2 _ (1343/512) (iadd (76122333/156250000) (5040290499/10000000000) (imul_nn (2477971847/5000000000) (4956176117/10000000000) pt234.2 hd18.1 (by norm_num)) (imul_nx (-42057191/5000000000) (42057191/5000000000) pt234.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-172740053/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (5040290499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-389099521/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1902418329/10000000000) := imul_px (-389099521/2000000000) (-1902418329/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (214617449/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1122800457/10000000000) := imul_nn (214617449/2000000000) (1122800457/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (205197333/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (583240737/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3897687049/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4702144579/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (56779/262144) := rpow_mid 19 (by norm_num) rp312 rp313 h1 h2
  have hx19r : (21026238750220828359/512000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (4207235246357727227/102400000000000000) := imul_nn (21026238750220828359/512000000000000000) (4207235246357727227/102400000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1765647/524288) (1775857/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6917/2048) (5105/524288) (by norm_num) hx19
  have hc19r : (-974591597/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1939990081/2000000000) := cos_encl2 _ (6917/2048) (isub (-974591597/1000000000) (-1939990081/2000000000) (imul_py (-194463273/200000000) (-388908109/400000000) pt237.1 hd19.1 (by norm_num)) (imul_nx (-71101/31250000) (71101/31250000) pt237.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1215678923/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2241897897/10000000000) := sin_encl2 _ (6917/2048) (iadd (-1215678923/5000000000) (-2241897897/10000000000) (imul_py (-2336683257/10000000000) (-1168286243/5000000000) pt237.2 hd19.1 (by norm_num)) (imul_nx (-94674589/10000000000) (94674589/10000000000) pt237.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-974591597/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1939990081/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1215678923/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2241897897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-527728427/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1038464407/5000000000) := imul_px (-527728427/2500000000) (-1038464407/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-263309607/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-480029499/10000000000) := imul_px (-263309607/5000000000) (-480029499/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-850259521/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-45522367/500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (674213567/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (105552877/250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1769149/8388608) := rpow_mid 20 (by norm_num) rp314 rp315 h1 h2
  have hx20r : (21392524165442322909/512000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (34244215619005913297/819200000000000000) := imul_nn (21392524165442322909/512000000000000000) (34244215619005913297/819200000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4281501/1048576) (4302691/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8383/2048) (10595/1048576) (by norm_num) hx20
  have hc20r : (-588553331/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5720663177/10000000000) := cos_encl2 _ (8383/2048) (isub (-588553331/1000000000) (-5720663177/10000000000) (imul_py (-1450811591/2500000000) (-5802950123/10000000000) pt240.1 hd20.1 (by norm_num)) (imul_nx (-41143473/5000000000) (41143473/5000000000) pt240.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8202489427/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4042399809/5000000000) := sin_encl2 _ (8383/2048) (iadd (-8202489427/10000000000) (-4042399809/5000000000) (imul_py (-254495387/312500000) (-8143436661/10000000000) pt240.2 hd20.1 (by norm_num)) (imul_nx (-58637043/10000000000) (58637043/10000000000) pt240.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-588553331/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5720663177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8202489427/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4042399809/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1241253063/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1192444389/10000000000) := imul_px (-1241253063/10000000000) (-1192444389/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-86494839/500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1685237121/10000000000) := imul_px (-86494839/500000000) (-1685237121/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-588354421/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2102891729/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (328234211/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2536877959/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3449737/16777216) := rpow_mid 21 (by norm_num) rp316 rp317 h1 h2
  have hx21r : (21740934727776236821/512000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (217512099910166887/5120000000000000) := imul_nn (21740934727776236821/512000000000000000) (217512099910166887/5120000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2497523/524288) (2508301/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (9777/2048) (5389/524288) (by norm_num) hx21
  have hc21r : (256177377/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (71757217/1000000000) := cos_encl2 _ (9777/2048) (isub (256177377/5000000000) (71757217/1000000000) (imul_nn (307473609/5000000000) (307489853/5000000000) pt243.1 hd21.1 (by norm_num)) (imul_nx (-6412029/625000000) (6412029/625000000) pt243.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9987393279/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9974223631/10000000000) := sin_encl2 _ (9777/2048) (iadd (-9987393279/10000000000) (-9974223631/10000000000) (imul_py (-1996214417/2000000000) (-399221793/400000000) pt243.2 hd21.1 (by norm_num)) (imul_px (-3160597/5000000000) (3160597/5000000000) pt243.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (256177377/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (71757217/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9987393279/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9974223631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (104104919/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (1844343/125000000) := imul_nn (104104919/10000000000) (1844343/125000000) hp21 hc21 (by norm_num)
  have hi21 : (-2053611287/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2026653867/10000000000) := imul_px (-2053611287/10000000000) (-2026653867/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1418833593/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1955344289/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-51555029/1250000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (127556023/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3367361/16777216) := rpow_mid 22 (by norm_num) rp318 rp319 h1 h2
  have hx22r : (22073134159425000593/512000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (35333706284349163803/819200000000000000) := imul_nn (22073134159425000593/512000000000000000) (35333706284349163803/819200000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2837695/524288) (2848577/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5553/1024) (5441/524288) (by norm_num) hx22
  have hc22r : (6442823241/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (264020627/400000000) := cos_encl2 _ (5553/1024) (isub (6442823241/10000000000) (264020627/400000000) (imul_nn (203796683/312500000) (326092253/500000000) pt246.1 hd22.1 (by norm_num)) (imul_nx (-15734123/2000000000) (15734123/2000000000) pt246.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3824142817/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7512511513/10000000000) := sin_encl2 _ (5553/1024) (iadd (-3824142817/5000000000) (-7512511513/10000000000) (imul_py (-7580602683/10000000000) (-236881077/312500000) pt246.2 hd22.1 (by norm_num)) (imul_px (-67682951/10000000000) (67682951/10000000000) pt246.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6442823241/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (264020627/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3824142817/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7512511513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (638809777/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1324791853/10000000000) := imul_nn (638809777/5000000000) (1324791853/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-307018027/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-744870009/5000000000) := imul_px (-307018027/2000000000) (-744870009/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-97502977/625000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-157638109/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1947530367/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-489757963/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1645243/8388608) := rpow_mid 23 (by norm_num) rp320 rp321 h1 h2
  have hx23r : (11195282097971659523/256000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (35841834382296367257/819200000000000000) := imul_nn (11195282097971659523/256000000000000000) (35841834382296367257/819200000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6325487/1048576) (6347537/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (1547/256) (11025/1048576) (by norm_num) hx23
  have hc23r : (4843656547/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4868939773/5000000000) := cos_encl2 _ (1547/256) (isub (4843656547/5000000000) (4868939773/5000000000) (imul_nn (9712327881/10000000000) (9712864759/10000000000) pt249.1 hd23.1 (by norm_num)) (imul_nx (-25014787/10000000000) (25014787/10000000000) pt249.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-248125329/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18214997/80000000) := sin_encl2 _ (1547/256) (iadd (-248125329/1000000000) (-18214997/80000000) (imul_py (-2379129711/10000000000) (-594749551/2500000000) pt249.2 hd23.1 (by norm_num)) (imul_px (-102123579/10000000000) (102123579/10000000000) pt249.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4843656547/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4868939773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-248125329/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-18214997/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (93841209/500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (954936633/5000000000) := imul_nn (93841209/500000000) (954936633/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-60830483/1250000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-441122663/10000000000) := imul_px (-60830483/1250000000) (-441122663/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (79194137/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (127932083/1000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2434174231/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1420638589/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3178815/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3218529/16777216) := rpow_mid 24 (by norm_num) rp322 rp323 h1 h2
  have hx24r : (22694482402507934141/512000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (36328333334717624333/819200000000000000) := imul_nn (22694482402507934141/512000000000000000) (36328333334717624333/819200000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (359513/1048576) (381863/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (181/512) (11175/1048576) (by norm_num) hx24
  have hc24r : (1168023239/1250000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1883701903/2000000000) := cos_encl2 _ (181/512) (isub (1168023239/1250000000) (1883701903/2000000000) (imul_nn (4690540663/5000000000) (9381614101/10000000000) pt252.1 hd24.1 (by norm_num)) (imul_px (-18447707/5000000000) (18447707/5000000000) pt252.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (168090113/500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1780982207/5000000000) := sin_encl2 _ (181/512) (iadd (168090113/500000000) (1780982207/5000000000) (imul_nn (692357007/2000000000) (3461981639/10000000000) pt252.2 hd24.1 (by norm_num)) (imul_px (-3999311/400000000) (3999311/400000000) pt252.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1168023239/1250000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1883701903/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (168090113/500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1780982207/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (177046289/1000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1806840063/10000000000) := imul_nn (177046289/1000000000) (1806840063/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (79620983/1250000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (683324681/10000000000) := imul_nn (79620983/1250000000) (683324681/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (1043619719/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3086160893/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1797206367/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-184328477/2500000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3111611/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (787747/4194304) := rpow_mid 25 (by norm_num) rp324 rp325 h1 h2
  have hx25r : (2873249033172134387/64000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (36794969554078670669/819200000000000000) := imul_nn (2873249033172134387/64000000000000000) (36794969554078670669/819200000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (956525/1048576) (978835/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (945/1024) (11155/1048576) (by norm_num) hx25
  have hc25r : (2975163471/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (612031131/1000000000) := cos_encl2 _ (945/1024) (isub (2975163471/5000000000) (612031131/1000000000) (imul_nn (6035148363/10000000000) (6035489889/10000000000) pt255.1 hd25.1 (by norm_num)) (imul_px (-84821421/10000000000) (84821421/10000000000) pt255.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (3954300511/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8037466143/10000000000) := sin_encl2 _ (945/1024) (iadd (3954300511/5000000000) (8037466143/10000000000) (imul_nn (3986403997/5000000000) (7973259171/10000000000) pt255.2 hd25.1 (by norm_num)) (imul_px (-16051743/2500000000) (16051743/2500000000) pt255.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (2975163471/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (612031131/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (3954300511/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8037466143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (1103586123/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (574738607/5000000000) := imul_nn (1103586123/10000000000) (574738607/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (1466780301/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (377386203/2500000000) := imul_nn (1466780301/10000000000) (377386203/2500000000) hp25 hs25 (by norm_num)
  have hS25 : (3190825561/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4235638107/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-165213033/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (96528863/1250000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1524191/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (385929/2097152) := rpow_mid 26 (by norm_num) rp326 rp327 h1 h2
  have hx26r : (23266067378004654717/512000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (37243301526133837211/819200000000000000) := imul_nn (23266067378004654717/512000000000000000) (37243301526133837211/819200000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1530119/1048576) (1553145/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3011/2048) (11513/1048576) (by norm_num) hx26
  have hc26r : (178963529/2000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (222672277/2000000000) := cos_encl2 _ (3011/2048) (isub (178963529/2000000000) (222672277/2000000000) (imul_nn (251014813/2500000000) (502059889/5000000000) pt258.1 hd26.1 (by norm_num)) (imul_px (-109241607/10000000000) (109241607/10000000000) pt258.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9937834851/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1245060543/1250000000) := sin_encl2 _ (3011/2048) (iadd (9937834851/10000000000) (1245060543/1250000000) (imul_nn (4974429869/5000000000) (9949459457/10000000000) pt258.2 hd26.1 (by norm_num)) (imul_px (-11024887/10000000000) (11024887/10000000000) pt258.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (178963529/2000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (222672277/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9937834851/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (1245060543/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (162586331/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (4097733/200000000) := imul_nn (162586331/10000000000) (4097733/200000000) hp26 hc26 (by norm_num)
  have hi26 : (451420499/2500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1832980997/10000000000) := imul_nn (451420499/2500000000) (1832980997/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (838352973/2500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4440524757/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (147525593/1000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2605211901/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2988753/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3027485/16777216) := rpow_mid 27 (by norm_num) rp328 rp329 h1 h2
  have hx27r : (2941946382516270643/64000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (37674711215305772699/819200000000000000) := imul_nn (2941946382516270643/64000000000000000) (37674711215305772699/819200000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2082063/1048576) (2105073/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (4089/2048) (11505/1048576) (by norm_num) hx27
  have hc27r : (-211514421/500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4030192193/10000000000) := cos_encl2 _ (4089/2048) (isub (-211514421/500000000) (-4030192193/10000000000) (imul_py (-516295577/1250000000) (-4130115997/10000000000) pt261.1 hd27.1 (by norm_num)) (imul_px (-24980951/2500000000) (24980951/2500000000) pt261.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (1812255651/2000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1144057919/1250000000) := sin_encl2 _ (4089/2048) (iadd (1812255651/2000000000) (1144057919/1250000000) (imul_nn (9106596711/10000000000) (142299139/156250000) pt261.2 hd27.1 (by norm_num)) (imul_nx (-5664807/1250000000) (5664807/1250000000) pt261.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-211514421/500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-4030192193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (1812255651/2000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (1144057919/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-763364717/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-179488197/2500000000) := imul_px (-763364717/10000000000) (-179488197/2500000000) hp27 hc27 (by norm_num)
  have hi27 : (807104187/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (330316371/2000000000) := imul_nn (807104187/5000000000) (330316371/2000000000) hp27 hs27 (by norm_num)
  have hS27 : (103601887/400000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3722571969/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (193091519/625000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (1064198439/2500000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2932397/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2970821/16777216) := rpow_mid 28 (by norm_num) rp330 rp331 h1 h2
  have hx28r : (11897636203577188189/256000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4761303719477880603/102400000000000000) := imul_nn (11897636203577188189/256000000000000000) (4761303719477880603/102400000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (2613931/1048576) (2637141/1048576) hx28r (by norm_num)
  have hd28 := dtrig _ (641/256) (11605/1048576) (by norm_num) hx28
  have hc28r : (-8100641187/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7968372319/10000000000) := cos_encl2 _ (641/256) (isub (-8100641187/10000000000) (-7968372319/10000000000) (imul_py (-1004344099/1250000000) (-4017130357/5000000000) pt264.1 hd28.1 (by norm_num)) (imul_px (-13177679/2000000000) (13177679/2000000000) pt264.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (2932046417/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (755288117/1250000000) := sin_encl2 _ (641/256) (iadd (2932046417/5000000000) (755288117/1250000000) (imul_nn (5953016581/10000000000) (5953381189/10000000000) pt264.2 hd28.1 (by norm_num)) (imul_nx (-88923747/10000000000) (88923747/10000000000) pt264.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-8100641187/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7968372319/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (2932046417/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (755288117/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-286883771/2000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-87046739/625000000) := imul_px (-286883771/2000000000) (-87046739/625000000) hp28 hc28 (by norm_num)
  have hi28 : (40998097/400000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (534969759/5000000000) := imul_nn (40998097/400000000) (534969759/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (7222677/62500000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (465964829/2000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (4114416729/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (2663366637/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1439513/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1458575/8388608) := rpow_mid 29 (by norm_num) rp332 rp333 h1 h2
  have hx29r : (3005732440240831931/64000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (307932469060685469/6553600000000000) := imul_nn (3005732440240831931/64000000000000000) (307932469060685469/6553600000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (390837/131072) (393803/131072) hx29r (by norm_num)
  have hd29 := dtrig _ (3065/1024) (1483/131072) (by norm_num) hx29
  have hc29r : (-2476694763/2500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9872681617/10000000000) := cos_encl2 _ (3065/1024) (isub (-2476694763/2500000000) (-9872681617/10000000000) (imul_py (-1978009371/2000000000) (-4944706907/5000000000) pt267.1 hd29.1 (by norm_num)) (imul_px (-16732197/10000000000) (16732197/10000000000) pt267.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (1366847323/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (795370859/5000000000) := sin_encl2 _ (3065/1024) (iadd (1366847323/10000000000) (795370859/5000000000) (imul_nn (1478747191/10000000000) (29576837/200000000) pt267.2 hd29.1 (by norm_num)) (imul_nx (-27974967/2500000000) (27974967/2500000000) pt267.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-2476694763/2500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9872681617/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (1366847323/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (795370859/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-1722548039/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-847092481/5000000000) := imul_px (-1722548039/10000000000) (-847092481/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (234555541/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (138295657/5000000000) := imul_nn (234555541/10000000000) (138295657/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-566919719/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (635639183/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (434897227/1000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (1400831147/2500000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (-76351191/2500000000) (272387209/10000000000) hM hS29 (by norm_num)
  have e2 := imul_nn (12131254289/2000000000) (7818799239/1000000000) hT hI29 (by norm_num)
  have e3 := icmul (-49953893131/10000000000) (-24565681949/5000000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (207939471/200000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (29329015701/10000000000) := iadd (207939471/200000000) (29329015701/10000000000) (iadd (60350866681/10000000000) (78460379599/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-7910716929/10000000000) (2217404633/2500000000) hT hS29 (by norm_num)
  have f2 := imul_py (-2692222361/10000000000) (-2072557097/10000000000) hM hI29 (by norm_num)
  have f3 := icmul (6802110689/10000000000) (4010574053/5000000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (-6929653969/5000000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (1189932551/2500000000) := isub (-6929653969/5000000000) (1189932551/2500000000) (isub (-729769979/1250000000) (11561840893/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (133/256) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (5/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (40369251/500000000) (103453813/1250000000) hM hr29 (by norm_num)
  have u2 := imul_nn (1635704217/5000000000) (48243947/125000000) hT hi29 (by norm_num)
  have hY := iadd (2039396727/5000000000) (585893283/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-24036189739/10000000000) (-11814623841/5000000000) hT hr29 (by norm_num)
  have v2 := imul_py (-132893483/10000000000) (-894243/80000000) hM hi29 (by norm_num)
  have hYI := isub (-5981102341/2500000000) (-23496354199/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1257476807/5000000000) (-2475891113/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-389923264623/2000000000) (-243467259407/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (2724075317/5000000000) (6540870667/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (329982855701/10000000000) (335830777419/10000000000) hw hr29 (by norm_num)
  have g2 := imul_nn (127789391/10000000000) (90457401/5000000000) hwi hi29 (by norm_num)
  have hZ := iadd (82527661273/2500000000) (336011692221/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-225339279/2000000000) (-923017487/10000000000) hwi hr29 (by norm_num)
  have g4 := imul_py (-53924694061/10000000000) (-11421318949/2500000000) hw hi29 (by norm_num)
  have hZI := isub (44558579401/10000000000) (26500838287/5000000000) g3 g4 (by norm_num)
  have hPR2 : (360079769/400000000) ≤ PRe2 29 σ t ∧ PRe2 29 σ t ≤ (14127584907/5000000000) := PRe2_encl 29 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-396617789/2000000000) ≤ PIm2 29 σ t ∧ PIm2 29 σ t ≤ (3374847711/2000000000) := PIm2_encl 29 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (360079769/400000000)^2 ≤ PRe2 29 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 29 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 29 σ t (133/256) (67/128) (57155/4096) (1458575/8388608) (360079769/400000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (57155/4096) ≤ t) (h4 : t ≤ (114337/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57155/4096) ≤ t ∧ t ≤ (114337/8192) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp187 rp188 h1 h2
  have hx2r : (3961682710485044517/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39626184591892038529/4096000000000000000) := imul_nn (3961682710485044517/409600000000000000) (39626184591892038529/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3553509/1048576) (3556123/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6943/2048) (1307/1048576) (by norm_num) hx2
  have hc2r : (-4847891087/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9689642271/10000000000) := cos_encl2 _ (6943/2048) (isub (-4847891087/5000000000) (-9689642271/10000000000) (imul_py (-2423178997/2500000000) (-9692708457/10000000000) pt334.1 hd2.1 (by norm_num)) (imul_nx (-1533093/5000000000) (1533093/5000000000) pt334.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2472011751/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2447846821/10000000000) := sin_encl2 _ (6943/2048) (iadd (-2472011751/10000000000) (-2447846821/10000000000) (imul_py (-1229965121/5000000000) (-245992833/1000000000) pt334.2 hd2.1 (by norm_num)) (imul_nx (-12081509/10000000000) (12081509/10000000000) pt334.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4847891087/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9689642271/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2472011751/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2447846821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3391051389/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6759477767/10000000000) := imul_px (-3391051389/5000000000) (-6759477767/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1729147527/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-53362929/312500000) := imul_px (-1729147527/10000000000) (-53362929/312500000) hp2 hs2 (by norm_num)
  have hS2 : (1608948611/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3240522233/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1729147527/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-53362929/312500000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp190 rp191 h1 h2
  have hx3r : (6279118535877255859/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125612033249547338663/8192000000000000000) := imul_nn (6279118535877255859/409600000000000000) (125612033249547338663/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2897363/1048576) (2901549/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5663/2048) (2093/1048576) (by norm_num) hx3
  have hc3r : (-2326767913/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9292377161/10000000000) := cos_encl2 _ (5663/2048) (isub (-2326767913/2500000000) (-9292377161/10000000000) (imul_py (-929973367/1000000000) (-9299715143/10000000000) pt335.1 hd3.1 (by norm_num)) (imul_px (-3668991/5000000000) (3668991/5000000000) pt335.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (182884951/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3694831633/10000000000) := sin_encl2 _ (5663/2048) (iadd (182884951/500000000) (3694831633/10000000000) (imul_nn (114883177/312500000) (3676268989/10000000000) pt335.2 hd3.1 (by norm_num)) (imul_nx (-4640661/2500000000) (4640661/2500000000) pt335.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2326767913/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9292377161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (182884951/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3694831633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2640994727/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1050212751/2000000000) := imul_px (-2640994727/5000000000) (-1050212751/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1033471329/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (524226697/2500000000) := imul_nn (1033471329/5000000000) (524226697/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-258011529/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1005270761/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (337795131/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (19464653/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp193 rp194 h1 h2
  have hx4r : (7923365420975404449/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7925236918373331143/409600000000000000) := imul_nn (7923365420975404449/409600000000000000) (7925236918373331143/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (518621/1048576) (523811/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (509/1024) (2595/1048576) (by norm_num) hx4
  have hc4r : (8778005617/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8801634681/10000000000) := cos_encl2 _ (509/1024) (isub (8778005617/10000000000) (8801634681/10000000000) (imul_nn (878980669/1000000000) (1098729201/1250000000) pt336.1 hd4.1 (by norm_num)) (imul_px (-11801073/10000000000) (11801073/10000000000) pt336.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (474675687/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (479027737/1000000000) := sin_encl2 _ (509/1024) (iadd (474675687/1000000000) (479027737/1000000000) (imul_nn (2384254909/5000000000) (2384262211/5000000000) pt336.2 hd4.1 (by norm_num)) (imul_px (-5438237/2500000000) (5438237/2500000000) pt336.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8778005617/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8801634681/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (474675687/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (479027737/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4271758793/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4306518249/10000000000) := imul_nn (4271758793/10000000000) (4306518249/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2309978061/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2343816537/10000000000) := imul_nn (2309978061/10000000000) (2343816537/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2207666561/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2295976727/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (330971649/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2733109597/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp196 rp197 h1 h2
  have hx5r : (18397484777023531977/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18401830259407945163/819200000000000000) := imul_nn (18397484777023531977/819200000000000000) (18401830259407945163/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3783325/1048576) (3789155/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7395/2048) (2915/1048576) (by norm_num) hx5
  have hc5r : (-8931661127/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8906483863/10000000000) := cos_encl2 _ (7395/2048) (isub (-8931661127/10000000000) (-8906483863/10000000000) (imul_py (-139360777/156250000) (-4459527631/5000000000) pt337.1 hd5.1 (by norm_num)) (imul_nx (-12571399/10000000000) (12571399/10000000000) pt337.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4546944477/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1124334391/2500000000) := sin_encl2 _ (7395/2048) (iadd (-4546944477/10000000000) (-1124334391/2500000000) (imul_py (-2261074879/5000000000) (-4522132283/10000000000) pt337.2 hd5.1 (by norm_num)) (imul_nx (-24794719/10000000000) (24794719/10000000000) pt337.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8931661127/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8906483863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4546944477/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1124334391/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-973791537/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3859840551/10000000000) := imul_px (-973791537/2500000000) (-3859840551/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-495739369/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-974515093/5000000000) := imul_px (-495739369/2500000000) (-974515093/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1687499587/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-97741489/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (166203929/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (784079411/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp199 rp200 h1 h2
  have hx6r : (20481602492735220151/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (40972880486645976893/1638400000000000000) := imul_nn (20481602492735220151/819200000000000000) (40972880486645976893/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (403193/65536) (403591/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (6303/1024) (199/65536) (by norm_num) hx6
  have hc6r : (9914385061/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2480544427/2500000000) := cos_encl2 _ (6303/1024) (isub (9914385061/10000000000) (2480544427/2500000000) (imul_nn (9918258521/10000000000) (1239788031/1250000000) pt338.1 hd6.1 (by norm_num)) (imul_nx (-193673/500000000) (193673/500000000) pt338.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1305750433/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1245510707/10000000000) := sin_encl2 _ (6303/1024) (iadd (-1305750433/10000000000) (-1245510707/10000000000) (imul_py (-1275633511/10000000000) (-1275627629/10000000000) pt338.2 hd6.1 (by norm_num)) (imul_px (-15058461/5000000000) (15058461/5000000000) pt338.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9914385061/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2480544427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1305750433/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1245510707/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (977083693/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (492360217/1250000000) := imul_nn (977083693/2500000000) (492360217/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-323971/6250000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-30686931/625000000) := imul_px (-323971/6250000) (-30686931/625000000) hp6 hs6 (by norm_num)
  have hS6 : (444167037/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (296877239/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (36615529/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (58617703/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp202 rp203 h1 h2
  have hx7r : (22243698913840606349/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55622382178159799187/2048000000000000000) := imul_nn (22243698913840606349/819200000000000000) (55622382178159799187/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1059171/524288) (1062557/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (259/128) (1693/524288) (by norm_num) hx7
  have hc7r : (-4402462021/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1086090049/2500000000) := cos_encl2 _ (259/128) (isub (-4402462021/10000000000) (-1086090049/2500000000) (imul_py (-437342251/1000000000) (-4373399707/10000000000) pt339.1 hd7.1 (by norm_num)) (imul_px (-29039511/10000000000) (29039511/10000000000) pt339.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8978782151/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9007073837/10000000000) := sin_encl2 _ (259/128) (iadd (8978782151/10000000000) (9007073837/10000000000) (imul_nn (179858091/200000000) (4496475719/5000000000) pt339.2 hd7.1 (by norm_num)) (imul_nx (-14122399/10000000000) (14122399/10000000000) pt339.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4402462021/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1086090049/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8978782151/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9007073837/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-40353587/250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-158077779/1000000000) := imul_px (-40353587/250000000) (-158077779/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (3267100049/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (33024043/100000000) := imul_nn (3267100049/10000000000) (33024043/100000000) hp7 hs7 (by norm_num)
  have hS7 : (121338341/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (397120061/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (682712433/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (719098563/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp205 rp206 h1 h2
  have hx8r : (23770096262931517331/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (237757107551149282999/8192000000000000000) := imul_nn (23770096262931517331/819200000000000000) (237757107551149282999/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2035857/524288) (2039663/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (995/256) (1903/524288) (by norm_num) hx8
  have hc8r : (-737463567/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-457835253/625000000) := cos_encl2 _ (995/256) (isub (-737463567/1000000000) (-457835253/625000000) (imul_py (-1837506017/2500000000) (-146999513/200000000) pt340.1 hd8.1 (by norm_num)) (imul_nx (-12305801/5000000000) (12305801/5000000000) pt340.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-170183081/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3376961017/5000000000) := sin_encl2 _ (995/256) (iadd (-170183081/250000000) (-3376961017/5000000000) (imul_py (-6780644971/10000000000) (-6780600303/10000000000) pt340.2 hd8.1 (by norm_num)) (imul_nx (-26678269/10000000000) (26678269/10000000000) pt340.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-737463567/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-457835253/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-170183081/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3376961017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-315496837/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1243413343/5000000000) := imul_px (-315496837/1250000000) (-1243413343/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2329811583/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-71651019/312500000) := imul_px (-2329811583/10000000000) (-71651019/312500000) hp8 hs8 (by norm_num)
  have hS8 : (-1917282991/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-423146641/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (541875291/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1302660207/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp208 rp209 h1 h2
  have hx9r : (6279118535879907851/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251224066498993260407/8192000000000000000) := imul_nn (6279118535879907851/204800000000000000) (251224066498993260407/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2897747/524288) (2901677/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11327/2048) (1965/524288) (by norm_num) hx9
  have hc9r : (3637341011/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3662980449/5000000000) := cos_encl2 _ (11327/2048) (isub (3637341011/5000000000) (3662980449/5000000000) (imul_nn (3650147911/5000000000) (3650173549/5000000000) pt341.1 hd9.1 (by norm_num)) (imul_nx (-128069/50000000) (128069/50000000) pt341.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1372292391/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3403345713/5000000000) := sin_encl2 _ (11327/2048) (iadd (-1372292391/2000000000) (-3403345713/5000000000) (imul_py (-6834100691/10000000000) (-683405269/1000000000) pt341.2 hd9.1 (by norm_num)) (imul_px (-1710079/625000000) (1710079/625000000) pt341.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3637341011/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3662980449/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1372292391/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3403345713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (116151549/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2359573551/10000000000) := imul_nn (116151549/500000000) (2359573551/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-17265359/78125000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-543396777/2500000000) := imul_px (-17265359/78125000) (-543396777/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (405747989/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (666986987/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-112621537/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-870926901/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp211 rp212 h1 h2
  have hx10r : (2632085019800424041/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131635335888881113053/4096000000000000000) := imul_nn (2632085019800424041/81920000000000000) (131635335888881113053/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (748613/1048576) (756667/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (735/1024) (4027/1048576) (by norm_num) hx10
  have hc10r : (3753702869/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3778989611/5000000000) := cos_encl2 _ (735/1024) (isub (3753702869/5000000000) (3778989611/5000000000) (imul_nn (58848943/78125000) (58849377/78125000) pt342.1 hd10.1 (by norm_num)) (imul_px (-12629483/5000000000) (12629483/5000000000) pt342.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1637028363/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3303009987/5000000000) := sin_encl2 _ (735/1024) (iadd (1637028363/2500000000) (3303009987/5000000000) (imul_nn (6577042461/10000000000) (1315418193/2000000000) pt342.2 hd10.1 (by norm_num)) (imul_px (-28929009/10000000000) (28929009/10000000000) pt342.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3753702869/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3778989611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1637028363/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3303009987/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2269647431/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2305583753/10000000000) := imul_nn (2269647431/10000000000) (2305583753/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1979633097/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2015185789/10000000000) := imul_nn (1979633097/10000000000) (2015185789/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (133769771/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (148628537/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (853417727/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (143032361/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp214 rp215 h1 h2
  have hx11r : (13705170431673734027/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274168151806049333631/8192000000000000000) := imul_nn (13705170431673734027/409600000000000000) (274168151806049333631/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (267889/131072) (268943/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (2097/1024) (527/131072) (by norm_num) hx11
  have hc11r : (-4627369707/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4555896901/10000000000) := cos_encl2 _ (2097/1024) (isub (-4627369707/10000000000) (-4555896901/10000000000) (imul_py (-2295825931/5000000000) (-2295807373/5000000000) pt343.1 hd11.1 (by norm_num)) (imul_px (-7143569/2000000000) (7143569/2000000000) pt343.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4432487819/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8901970671/10000000000) := sin_encl2 _ (2097/1024) (iadd (4432487819/5000000000) (8901970671/10000000000) (imul_nn (8883437251/10000000000) (4441754529/5000000000) pt343.2 hd11.1 (by norm_num)) (imul_nx (-18461613/10000000000) (18461613/10000000000) pt343.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4627369707/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4555896901/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4432487819/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8901970671/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-335974517/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-40962609/312500000) := imul_px (-335974517/2500000000) (-40962609/312500000) hp11 hc11 (by norm_num)
  have hi11 : (637648373/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2585343713/10000000000) := imul_nn (637648373/2500000000) (2585343713/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (166437169/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (415441813/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3404011219/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3729602601/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp217 rp218 h1 h2
  have hx12r : (28404967913715917153/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284116771616912658941/8192000000000000000) := imul_nn (28404967913715917153/819200000000000000) (284116771616912658941/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (213523/65536) (214061/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (6681/2048) (269/65536) (by norm_num) hx12
  have hc12r : (-124153597/125000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9922326611/10000000000) := cos_encl2 _ (6681/2048) (isub (-124153597/125000000) (-9922326611/10000000000) (imul_py (-9927349/10000000) (-9927265371/10000000000) pt344.1 hd12.1 (by norm_num)) (imul_nx (-123469/250000000) (123469/250000000) pt344.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1243969381/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-581231683/5000000000) := sin_encl2 _ (6681/2048) (iadd (-1243969381/10000000000) (-581231683/5000000000) (imul_py (-601610721/5000000000) (-240642261/2000000000) pt344.2 hd12.1 (by norm_num)) (imul_nx (-40747939/10000000000) (40747939/10000000000) pt344.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-124153597/125000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9922326611/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1243969381/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-581231683/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-110320609/400000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2728631301/10000000000) := imul_px (-110320609/400000000) (-2728631301/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-345427617/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-319676427/10000000000) := imul_px (-345427617/10000000000) (-319676427/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1426517873/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1066864049/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1529291801/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1704963087/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp220 rp221 h1 h2
  have hx13r : (29319936105132107169/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29326861468418185891/819200000000000000) := imul_nn (29319936105132107169/819200000000000000) (29326861468418185891/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4587527/1048576) (4596729/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8969/2048) (4601/1048576) (by norm_num) hx13
  have hc13r : (-82755317/250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3227244793/10000000000) := cos_encl2 _ (8969/2048) (isub (-82755317/250000000) (-3227244793/10000000000) (imul_py (-3268744471/10000000000) (-1634356501/5000000000) pt345.1 hd13.1 (by norm_num)) (imul_nx (-41468209/10000000000) (41468209/10000000000) pt345.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9465020511/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9436243973/10000000000) := sin_encl2 _ (8969/2048) (iadd (-9465020511/10000000000) (-9436243973/10000000000) (imul_py (-2362669433/2500000000) (-73832709/78125000) pt345.2 hd13.1 (by norm_num)) (imul_nx (-14342779/10000000000) (14342779/10000000000) pt345.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-82755317/250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3227244793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9465020511/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9436243973/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-882021321/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-212835131/2500000000) := imul_px (-882021321/10000000000) (-212835131/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-2521998041/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-248926171/1000000000) := imul_px (-2521998041/10000000000) (-248926171/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1154269597/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1918204573/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (536585561/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (57541529/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp223 rp224 h1 h2
  have hx14r : (377088304185266149/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37717737237040246403/1024000000000000000) := imul_nn (377088304185266149/10240000000000000) (37717737237040246403/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1417963/262144) (1420309/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11087/2048) (1173/262144) (by norm_num) hx14
  have hc14r : (6416983219/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6485427293/10000000000) := cos_encl2 _ (11087/2048) (isub (6416983219/10000000000) (6485427293/10000000000) (imul_nn (6451172963/10000000000) (6451237549/10000000000) pt346.1 hd14.1 (by norm_num)) (imul_nx (-2136859/625000000) (2136859/625000000) pt346.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7669647953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-951479691/1250000000) := sin_encl2 _ (11087/2048) (iadd (-7669647953/10000000000) (-951479691/1250000000) (imul_py (-1910195247/2500000000) (-7640704493/10000000000) pt346.2 hd14.1 (by norm_num)) (imul_px (-5773393/2000000000) (5773393/2000000000) pt346.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6416983219/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6485427293/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7669647953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-951479691/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (203606359/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (41582121/250000000) := imul_nn (203606359/1250000000) (41582121/250000000) hp14 hc14 (by norm_num)
  have hi14 : (-983497971/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1932145959/10000000000) := imul_px (-983497971/5000000000) (-1932145959/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-339844161/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-254919733/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1430410381/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-202296299/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp226 rp227 h1 h2
  have hx15r : (30955721848788628801/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1209493499388771883/32000000000000000) := imul_nn (30955721848788628801/819200000000000000) (1209493499388771883/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (92935/1048576) (102649/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (191/2048) (4857/1048576) (by norm_num) hx15
  have hc15r : (497606117/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1245107049/1250000000) := cos_encl2 _ (191/2048) (isub (497606117/500000000) (1245107049/1250000000) (imul_nn (248910899/250000000) (2489135693/2500000000) pt347.1 hd15.1 (by norm_num)) (imul_px (-215681/500000000) (215681/500000000) pt347.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (885137171/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (977384499/10000000000) := sin_encl2 _ (191/2048) (iadd (885137171/10000000000) (977384499/10000000000) (imul_nn (931255839/10000000000) (931265831/10000000000) pt347.2 hd15.1 (by norm_num)) (imul_px (-11529667/2500000000) (11529667/2500000000) pt347.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (497606117/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1245107049/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (885137171/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (977384499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (304655697/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2465329199/10000000000) := imul_nn (304655697/1250000000) (2465329199/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (216767497/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (60476089/2500000000) := imul_nn (216767497/10000000000) (60476089/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (878778627/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1105204733/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-303410721/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-769577139/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp229 rp230 h1 h2
  have hx16r : (15846730841956101451/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79252369183708042953/2048000000000000000) := imul_nn (15846730841956101451/409600000000000000) (79252369183708042953/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (518501/524288) (523419/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2035/2048) (2459/524288) (by norm_num) hx16
  have hc16r : (1354240687/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5495632307/10000000000) := cos_encl2 _ (2035/2048) (isub (1354240687/2500000000) (5495632307/10000000000) (imul_nn (4262709/7812500) (1091265507/2000000000) pt348.1 hd16.1 (by norm_num)) (imul_px (-9826193/2500000000) (9826193/2500000000) pt348.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (417728037/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8405835127/10000000000) := sin_encl2 _ (2035/2048) (iadd (417728037/500000000) (8405835127/10000000000) (imul_nn (4190075923/5000000000) (8380244021/10000000000) pt348.2 hd16.1 (by norm_num)) (imul_px (-12795553/5000000000) (12795553/5000000000) pt348.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1354240687/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5495632307/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (417728037/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8405835127/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (160356879/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1284824/9765625) := imul_nn (160356879/1250000000) (1284824/9765625) hp16 hc16 (by norm_num)
  have hi16 : (395708473/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (251545649/1250000000) := imul_nn (395708473/2000000000) (251545649/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (1520206143/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1763034621/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (764899481/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1242788053/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp232 rp233 h1 h2
  have hx17r : (8096615433973964989/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (323941114119457900407/8192000000000000000) := imul_nn (8096615433973964989/204800000000000000) (323941114119457900407/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (962141/524288) (967075/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (471/256) (2467/524288) (by norm_num) hx17
  have hc17r : (-2703493993/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2612741581/10000000000) := cos_encl2 _ (471/256) (isub (-2703493993/10000000000) (-2612741581/10000000000) (imul_py (-2658132501/10000000000) (-2658103073/10000000000) pt349.1 hd17.1 (by norm_num)) (imul_px (-11340373/2500000000) (11340373/2500000000) pt349.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1925526207/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9652753067/10000000000) := sin_encl2 _ (471/256) (iadd (1925526207/2000000000) (9652753067/10000000000) (imul_nn (9640138689/10000000000) (9640245413/10000000000) pt349.2 hd17.1 (by norm_num)) (imul_nx (-6253827/5000000000) (6253827/5000000000) pt349.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2703493993/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2612741581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1925526207/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9652753067/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-627300183/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-599569519/10000000000) := imul_px (-627300183/10000000000) (-599569519/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2209339859/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1119879271/5000000000) := imul_nn (2209339859/10000000000) (1119879271/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2413112103/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2926499723/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (148711967/500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (696509319/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp235 rp236 h1 h2
  have hx18r : (4129979945562538193/102400000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16523821784133807461/409600000000000000) := imul_nn (4129979945562538193/102400000000000000) (16523821784133807461/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1380303/524288) (1385521/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (2701/1024) (2609/524288) (by norm_num) hx18
  have hc18r : (-878110171/1000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-43664691/50000000) := cos_encl2 _ (2701/1024) (isub (-878110171/1000000000) (-43664691/50000000) (imul_py (-8757074169/10000000000) (-8756965741/10000000000) pt350.1 hd18.1 (by norm_num)) (imul_px (-24027541/10000000000) (24027541/10000000000) pt350.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4784783901/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (304499929/625000000) := sin_encl2 _ (2701/1024) (iadd (4784783901/10000000000) (304499929/625000000) (imul_nn (482836149/1000000000) (193136851/400000000) pt350.2 hd18.1 (by norm_num)) (imul_nx (-43577589/10000000000) (43577589/10000000000) pt350.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-878110171/1000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-43664691/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4784783901/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (304499929/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-98916657/500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-60793457/312500000) := imul_px (-98916657/500000000) (-60793457/312500000) hp18 hc18 (by norm_num)
  have hi18 : (213176219/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (274408529/2500000000) := imul_nn (213176219/2000000000) (274408529/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (434778963/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (981109099/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (808024087/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4580180711/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp238 rp239 h1 h2
  have hx19r : (33657881970840819069/819200000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42082289945131962029/1024000000000000000) := imul_nn (33657881970840819069/819200000000000000) (42082289945131962029/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (887925/262144) (890507/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6947/2048) (1291/262144) (by norm_num) hx19
  have hc19r : (-4850050381/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4837783829/5000000000) := cos_encl2 _ (6947/2048) (isub (-4850050381/5000000000) (-4837783829/5000000000) (imul_py (-1210986619/1250000000) (-2421943867/2500000000) pt351.1 hd19.1 (by norm_num)) (imul_nx (-1220781/1000000000) (1220781/1000000000) pt351.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2526567309/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2431115877/10000000000) := sin_encl2 _ (6947/2048) (iadd (-2526567309/10000000000) (-2431115877/10000000000) (imul_py (-154928539/625000000) (-1239413281/5000000000) pt351.2 hd19.1 (by norm_num)) (imul_nx (-9542137/2000000000) (9542137/2000000000) pt351.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4850050381/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4837783829/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2526567309/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2431115877/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1062647477/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-261959219/1250000000) := imul_px (-1062647477/5000000000) (-261959219/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-553571647/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-526566079/10000000000) := imul_px (-553571647/10000000000) (-526566079/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1690515991/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1114564653/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (871637197/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (506701829/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp241 rp242 h1 h2
  have hx20r : (34244215618984903119/819200000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (342523040961445114919/8192000000000000000) := imul_nn (34244215618984903119/819200000000000000) (342523040961445114919/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4302207/1048576) (4312705/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8413/2048) (5249/1048576) (by norm_num) hx20
  have hc20r : (-1431130313/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1128414831/2000000000) := cos_encl2 _ (8413/2048) (isub (-1431130313/2500000000) (-1128414831/2000000000) (imul_py (-1420833327/2500000000) (-5683262099/10000000000) pt352.1 hd20.1 (by norm_num)) (imul_nx (-5148493/1250000000) (5148493/1250000000) pt352.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-2064108487/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-409971559/500000000) := sin_encl2 _ (8413/2048) (iadd (-2064108487/2500000000) (-409971559/500000000) (imul_py (-822798411/1000000000) (-4113940509/5000000000) pt352.2 hd20.1 (by norm_num)) (imul_nx (-14224919/5000000000) (14224919/5000000000) pt352.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1431130313/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1128414831/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-2064108487/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-409971559/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-305376689/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1189906089/10000000000) := imul_px (-305376689/2500000000) (-1189906089/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1761770007/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-345849871/2000000000) := imul_px (-1761770007/10000000000) (-345849871/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2912022747/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1152235371/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1724778781/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2324365277/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp244 rp245 h1 h2
  have hx21r : (34801935985605680311/819200000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2175634762263034849/51200000000000000) := imul_nn (34801935985605680311/819200000000000000) (2175634762263034849/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5015743/1048576) (5026625/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9807/2048) (5441/1048576) (by norm_num) hx21
  have hc21r : (88670807/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (406427257/5000000000) := cos_encl2 _ (9807/2048) (isub (88670807/1250000000) (406427257/5000000000) (imul_nn (761105361/10000000000) (761115609/10000000000) pt353.1 hd21.1 (by norm_num)) (imul_nx (-10347781/2000000000) (10347781/2000000000) pt353.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9974942467/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-498345473/500000000) := sin_encl2 _ (9807/2048) (iadd (-9974942467/10000000000) (-498345473/500000000) (imul_py (-4985496541/5000000000) (-1994171769/2000000000) pt353.2 hd21.1 (by norm_num)) (imul_px (-789877/2000000000) (789877/2000000000) pt353.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (88670807/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (406427257/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9974942467/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-498345473/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (72929983/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (33827801/2000000000) := imul_nn (72929983/5000000000) (33827801/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2075588939/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-81975857/400000000) := imul_px (-2075588939/10000000000) (-81975857/400000000) hp21 hs21 (by norm_num)
  have hS21 : (-2766162781/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2135331737/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-175405079/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (68742213/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1704133/8388608) := rpow_mid 22 (by norm_num) rp247 rp248 h1 h2
  have hx22r : (35333706284328130763/819200000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353420520989732336781/8192000000000000000) := imul_nn (35333706284328130763/819200000000000000) (353420520989732336781/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5696755/1048576) (5707533/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11137/2048) (5389/1048576) (by norm_num) hx22
  have hc22r : (3298651891/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6674286581/10000000000) := cos_encl2 _ (11137/2048) (isub (3298651891/5000000000) (6674286581/10000000000) (imul_nn (6635751363/10000000000) (6635839/10000000) pt354.1 hd22.1 (by norm_num)) (imul_nx (-38447581/10000000000) (38447581/10000000000) pt354.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3757561303/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1489363199/2000000000) := sin_encl2 _ (11137/2048) (iadd (-3757561303/5000000000) (-1489363199/2000000000) (imul_py (-74810187/100000000) (-7480919901/10000000000) pt354.2 hd22.1 (by norm_num)) (imul_px (-17051953/5000000000) (17051953/5000000000) pt354.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3298651891/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6674286581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3757561303/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1489363199/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (662072613/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1355871203/10000000000) := imul_nn (662072613/5000000000) (1355871203/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1526685767/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1494650871/10000000000) := imul_px (-1526685767/10000000000) (-1494650871/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-288403511/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-389730267/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-75099837/400000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1219682019/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (832759/4194304) := rpow_mid 23 (by norm_num) rp250 rp251 h1 h2
  have hx23r : (17920917191137661393/409600000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (358503002166793783839/8192000000000000000) := imul_nn (17920917191137661393/409600000000000000) (358503002166793783839/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6346759/1048576) (6358009/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12407/2048) (5625/1048576) (by norm_num) hx23
  have hc23r : (4867825063/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9759735449/10000000000) := cos_encl2 _ (12407/2048) (isub (4867825063/5000000000) (9759735449/10000000000) (imul_nn (9747622659/10000000000) (2436940729/2500000000) pt355.1 hd23.1 (by norm_num)) (imul_nx (-11972533/10000000000) (11972533/10000000000) pt355.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2284132951/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-435903737/2000000000) := sin_encl2 _ (12407/2048) (iadd (-2284132951/10000000000) (-435903737/2000000000) (imul_py (-3570947/16000000) (-2231809761/10000000000) pt355.2 hd23.1 (by norm_num)) (imul_px (-13072769/2500000000) (13072769/2500000000) pt355.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4867825063/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9759735449/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2284132951/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-435903737/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (238679139/1250000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (968874399/5000000000) := imul_nn (238679139/1250000000) (968874399/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-226751837/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-213732267/5000000000) := imul_px (-226751837/5000000000) (-213732267/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (467415557/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (144786033/1250000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2330999599/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1647146553/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (804631/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3258733/16777216) := rpow_mid 24 (by norm_num) rp253 rp254 h1 h2
  have hx24r : (36328333334696568431/819200000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (363369140800595662091/8192000000000000000) := imul_nn (36328333334696568431/819200000000000000) (363369140800595662091/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (47685/131072) (49083/131072) hx24r (by norm_num)
  have hd24 := dtrig _ (189/512) (699/131072) (by norm_num) hx24
  have hc24r : (9307002999/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9345619669/10000000000) := cos_encl2 _ (189/512) (isub (9307002999/10000000000) (9345619669/10000000000) (imul_nn (4663122511/5000000000) (4663188823/5000000000) pt356.1 hd24.1 (by norm_num)) (imul_px (-19242023/10000000000) (19242023/10000000000) pt356.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (889588103/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1828938937/5000000000) := sin_encl2 _ (189/512) (iadd (889588103/2500000000) (1828938937/5000000000) (imul_nn (225505593/625000000) (1804070399/5000000000) pt356.2 hd24.1 (by norm_num)) (imul_px (-12434269/2500000000) (12434269/2500000000) pt356.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9307002999/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9345619669/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (889588103/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1828938937/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1785445959/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (907626129/5000000000) := imul_nn (1785445959/10000000000) (907626129/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (85328837/1250000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (177622547/2500000000) := imul_nn (85328837/1250000000) (177622547/2500000000) hp24 hs24 (by norm_num)
  have hS24 : (563215379/2500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1486770261/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1648368903/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-187331273/2000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-1440308691/10000000000) (-270607389/2500000000) hM hS24 (by norm_num)
  have e2 := imul_px (-5751634377/2500000000) (-1306996937/1000000000) hT hI24 (by norm_num)
  have e3 := icmul (5356337877/1250000000) (2722878387/625000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (18403856817/10000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (14706827633/5000000000) := iadd (18403856817/10000000000) (14706827633/5000000000) (iadd (-24446846199/10000000000) (-7076199463/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6287221677/2000000000) (4150216097/1000000000) hT hS24 (by norm_num)
  have f2 := imul_nx (7031783/156250000) (49901793/625000000) hM hI24 (by norm_num)
  have f3 := icmul (255986511/156250000) (532867641/312500000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (2717183037/2000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (12334495077/5000000000) := isub (2717183037/2000000000) (12334495077/5000000000) (isub (30637679697/10000000000) (20526063429/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (133/256) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-879262813/10000000000) (-214462747/2500000000) hM hr24 (by norm_num)
  have u2 := imul_nn (9525331403/10000000000) (9916420487/10000000000) hT hi24 (by norm_num)
  have hY := iadd (864606859/1000000000) (9058569499/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (12456929173/5000000000) (158348463/62500000) hT hr24 (by norm_num)
  have v2 := imul_py (-68828737/2000000000) (-327982717/10000000000) hM hi24 (by norm_num)
  have hYI := isub (25241841063/10000000000) (5135979553/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2516479493/10000000000) (-77419281/312500000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1950537767561/10000000000) (-487394696623/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (1090145111/2500000000) (681501627/1250000000) hT h2s (by norm_num)
  have g1 := imul_py (-22129488043/625000000) (-348086756609/10000000000) hw hr24 (by norm_num)
  have g2 := imul_nn (148833303/5000000000) (24210011/625000000) hwi hi24 (by norm_num)
  have hZ := iadd (-176887071041/5000000000) (-347699396433/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (778558073/10000000000) (494838947/5000000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-69291897259/5000000000) (-16635529049/1250000000) hw hi24 (by norm_num)
  have hZI := isub (26772558093/2000000000) (34893368103/2500000000) g3 g4 (by norm_num)
  have hPR2 : (12646189629/10000000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (23883331401/10000000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1210767657/10000000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (1566587467/1250000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (12646189629/10000000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1210767657/10000000000)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 24 σ t (33/64) (133/256) (114337/8192) (3258733/16777216) (12646189629/10000000000) (1210767657/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (114337/8192) ≤ t) (h4 : t ≤ (28591/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114337/8192) ≤ t ∧ t ≤ (28591/2048) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp187 rp188 h1 h2
  have hx2r : (39626184591787991859/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9908885519707402447/1024000000000000000) := imul_nn (39626184591787991859/4096000000000000000) (9908885519707402447/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3555425/1048576) (3558303/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6947/2048) (1439/1048576) (by norm_num) hx2
  have hc2r : (-484564739/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4842241/5000000) := cos_encl2 _ (6947/2048) (isub (-484564739/500000000) (-4842241/5000000) (imul_py (-1210986619/1250000000) (-2421970957/2500000000) pt351.1 hd2.1 (by norm_num)) (imul_nx (-850457/2500000000) (850457/2500000000) pt351.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1246075841/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-246555923/1000000000) := sin_encl2 _ (6947/2048) (iadd (-1246075841/5000000000) (-246555923/1000000000) (imul_py (-154928539/625000000) (-154928393/625000000) pt351.2 hd2.1 (by norm_num)) (imul_nx (-6647529/5000000000) (6647529/5000000000) pt351.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-484564739/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4842241/5000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1246075841/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-246555923/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-677896389/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6755877971/10000000000) := imul_px (-677896389/1000000000) (-6755877971/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1743235207/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-859984937/5000000000) := imul_px (-1743235207/10000000000) (-859984937/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (322103611/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3244122029/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1743235207/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-859984937/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp190 rp191 h1 h2
  have hx3r : (62806016624669565493/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31410423945335350409/2048000000000000000) := imul_nn (62806016624669565493/4096000000000000000) (31410423945335350409/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (362693/131072) (363195/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5671/2048) (251/131072) (by norm_num) hx3
  have hc3r : (-1165124183/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9307035673/10000000000) := cos_encl2 _ (5671/2048) (isub (-1165124183/1250000000) (-9307035673/10000000000) (imul_py (-2328505777/2500000000) (-9314006029/10000000000) pt357.1 hd3.1 (by norm_num)) (imul_px (-1742589/2500000000) (1742589/2500000000) pt357.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3622071123/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3657750099/10000000000) := sin_encl2 _ (5671/2048) (iadd (3622071123/10000000000) (3657750099/10000000000) (imul_nn (3639907273/10000000000) (3639913949/10000000000) pt357.2 hd3.1 (by norm_num)) (imul_nx (-356723/200000000) (356723/200000000) pt357.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1165124183/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9307035673/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3622071123/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3657750099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5289890421/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1314836797/2500000000) := imul_px (-5289890421/10000000000) (-1314836797/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1023404779/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (518965529/2500000000) := imul_nn (1023404779/5000000000) (518965529/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-2068854311/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-2015225159/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (303574351/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (177946121/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp193 rp194 h1 h2
  have hx4r : (79252369183629150423/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1981777103940211049/102400000000000000) := imul_nn (79252369183629150423/4096000000000000000) (1981777103940211049/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (130853/262144) (132059/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (1027/2048) (603/262144) (by norm_num) hx4
  have hc4r : (4378856283/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (274370343/312500000) := cos_encl2 _ (1027/2048) (isub (4378856283/5000000000) (274370343/312500000) (imul_nn (8768770171/10000000000) (8768793371/10000000000) pt358.1 hd4.1 (by norm_num)) (imul_px (-2211521/2000000000) (2211521/2000000000) pt358.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2393461103/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4827275979/10000000000) := sin_encl2 _ (1027/2048) (iadd (2393461103/5000000000) (4827275979/10000000000) (imul_nn (4807092733/10000000000) (1201776363/2500000000) pt358.2 hd4.1 (by norm_num)) (imul_px (-20170527/10000000000) (20170527/10000000000) pt358.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4378856283/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (274370343/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2393461103/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4827275979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4261883313/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4295859783/10000000000) := imul_nn (4261883313/10000000000) (4295859783/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1164762129/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (472383889/2000000000) := imul_nn (1164762129/5000000000) (472383889/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (1096514501/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8908729/39062500) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2633098609/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2717811687/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp196 rp197 h1 h2
  have hx5r : (184018302593871015279/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4601543935442879909/204800000000000000) := imul_nn (184018302593871015279/8192000000000000000) (4601543935442879909/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1894513/524288) (1897359/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3703/1024) (1423/524288) (by norm_num) hx5
  have hc5r : (-8907075973/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-888223587/1000000000) := cos_encl2 _ (3703/1024) (isub (-8907075973/10000000000) (-888223587/1000000000) (imul_py (-8894672303/10000000000) (-444731977/500000000) pt359.1 hd5.1 (by norm_num)) (imul_nx (-1240367/1000000000) (1240367/1000000000) pt359.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-918826221/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4545831193/10000000000) := sin_encl2 _ (3703/1024) (iadd (-918826221/2000000000) (-4545831193/10000000000) (imul_py (-2284994783/5000000000) (-1142493183/2500000000) pt359.2 hd5.1 (by norm_num)) (imul_nx (-24141539/10000000000) (24141539/10000000000) pt359.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8907075973/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-888223587/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-918826221/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4545831193/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3884444373/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-30072907/78125000) := imul_px (-3884444373/10000000000) (-30072907/78125000) hp5 hc5 (by norm_num)
  have hi5 : (-250441991/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-78801843/400000000) := imul_px (-250441991/1250000000) (-78801843/400000000) hp5 hs5 (by norm_num)
  have hS5 : (-1691415371/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-12255449/78125000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (629562681/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (186941403/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp199 rp200 h1 h2
  have hx6r : (204864402433021333777/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10245638996944953299/409600000000000000) := imul_nn (204864402433021333777/8192000000000000000) (10245638996944953299/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (201787/32768) (201989/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (6309/1024) (101/32768) (by norm_num) hx6
  have hc6r : (9921808551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9929361023/10000000000) := cos_encl2 _ (6309/1024) (isub (9921808551/10000000000) (9929361023/10000000000) (imul_nn (2481390303/2500000000) (4962804181/5000000000) pt360.1 hd6.1 (by norm_num)) (imul_nx (-3752661/10000000000) (3752661/10000000000) pt360.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1248090341/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-593448819/5000000000) := sin_encl2 _ (6309/1024) (iadd (-1248090341/10000000000) (-593448819/5000000000) (imul_py (-608748441/5000000000) (-1217491097/10000000000) pt360.2 hd6.1 (by norm_num)) (imul_px (-30593459/10000000000) (30593459/10000000000) pt360.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9921808551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9929361023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1248090341/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-593448819/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (156450447/400000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3941733351/10000000000) := imul_nn (156450447/400000000) (3941733351/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-495463839/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-233942563/5000000000) := imul_px (-495463839/10000000000) (-233942563/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (554961451/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2373035879/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (67049421/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (139940243/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp202 rp203 h1 h2
  have hx7r : (222489528712430531723/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13908879267916482141/512000000000000000) := imul_nn (222489528712430531723/8192000000000000000) (13908879267916482141/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2124967/1048576) (2131801/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4157/2048) (3417/1048576) (by norm_num) hx7
  have hc7r : (-2229816253/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-880236067/2000000000) := cos_encl2 _ (4157/2048) (isub (-2229816253/5000000000) (-880236067/2000000000) (imul_py (-4430418183/10000000000) (-2215197329/5000000000) pt361.1 hd7.1 (by norm_num)) (imul_px (-29214323/10000000000) (29214323/10000000000) pt361.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4475262219/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4489723447/5000000000) := sin_encl2 _ (4157/2048) (iadd (4475262219/5000000000) (4489723447/5000000000) (imul_nn (1792992373/2000000000) (8965009467/10000000000) pt361.2 hd7.1 (by norm_num)) (imul_nx (-14437427/10000000000) (14437427/10000000000) pt361.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2229816253/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-880236067/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4475262219/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4489723447/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1635104789/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-12811623/80000000) := imul_px (-1635104789/10000000000) (-12811623/80000000) hp7 hc7 (by norm_num)
  have hi7 : (651363589/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3292275001/10000000000) := imul_nn (651363589/2000000000) (3292275001/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (116948203/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (192895751/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3390916787/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3572155487/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp205 rp206 h1 h2
  have hx8r : (237757107550940503637/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59453313118193665657/2048000000000000000) := imul_nn (237757107550940503637/8192000000000000000) (59453313118193665657/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4078863/1048576) (4086513/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3987/1024) (3825/1048576) (by norm_num) hx8
  have hc8r : (-7328417799/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-727853487/1000000000) := cos_encl2 _ (3987/1024) (isub (-7328417799/10000000000) (-727853487/1000000000) (imul_py (-7303500631/10000000000) (-3651726019/5000000000) pt362.1 hd8.1 (by norm_num)) (imul_nx (-1557323/625000000) (1557323/625000000) pt362.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1714343049/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3402021633/5000000000) := sin_encl2 _ (3987/1024) (iadd (-1714343049/2500000000) (-3402021633/5000000000) (imul_py (-1366146091/2000000000) (-6830685007/10000000000) pt362.2 hd8.1 (by norm_num)) (imul_nx (-26641741/10000000000) (26641741/10000000000) pt362.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7328417799/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-727853487/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1714343049/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3402021633/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1254078297/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-30886613/125000000) := imul_px (-1254078297/5000000000) (-30886613/125000000) hp8 hc8 (by norm_num)
  have hi8 : (-586735219/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1154923923/5000000000) := imul_px (-586735219/2500000000) (-1154923923/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1923415579/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-424836509/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1043975911/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1262307641/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp208 rp209 h1 h2
  have hx9r : (62806016624696091677/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62820847890645340601/2048000000000000000) := imul_nn (62806016624696091677/2048000000000000000) (62820847890645340601/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (362693/65536) (363195/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (5671/1024) (251/65536) (by norm_num) hx9
  have hc9r : (45776141/62500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (737617411/1000000000) := cos_encl2 _ (5671/1024) (isub (45776141/62500000) (737617411/1000000000) (imul_nn (367507569/500000000) (735020529/1000000000) pt363.1 hd9.1 (by norm_num)) (imul_nx (-1298441/500000000) (1298441/500000000) pt363.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-680859949/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6752247831/10000000000) := sin_encl2 _ (5671/1024) (iadd (-680859949/1000000000) (-6752247831/10000000000) (imul_py (-3390224263/5000000000) (-1356079759/2000000000) pt363.2 hd9.1 (by norm_num)) (imul_px (-7037741/2500000000) (7037741/2500000000) pt363.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (45776141/62500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (737617411/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-680859949/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6752247831/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2338838033/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (475149283/2000000000) := imul_nn (2338838033/10000000000) (475149283/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2192939807/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-134762599/625000000) := imul_px (-2192939807/10000000000) (-134762599/625000000) hp9 hs9 (by norm_num)
  have hS9 : (207711227/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (676400379/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-143620487/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-893893943/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp211 rp212 h1 h2
  have hx10r : (26327067177755321807/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32916605196909136179/1024000000000000000) := imul_nn (26327067177755321807/819200000000000000) (32916605196909136179/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (756655/1048576) (765009/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (743/1024) (4177/1048576) (by norm_num) hx10
  have hc10r : (7454614567/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7507540827/10000000000) := cos_encl2 _ (743/1024) (isub (7454614567/10000000000) (7507540827/10000000000) (imul_nn (3740524009/5000000000) (467569211/625000000) pt364.1 hd10.1 (by norm_num)) (imul_px (-26433451/10000000000) (26433451/10000000000) pt364.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6605885403/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6665540001/10000000000) := sin_encl2 _ (743/1024) (iadd (6605885403/10000000000) (6665540001/10000000000) (imul_nn (6635686377/10000000000) (6635739027/10000000000) pt364.2 hd10.1 (by norm_num)) (imul_px (-14900487/5000000000) (14900487/5000000000) pt364.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7454614567/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7507540827/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6605885403/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6665540001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (281710943/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (572549343/2500000000) := imul_nn (281710943/1250000000) (572549343/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1997098779/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (508335637/2500000000) := imul_nn (1997098779/10000000000) (508335637/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (1334554999/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2966597751/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (848134883/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (227889721/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp214 rp215 h1 h2
  have hx11r : (137084075902920105629/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68558223744603728433/2048000000000000000) := imul_nn (137084075902920105629/4096000000000000000) (68558223744603728433/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2151209/1048576) (2159831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2105/1024) (4311/1048576) (by norm_num) hx11
  have hc11r : (-4697287533/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1156124991/2500000000) := cos_encl2 _ (2105/1024) (isub (-4697287533/10000000000) (-1156124991/2500000000) (imul_py (-932182689/2000000000) (-1165218513/2500000000) pt158.1 hd11.1 (by norm_num)) (imul_px (-4546761/1250000000) (4546761/1250000000) pt158.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (88281289/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1108316051/1250000000) := sin_encl2 _ (2105/1024) (iadd (88281289/100000000) (1108316051/1250000000) (imul_nn (8847291267/10000000000) (8847366041/10000000000) pt158.2 hd11.1 (by norm_num)) (imul_nx (-19162367/10000000000) (19162367/10000000000) pt158.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4697287533/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1156124991/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (88281289/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1108316051/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-272840773/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-166317709/1250000000) := imul_px (-272840773/2000000000) (-166317709/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (317499013/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1287525219/5000000000) := imul_nn (317499013/1250000000) (1287525219/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1304906133/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1636056079/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3388126987/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3714499043/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp217 rp218 h1 h2
  have hx12r : (284116771616703422231/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (71045966024114239763/2048000000000000000) := imul_nn (284116771616703422231/8192000000000000000) (71045966024114239763/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (856239/262144) (858449/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (3349/1024) (1105/262144) (by norm_num) hx12
  have hc12r : (-1240304809/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2477878069/2500000000) := cos_encl2 _ (3349/1024) (isub (-1240304809/1250000000) (-2477878069/2500000000) (imul_py (-9917019427/10000000000) (-9916931321/10000000000) pt365.1 hd12.1 (by norm_num)) (imul_nx (-1083809/2000000000) (1083809/2000000000) pt365.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1327386417/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4975079/40000000) := sin_encl2 _ (3349/1024) (iadd (-1327386417/10000000000) (-4975079/40000000) (imul_py (-257116759/2000000000) (-321393093/2500000000) pt365.2 hd12.1 (by norm_num)) (imul_nx (-20901311/5000000000) (20901311/5000000000) pt365.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1240304809/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2477878069/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1327386417/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4975079/40000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1377640129/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-340707171/1250000000) := imul_px (-1377640129/5000000000) (-340707171/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (-11518469/312500000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-342035613/10000000000) := imul_px (-11518469/312500000) (-342035613/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-11602993/80000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1089601289/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3019535979/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (337246343/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp220 rp221 h1 h2
  have hx13r : (293268614683972507863/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7333446707920833613/204800000000000000) := imul_nn (293268614683972507863/8192000000000000000) (7333446707920833613/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (574549/131072) (575659/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (4493/1024) (555/131072) (by norm_num) hx13
  have hc13r : (-1615157699/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3150025503/10000000000) := cos_encl2 _ (4493/1024) (isub (-1615157699/5000000000) (-3150025503/10000000000) (imul_py (-3190184751/10000000000) (-63803123/200000000) pt366.1 hd13.1 (by norm_num)) (imul_nx (-40130647/10000000000) (40130647/10000000000) pt366.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9490993209/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9463891757/10000000000) := sin_encl2 _ (4493/1024) (iadd (-9490993209/10000000000) (-9463891757/10000000000) (imul_py (-1895496993/2000000000) (-9477400001/10000000000) pt366.2 hd13.1 (by norm_num)) (imul_nx (-3377061/2500000000) (3377061/2500000000) pt366.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1615157699/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3150025503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9490993209/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9463891757/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-34429293/400000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-415485117/5000000000) := imul_px (-34429293/400000000) (-415485117/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1264459293/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1248277569/5000000000) := imul_px (-1264459293/5000000000) (-1248277569/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-46222129/200000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1920571523/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (490617393/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (218977073/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp223 rp224 h1 h2
  have hx14r : (3771773723701406323/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9431661013881925229/256000000000000000) := imul_nn (3771773723701406323/102400000000000000) (9431661013881925229/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1420243/262144) (1422637/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11105/2048) (1197/262144) (by norm_num) hx14
  have hc14r : (6483445833/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1310554369/2000000000) := cos_encl2 _ (11105/2048) (isub (6483445833/10000000000) (1310554369/2000000000) (imul_nn (3259037431/5000000000) (203691963/312500000) pt367.1 hd14.1 (by norm_num)) (imul_nx (-34629029/10000000000) (34629029/10000000000) pt367.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-761354937/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1510788823/2000000000) := sin_encl2 _ (11105/2048) (iadd (-761354937/1000000000) (-1510788823/2000000000) (imul_py (-3791893137/5000000000) (-7583707211/10000000000) pt367.2 hd14.1 (by norm_num)) (imul_px (-3720387/1250000000) (3720387/1250000000) pt367.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6483445833/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1310554369/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-761354937/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1510788823/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1645721367/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (840278179/5000000000) := imul_nn (1645721367/10000000000) (840278179/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1952608621/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1917450621/10000000000) := imul_px (-1952608621/10000000000) (-1917450621/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-665385083/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-48003033/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-365497807/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1041542329/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp226 rp227 h1 h2
  have hx15r : (309630335843316022327/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (302444778514604869/8000000000000000) := imul_nn (309630335843316022327/8192000000000000000) (302444778514604869/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (51147/524288) (55861/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (209/2048) (2357/524288) (by norm_num) hx15
  have hc15r : (9943292979/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1244069153/1250000000) := cos_encl2 _ (209/2048) (isub (9943292979/10000000000) (1244069153/1250000000) (imul_nn (9947872837/10000000000) (4973986683/5000000000) pt368.1 hd15.1 (by norm_num)) (imul_px (-2289929/5000000000) (2289929/5000000000) pt368.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (608753/6250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (66466233/625000000) := sin_encl2 _ (209/2048) (iadd (608753/6250000) (66466233/625000000) (imul_nn (254681779/2500000000) (254684353/2500000000) pt368.2 hd15.1 (by norm_num)) (imul_px (-11180579/2500000000) (11180579/2500000000) pt368.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9943292979/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1244069153/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (608753/6250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (66466233/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (608770823/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2463274151/10000000000) := imul_nn (608770823/2500000000) (2463274151/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (238530919/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (65802031/2500000000) := imul_nn (238530919/10000000000) (65802031/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (1769698209/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1111629493/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1223460309/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-155666841/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp229 rp230 h1 h2
  have hx16r : (158504738367311238877/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19817771039395791879/512000000000000000) := imul_nn (158504738367311238877/4096000000000000000) (19817771039395791879/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (130853/131072) (132059/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1027/1024) (603/131072) (by norm_num) hx16
  have hc16r : (5339505781/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (338570761/625000000) := cos_encl2 _ (1027/1024) (isub (5339505781/10000000000) (338570761/625000000) (imul_nn (134457263/250000000) (5378347437/10000000000) pt369.1 hd16.1 (by norm_num)) (imul_px (-38784739/10000000000) (38784739/10000000000) pt369.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2101417611/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1691049221/2000000000) := sin_encl2 _ (1027/1024) (iadd (2101417611/2500000000) (1691049221/2000000000) (imul_nn (4215206833/5000000000) (8430502883/10000000000) pt369.2 hd16.1 (by norm_num)) (imul_px (-12371611/5000000000) (12371611/5000000000) pt369.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5339505781/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (338570761/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2101417611/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1691049221/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1264511531/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (81054173/625000000) := imul_nn (1264511531/10000000000) (81054173/625000000) hp16 hc16 (by norm_num)
  have hi16 : (1990646259/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (506048557/2500000000) := imul_nn (1990646259/10000000000) (506048557/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (151710487/500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1760062877/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (15343719/200000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1245860023/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp232 rp233 h1 h2
  have hx17r : (80985278529812023003/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (81004402719936860601/2048000000000000000) := imul_nn (80985278529812023003/2048000000000000000) (81004402719936860601/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1934009/1048576) (1943879/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3787/2048) (4935/1048576) (by norm_num) hx17
  have hc17r : (-2792705371/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-540433919/2000000000) := cos_encl2 _ (3787/2048) (isub (-2792705371/10000000000) (-540433919/2000000000) (imul_py (-1373726349/5000000000) (-686855567/2500000000) pt370.1 hd17.1 (by norm_num)) (imul_px (-45252673/10000000000) (45252673/10000000000) pt370.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9602133443/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9628101061/10000000000) := sin_encl2 _ (3787/2048) (iadd (9602133443/10000000000) (9628101061/10000000000) (imul_nn (9615064007/10000000000) (9615170497/10000000000) pt370.2 hd17.1 (by norm_num)) (imul_nx (-3232641/2500000000) (3232641/2500000000) pt370.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2792705371/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-540433919/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9602133443/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9628101061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-648000179/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-620091377/10000000000) := imul_px (-648000179/10000000000) (-620091377/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (440697739/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2234038459/10000000000) := imul_nn (440697739/2000000000) (2234038459/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2386209561/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2900034377/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (594134929/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1739949241/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp235 rp236 h1 h2
  have hx18r : (41309554460308278311/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4131930946501742123/102400000000000000) := imul_nn (41309554460308278311/1024000000000000000) (4131930946501742123/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1385253/524288) (1390299/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5421/2048) (2523/524288) (by norm_num) hx18
  have hc18r : (-8824335169/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8778546111/10000000000) := cos_encl2 _ (5421/2048) (isub (-8824335169/10000000000) (-8778546111/10000000000) (imul_py (-2200372899/2500000000) (-2200347421/2500000000) pt371.1 hd18.1 (by norm_num)) (imul_px (-22843573/10000000000) (22843573/10000000000) pt371.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1176140601/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2394663581/5000000000) := sin_encl2 _ (5421/2048) (iadd (1176140601/2500000000) (2394663581/5000000000) (imul_nn (47469173/100000000) (2373486133/5000000000) pt371.2 hd18.1 (by norm_num)) (imul_nx (-2647181/625000000) (2647181/625000000) pt371.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8824335169/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8778546111/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1176140601/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2394663581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-497018349/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-977775229/5000000000) := imul_px (-497018349/2500000000) (-977775229/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (41920423/400000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1079008643/10000000000) := imul_nn (41920423/400000000) (1079008643/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (79627233/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (944483919/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (200934261/500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (36471257/80000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp238 rp239 h1 h2
  have hx19r : (336658319560845659163/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10523056856671662947/256000000000000000) := imul_nn (336658319560845659163/8192000000000000000) (10523056856671662947/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (890469/262144) (893083/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6967/2048) (1307/262144) (by norm_num) hx19
  have hc19r : (-967605401/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1930054697/2000000000) := cos_encl2 _ (6967/2048) (isub (-967605401/1000000000) (-1930054697/2000000000) (imul_py (-9663223801/10000000000) (-4831551847/5000000000) pt372.1 hd19.1 (by norm_num)) (imul_nx (-12830209/10000000000) (12830209/10000000000) pt372.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1310762121/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-39455223/156250000) := sin_encl2 _ (6967/2048) (iadd (-1310762121/5000000000) (-39455223/156250000) (imul_py (-10293381/40000000) (-160832079/625000000) pt372.2 hd19.1 (by norm_num)) (imul_nx (-3011187/625000000) (3011187/625000000) pt372.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-967605401/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1930054697/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1310762121/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-39455223/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2120026303/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-261274397/1250000000) := imul_px (-2120026303/10000000000) (-261274397/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-574376739/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-546929937/10000000000) := imul_px (-574376739/10000000000) (-546929937/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-860945069/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1145711257/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3444308481/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1002994297/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp241 rp242 h1 h2
  have hx20r : (342523040961234963513/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85650981433207774217/2048000000000000000) := imul_nn (342523040961234963513/8192000000000000000) (85650981433207774217/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4312465/1048576) (4322927/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8433/2048) (5231/1048576) (by norm_num) hx20
  have hc20r : (-1128806759/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5561320843/10000000000) := cos_encl2 _ (8433/2048) (isub (-1128806759/2000000000) (-5561320843/10000000000) (imul_py (-2801356089/5000000000) (-280132123/500000000) pt373.1 hd20.1 (by norm_num)) (imul_nx (-41321617/10000000000) (41321617/10000000000) pt373.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8311042277/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2063759759/2500000000) := sin_encl2 _ (8433/2048) (iadd (-8311042277/10000000000) (-2063759759/2500000000) (imul_py (-258846631/312500000) (-8282989121/10000000000) pt373.2 hd20.1 (by norm_num)) (imul_nx (-5590017/2000000000) (5590017/2000000000) pt373.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1128806759/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5561320843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8311042277/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2063759759/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-18817691/156250000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1172875321/10000000000) := imul_px (-18817691/156250000) (-1172875321/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1773422413/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1740976979/10000000000) := imul_px (-1773422413/10000000000) (-1740976979/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1463111181/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1159293289/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (417721517/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2271000209/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp244 rp245 h1 h2
  have hx21r : (348101561961875310097/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (544037131356100207/12800000000000000) := imul_nn (348101561961875310097/8192000000000000000) (544037131356100207/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5026611/1048576) (5037261/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (2457/512) (5325/1048576) (by norm_num) hx21
  have hc21r : (406355371/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (91390899/1000000000) := cos_encl2 _ (2457/512) (isub (406355371/5000000000) (91390899/1000000000) (imul_nn (863304299/10000000000) (863315433/10000000000) pt374.1 hd21.1 (by norm_num)) (imul_nx (-50593557/10000000000) (50593557/10000000000) pt374.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-622940551/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9958151971/10000000000) := sin_encl2 _ (2457/512) (iadd (-622940551/625000000) (-9958151971/10000000000) (imul_py (-9962664627/10000000000) (-62265851/62500000) pt374.2 hd21.1 (by norm_num)) (imul_px (-4384189/10000000000) (4384189/10000000000) pt374.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (406355371/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (91390899/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-622940551/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9958151971/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (167109623/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (3803329/200000000) := imul_nn (167109623/10000000000) (3803329/200000000) hp21 hc21 (by norm_num)
  have hi21 : (-1036973213/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-204759571/1000000000) := imul_px (-1036973213/5000000000) (-204759571/1000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2759112739/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-66513129/312500000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-201530179/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (223404499/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1704133/8388608) := rpow_mid 22 (by norm_num) rp247 rp248 h1 h2
  have hx22r : (353420520989521956701/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (88375994783993258883/2048000000000000000) := imul_nn (353420520989521956701/8192000000000000000) (88375994783993258883/2048000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2853719/524288) (2859177/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5579/1024) (2729/524288) (by norm_num) hx22
  have hc22r : (6673523897/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6750782109/10000000000) := cos_encl2 _ (5579/1024) (isub (6673523897/10000000000) (6750782109/10000000000) (imul_nn (3356053769/5000000000) (1678049617/2500000000) pt111.1 hd22.1 (by norm_num)) (imul_nx (-38583641/10000000000) (38583641/10000000000) pt111.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-930940171/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-737754489/1000000000) := sin_encl2 _ (5579/1024) (iadd (-930940171/1250000000) (-737754489/1000000000) (imul_py (-3706291669/5000000000) (-185312073/250000000) pt111.2 hd22.1 (by norm_num)) (imul_px (-3493803/1000000000) (3493803/1000000000) pt111.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6673523897/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6750782109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-930940171/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-737754489/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1339443369/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1371411153/10000000000) := imul_nn (1339443369/10000000000) (1371411153/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-756476339/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-185093433/1250000000) := imul_px (-756476339/5000000000) (-185093433/1250000000) hp22 hs22 (by norm_num)
  have hS22 : (-141966937/1000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-30280359/400000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-479003259/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-251468593/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (832759/4194304) := rpow_mid 23 (by norm_num) rp250 rp251 h1 h2
  have hx23r : (179251501083291644711/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (89646915127655973777/2048000000000000000) := imul_nn (179251501083291644711/4096000000000000000) (89646915127655973777/2048000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1589499/262144) (1592325/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12429/2048) (1413/262144) (by norm_num) hx23
  have hc23r : (1219946007/1250000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1956527961/2000000000) := cos_encl2 _ (12429/2048) (isub (1219946007/1250000000) (1956527961/2000000000) (imul_nn (9771032957/10000000000) (1221396863/1250000000) pt375.1 hd23.1 (by norm_num)) (imul_nx (-11464901/10000000000) (11464901/10000000000) pt375.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2179671089/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-414860731/2000000000) := sin_encl2 _ (12429/2048) (iadd (-2179671089/10000000000) (-414860731/2000000000) (imul_py (-1063501411/5000000000) (-1063485961/5000000000) pt375.2 hd23.1 (by norm_num)) (imul_px (-52668267/10000000000) (52668267/10000000000) pt375.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (1219946007/1250000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (1956527961/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2179671089/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-414860731/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (957062043/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (485574087/2500000000) := imul_nn (957062043/5000000000) (485574087/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-432763271/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-16273157/400000000) := imul_px (-432763271/10000000000) (-16273157/400000000) hp23 hs23 (by norm_num)
  have hS23 : (123613679/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1185287373/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2348776307/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-166417189/1000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (804631/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3258733/16777216) := rpow_mid 24 (by norm_num) rp253 rp254 h1 h2
  have hx24r : (363369140800385053337/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (90863737063503770213/2048000000000000000) := imul_nn (363369140800385053337/8192000000000000000) (90863737063503770213/2048000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (196093/524288) (201731/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (777/2048) (2819/524288) (by norm_num) hx24
  have hc24r : (9268842713/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (290900123/312500000) := cos_encl2 _ (777/2048) (isub (9268842713/10000000000) (290900123/312500000) (imul_nn (2322189047/2500000000) (9288890461/10000000000) pt376.1 hd24.1 (by norm_num)) (imul_px (-796539/400000000) (796539/400000000) pt376.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (3653583051/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1876762947/5000000000) := sin_encl2 _ (777/2048) (iadd (3653583051/10000000000) (1876762947/5000000000) (imul_nn (462940963/1250000000) (3703581241/10000000000) pt376.2 hd24.1 (by norm_num)) (imul_px (-49944653/10000000000) (49944653/10000000000) pt376.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9268842713/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (290900123/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (3653583051/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1876762947/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1778125329/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1808101331/10000000000) := imul_nn (1778125329/10000000000) (1808101331/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (175224911/2500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (729068441/10000000000) := imul_nn (175224911/2500000000) (729068441/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (454516009/2000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (93543397/312500000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1647876663/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-935103449/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-724961327/5000000000) (-1091903693/10000000000) hM hS24 (by norm_num)
  have e2 := imul_px (-23005098473/10000000000) (-203927847/156250000) hT hI24 (by norm_num)
  have e3 := icmul (5334375987/1250000000) (5424303993/1250000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (18219986769/10000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (29251146043/10000000000) := iadd (18219986769/10000000000) (29251146043/10000000000) (iadd (-24455021127/10000000000) (-14143285901/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (792968703/250000000) (8357810199/2000000000) hT hS24 (by norm_num)
  have f2 := imul_nx (89857597/2000000000) (798190259/10000000000) hM hI24 (by norm_num)
  have f3 := icmul (525674733/312500000) (2187205323/1250000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (13422915277/10000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (12259085777/5000000000) := isub (13422915277/10000000000) (12259085777/5000000000) (isub (30920557861/10000000000) (4133976301/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (133/256) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-875799083/10000000000) (-427166827/5000000000) hM hr24 (by norm_num)
  have u2 := imul_nn (9782563793/10000000000) (2544530737/2500000000) hT hi24 (by norm_num)
  have hY := iadd (890676471/1000000000) (4661894647/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (24817567839/10000000000) (12620953407/5000000000) hT hr24 (by norm_num)
  have v2 := imul_py (-353142527/10000000000) (-2694083/80000000) hM hi24 (by norm_num)
  have hYI := isub (12577164107/5000000000) (25595049341/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2516479493/10000000000) (-77419281/312500000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-975728951693/5000000000) (-1950498705059/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1090402603/2500000000) (5453300477/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-352843363251/10000000000) (-86705778791/2500000000) hw hr24 (by norm_num)
  have g2 := imul_nn (152852559/5000000000) (24848933/625000000) hwi hi24 (by norm_num)
  have hZ := iadd (-352537658133/10000000000) (-86606383059/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (387774497/5000000000) (493005993/5000000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-14227463713/1000000000) (-136710384799/10000000000) hw hi24 (by norm_num)
  have hZI := isub (137485933793/10000000000) (35815162279/2500000000) g3 g4 (by norm_num)
  have hPR2 : (12334003031/10000000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (23594897257/10000000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6892327/62500000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (12438440257/10000000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (12334003031/10000000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6892327/62500000)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 24 σ t (33/64) (133/256) (28591/2048) (3258733/16777216) (12334003031/10000000000) (6892327/62500000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (57155/4096) ≤ t) (h4 : t ≤ (114337/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57155/4096) ≤ t ∧ t ≤ (114337/8192) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp278 rp279 h1 h2
  have hx2r : (3961682710485044517/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39626184591892038529/4096000000000000000) := imul_nn (3961682710485044517/409600000000000000) (39626184591892038529/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3553509/1048576) (3556123/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6943/2048) (1307/1048576) (by norm_num) hx2
  have hc2r : (-4847891087/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9689642271/10000000000) := cos_encl2 _ (6943/2048) (isub (-4847891087/5000000000) (-9689642271/10000000000) (imul_py (-2423178997/2500000000) (-9692708457/10000000000) pt334.1 hd2.1 (by norm_num)) (imul_nx (-1533093/5000000000) (1533093/5000000000) pt334.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2472011751/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2447846821/10000000000) := sin_encl2 _ (6943/2048) (iadd (-2472011751/10000000000) (-2447846821/10000000000) (imul_py (-1229965121/5000000000) (-245992833/1000000000) pt334.2 hd2.1 (by norm_num)) (imul_nx (-12081509/10000000000) (12081509/10000000000) pt334.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4847891087/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9689642271/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2472011751/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2447846821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1690940961/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6741200693/10000000000) := imul_px (-1690940961/2500000000) (-6741200693/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1724471879/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-665233/3906250) := imul_px (-1724471879/10000000000) (-665233/3906250) hp2 hs2 (by norm_num)
  have hS2 : (809059039/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3258799307/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1724471879/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-665233/3906250) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp280 rp281 h1 h2
  have hx3r : (6279118535877255859/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125612033249547338663/8192000000000000000) := imul_nn (6279118535877255859/409600000000000000) (125612033249547338663/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2897363/1048576) (2901549/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5663/2048) (2093/1048576) (by norm_num) hx3
  have hc3r : (-2326767913/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9292377161/10000000000) := cos_encl2 _ (5663/2048) (isub (-2326767913/2500000000) (-9292377161/10000000000) (imul_py (-929973367/1000000000) (-9299715143/10000000000) pt335.1 hd3.1 (by norm_num)) (imul_px (-3668991/5000000000) (3668991/5000000000) pt335.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (182884951/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3694831633/10000000000) := sin_encl2 _ (5663/2048) (iadd (182884951/500000000) (3694831633/10000000000) (imul_nn (114883177/312500000) (3676268989/10000000000) pt335.2 hd3.1 (by norm_num)) (imul_nx (-4640661/2500000000) (4640661/2500000000) pt335.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2326767913/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9292377161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (182884951/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3694831633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2629685147/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1307144447/2500000000) := imul_px (-2629685147/5000000000) (-1307144447/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (41161833/200000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1043963583/5000000000) := imul_nn (41161833/200000000) (1043963583/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1011567069/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1969778481/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (333619771/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (192465343/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp282 rp283 h1 h2
  have hx4r : (7923365420975404449/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7925236918373331143/409600000000000000) := imul_nn (7923365420975404449/409600000000000000) (7925236918373331143/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (518621/1048576) (523811/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (509/1024) (2595/1048576) (by norm_num) hx4
  have hc4r : (8778005617/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8801634681/10000000000) := cos_encl2 _ (509/1024) (isub (8778005617/10000000000) (8801634681/10000000000) (imul_nn (878980669/1000000000) (1098729201/1250000000) pt336.1 hd4.1 (by norm_num)) (imul_px (-11801073/10000000000) (11801073/10000000000) pt336.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (474675687/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (479027737/1000000000) := sin_encl2 _ (509/1024) (iadd (474675687/1000000000) (479027737/1000000000) (imul_nn (2384254909/5000000000) (2384262211/5000000000) pt336.2 hd4.1 (by norm_num)) (imul_px (-5438237/2500000000) (5438237/2500000000) pt336.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8778005617/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8801634681/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (474675687/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (479027737/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2124344449/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2141630173/5000000000) := imul_nn (2124344449/5000000000) (2141630173/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2297502883/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (466231691/2000000000) := imul_nn (2297502883/10000000000) (466231691/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (55638869/250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (462696373/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1315561327/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2716089141/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp284 rp285 h1 h2
  have hx5r : (18397484777023531977/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18401830259407945163/819200000000000000) := imul_nn (18397484777023531977/819200000000000000) (18401830259407945163/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3783325/1048576) (3789155/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7395/2048) (2915/1048576) (by norm_num) hx5
  have hc5r : (-8931661127/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8906483863/10000000000) := cos_encl2 _ (7395/2048) (isub (-8931661127/10000000000) (-8906483863/10000000000) (imul_py (-139360777/156250000) (-4459527631/5000000000) pt337.1 hd5.1 (by norm_num)) (imul_nx (-12571399/10000000000) (12571399/10000000000) pt337.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4546944477/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1124334391/2500000000) := sin_encl2 _ (7395/2048) (iadd (-4546944477/10000000000) (-1124334391/2500000000) (imul_py (-2261074879/5000000000) (-4522132283/10000000000) pt337.2 hd5.1 (by norm_num)) (imul_nx (-24794719/10000000000) (24794719/10000000000) pt337.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8931661127/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8906483863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4546944477/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1124334391/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3870754391/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3835650497/10000000000) := imul_px (-3870754391/10000000000) (-3835650497/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1970529899/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-387363079/2000000000) := imul_px (-1970529899/10000000000) (-387363079/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1645199631/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-190271079/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (132118551/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (389636873/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp286 rp287 h1 h2
  have hx6r : (20481602492735220151/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (40972880486645976893/1638400000000000000) := imul_nn (20481602492735220151/819200000000000000) (40972880486645976893/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (403193/65536) (403591/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (6303/1024) (199/65536) (by norm_num) hx6
  have hc6r : (9914385061/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2480544427/2500000000) := cos_encl2 _ (6303/1024) (isub (9914385061/10000000000) (2480544427/2500000000) (imul_nn (9918258521/10000000000) (1239788031/1250000000) pt338.1 hd6.1 (by norm_num)) (imul_nx (-193673/500000000) (193673/500000000) pt338.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1305750433/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1245510707/10000000000) := sin_encl2 _ (6303/1024) (iadd (-1305750433/10000000000) (-1245510707/10000000000) (imul_py (-1275633511/10000000000) (-1275627629/10000000000) pt338.2 hd6.1 (by norm_num)) (imul_px (-15058461/5000000000) (15058461/5000000000) pt338.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9914385061/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2480544427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1305750433/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1245510707/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (485134393/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1955704829/5000000000) := imul_nn (485134393/1250000000) (1955704829/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-514738297/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-487566361/10000000000) := imul_px (-514738297/10000000000) (-487566361/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2235875513/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1194620513/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (72927229/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (58341477/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp288 rp289 h1 h2
  have hx7r : (22243698913840606349/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55622382178159799187/2048000000000000000) := imul_nn (22243698913840606349/819200000000000000) (55622382178159799187/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1059171/524288) (1062557/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (259/128) (1693/524288) (by norm_num) hx7
  have hc7r : (-4402462021/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1086090049/2500000000) := cos_encl2 _ (259/128) (isub (-4402462021/10000000000) (-1086090049/2500000000) (imul_py (-437342251/1000000000) (-4373399707/10000000000) pt339.1 hd7.1 (by norm_num)) (imul_px (-29039511/10000000000) (29039511/10000000000) pt339.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8978782151/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9007073837/10000000000) := sin_encl2 _ (259/128) (iadd (8978782151/10000000000) (9007073837/10000000000) (imul_nn (179858091/200000000) (4496475719/5000000000) pt339.2 hd7.1 (by norm_num)) (imul_nx (-14122399/10000000000) (14122399/10000000000) pt339.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4402462021/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1086090049/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8978782151/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9007073837/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1601920553/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-62752293/400000000) := imul_px (-1601920553/10000000000) (-62752293/400000000) hp7 hc7 (by norm_num)
  have hi7 : (3242359881/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3277397201/10000000000) := imul_nn (3242359881/10000000000) (3277397201/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (7924437/125000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (820433701/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3388214339/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1784552293/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp290 rp291 h1 h2
  have hx8r : (23770096262931517331/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (237757107551149282999/8192000000000000000) := imul_nn (23770096262931517331/819200000000000000) (237757107551149282999/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2035857/524288) (2039663/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (995/256) (1903/524288) (by norm_num) hx8
  have hc8r : (-737463567/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-457835253/625000000) := cos_encl2 _ (995/256) (isub (-737463567/1000000000) (-457835253/625000000) (imul_py (-1837506017/2500000000) (-146999513/200000000) pt340.1 hd8.1 (by norm_num)) (imul_nx (-12305801/5000000000) (12305801/5000000000) pt340.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-170183081/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3376961017/5000000000) := sin_encl2 _ (995/256) (iadd (-170183081/250000000) (-3376961017/5000000000) (imul_py (-6780644971/10000000000) (-6780600303/10000000000) pt340.2 hd8.1 (by norm_num)) (imul_nx (-26678269/10000000000) (26678269/10000000000) pt340.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-737463567/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-457835253/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-170183081/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3376961017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2503555697/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-30833859/125000000) := imul_px (-2503555697/10000000000) (-30833859/125000000) hp8 hc8 (by norm_num)
  have hi8 : (-2310963367/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2274284017/10000000000) := imul_px (-2310963367/10000000000) (-2274284017/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1869600737/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1646275019/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (269312743/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1294820569/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp292 rp293 h1 h2
  have hx9r : (6279118535879907851/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251224066498993260407/8192000000000000000) := imul_nn (6279118535879907851/204800000000000000) (251224066498993260407/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2897747/524288) (2901677/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11327/2048) (1965/524288) (by norm_num) hx9
  have hc9r : (3637341011/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3662980449/5000000000) := cos_encl2 _ (11327/2048) (isub (3637341011/5000000000) (3662980449/5000000000) (imul_nn (3650147911/5000000000) (3650173549/5000000000) pt341.1 hd9.1 (by norm_num)) (imul_nx (-128069/50000000) (128069/50000000) pt341.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1372292391/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3403345713/5000000000) := sin_encl2 _ (11327/2048) (iadd (-1372292391/2000000000) (-3403345713/5000000000) (imul_py (-6834100691/10000000000) (-683405269/1000000000) pt341.2 hd9.1 (by norm_num)) (imul_px (-1710079/625000000) (1710079/625000000) pt341.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3637341011/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3662980449/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1372292391/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3403345713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2303177949/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (73106503/312500000) := imul_nn (2303177949/10000000000) (73106503/312500000) hp9 hc9 (by norm_num)
  have hi9 : (-2191079077/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1724009/8000000) := imul_px (-2191079077/10000000000) (-1724009/8000000) hp9 hs9 (by norm_num)
  have hS9 : (108394303/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (693133077/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-222765621/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-860190681/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp294 rp295 h1 h2
  have hx10r : (2632085019800424041/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131635335888881113053/4096000000000000000) := imul_nn (2632085019800424041/81920000000000000) (131635335888881113053/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (748613/1048576) (756667/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (735/1024) (4027/1048576) (by norm_num) hx10
  have hc10r : (3753702869/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3778989611/5000000000) := cos_encl2 _ (735/1024) (isub (3753702869/5000000000) (3778989611/5000000000) (imul_nn (58848943/78125000) (58849377/78125000) pt342.1 hd10.1 (by norm_num)) (imul_px (-12629483/5000000000) (12629483/5000000000) pt342.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1637028363/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3303009987/5000000000) := sin_encl2 _ (735/1024) (iadd (1637028363/2500000000) (3303009987/5000000000) (imul_nn (6577042461/10000000000) (1315418193/2000000000) pt342.2 hd10.1 (by norm_num)) (imul_px (-28929009/10000000000) (28929009/10000000000) pt342.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3753702869/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3778989611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1637028363/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3303009987/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2249324849/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2284939117/10000000000) := imul_nn (2249324849/10000000000) (2284939117/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (490476831/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (249642679/1250000000) := imul_nn (490476831/2500000000) (249642679/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (2682902061/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1489036097/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (848079219/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1136950751/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp296 rp297 h1 h2
  have hx11r : (13705170431673734027/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274168151806049333631/8192000000000000000) := imul_nn (13705170431673734027/409600000000000000) (274168151806049333631/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (267889/131072) (268943/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (2097/1024) (527/131072) (by norm_num) hx11
  have hc11r : (-4627369707/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4555896901/10000000000) := cos_encl2 _ (2097/1024) (isub (-4627369707/10000000000) (-4555896901/10000000000) (imul_py (-2295825931/5000000000) (-2295807373/5000000000) pt343.1 hd11.1 (by norm_num)) (imul_px (-7143569/2000000000) (7143569/2000000000) pt343.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4432487819/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8901970671/10000000000) := sin_encl2 _ (2097/1024) (iadd (4432487819/5000000000) (8901970671/10000000000) (imul_nn (8883437251/10000000000) (4441754529/5000000000) pt343.2 hd11.1 (by norm_num)) (imul_nx (-18461613/10000000000) (18461613/10000000000) pt343.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4627369707/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4555896901/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4432487819/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8901970671/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1331368723/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-259716561/2000000000) := imul_px (-1331368723/10000000000) (-259716561/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (2526814189/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2561240201/10000000000) := imul_nn (2526814189/10000000000) (2561240201/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (675766669/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1679489389/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (105465419/312500000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (462273869/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp298 rp299 h1 h2
  have hx12r : (28404967913715917153/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284116771616912658941/8192000000000000000) := imul_nn (28404967913715917153/819200000000000000) (284116771616912658941/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (213523/65536) (214061/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (6681/2048) (269/65536) (by norm_num) hx12
  have hc12r : (-124153597/125000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9922326611/10000000000) := cos_encl2 _ (6681/2048) (isub (-124153597/125000000) (-9922326611/10000000000) (imul_py (-9927349/10000000) (-9927265371/10000000000) pt344.1 hd12.1 (by norm_num)) (imul_nx (-123469/250000000) (123469/250000000) pt344.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1243969381/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-581231683/5000000000) := sin_encl2 _ (6681/2048) (iadd (-1243969381/10000000000) (-581231683/5000000000) (imul_py (-601610721/5000000000) (-240642261/2000000000) pt344.2 hd12.1 (by norm_num)) (imul_nx (-40747939/10000000000) (40747939/10000000000) pt344.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-124153597/125000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9922326611/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1243969381/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-581231683/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-273137357/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2702273631/10000000000) := imul_px (-273137357/1000000000) (-2702273631/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-342090883/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-316588459/10000000000) := imul_px (-342090883/10000000000) (-316588459/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-172480029/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-511392121/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (121312101/400000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3381602493/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (553225/2097152) := rpow_mid 13 (by norm_num) rp300 rp301 h1 h2
  have hx13r : (29319936105132107169/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29326861468418185891/819200000000000000) := imul_nn (29319936105132107169/819200000000000000) (29326861468418185891/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4587527/1048576) (4596729/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8969/2048) (4601/1048576) (by norm_num) hx13
  have hc13r : (-82755317/250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3227244793/10000000000) := cos_encl2 _ (8969/2048) (isub (-82755317/250000000) (-3227244793/10000000000) (imul_py (-3268744471/10000000000) (-1634356501/5000000000) pt345.1 hd13.1 (by norm_num)) (imul_nx (-41468209/10000000000) (41468209/10000000000) pt345.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9465020511/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9436243973/10000000000) := sin_encl2 _ (8969/2048) (iadd (-9465020511/10000000000) (-9436243973/10000000000) (imul_py (-2362669433/2500000000) (-73832709/78125000) pt345.2 hd13.1 (by norm_num)) (imul_nx (-14342779/10000000000) (14342779/10000000000) pt345.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-82755317/250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3227244793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9465020511/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9436243973/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-873228269/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-84285327/1000000000) := imul_px (-873228269/10000000000) (-84285327/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2496855723/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2464445557/10000000000) := imul_px (-2496855723/10000000000) (-2464445557/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2253068501/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-233204689/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (267973401/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (114644617/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4258639/16777216) := rpow_mid 14 (by norm_num) rp302 rp303 h1 h2
  have hx14r : (377088304185266149/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37717737237040246403/1024000000000000000) := imul_nn (377088304185266149/10240000000000000) (37717737237040246403/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1417963/262144) (1420309/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11087/2048) (1173/262144) (by norm_num) hx14
  have hc14r : (6416983219/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6485427293/10000000000) := cos_encl2 _ (11087/2048) (isub (6416983219/10000000000) (6485427293/10000000000) (imul_nn (6451172963/10000000000) (6451237549/10000000000) pt346.1 hd14.1 (by norm_num)) (imul_nx (-2136859/625000000) (2136859/625000000) pt346.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7669647953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-951479691/1250000000) := sin_encl2 _ (11087/2048) (iadd (-7669647953/10000000000) (-951479691/1250000000) (imul_py (-1910195247/2500000000) (-7640704493/10000000000) pt346.2 hd14.1 (by norm_num)) (imul_px (-5773393/2000000000) (5773393/2000000000) pt346.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6416983219/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6485427293/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7669647953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-951479691/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (403036397/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (205778283/1250000000) := imul_nn (403036397/2500000000) (205778283/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-973411259/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1912330119/10000000000) := imul_px (-973411259/5000000000) (-1912330119/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-640922913/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-13713203/625000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-352718929/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-995173183/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (513587/2097152) := rpow_mid 15 (by norm_num) rp304 rp305 h1 h2
  have hx15r : (30955721848788628801/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1209493499388771883/32000000000000000) := imul_nn (30955721848788628801/819200000000000000) (1209493499388771883/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (92935/1048576) (102649/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (191/2048) (4857/1048576) (by norm_num) hx15
  have hc15r : (497606117/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1245107049/1250000000) := cos_encl2 _ (191/2048) (isub (497606117/500000000) (1245107049/1250000000) (imul_nn (248910899/250000000) (2489135693/2500000000) pt347.1 hd15.1 (by norm_num)) (imul_px (-215681/500000000) (215681/500000000) pt347.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (885137171/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (977384499/10000000000) := sin_encl2 _ (191/2048) (iadd (885137171/10000000000) (977384499/10000000000) (imul_nn (931255839/10000000000) (931265831/10000000000) pt347.2 hd15.1 (by norm_num)) (imul_px (-11529667/2500000000) (11529667/2500000000) pt347.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (497606117/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1245107049/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (885137171/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (977384499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2411599483/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (243938749/1000000000) := imul_nn (2411599483/10000000000) (243938749/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (42897309/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (239358889/10000000000) := imul_nn (42897309/2000000000) (239358889/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (177067657/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1109988121/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1196389171/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-377907147/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (124163/524288) := rpow_mid 16 (by norm_num) rp306 rp307 h1 h2
  have hx16r : (15846730841956101451/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79252369183708042953/2048000000000000000) := imul_nn (15846730841956101451/409600000000000000) (79252369183708042953/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (518501/524288) (523419/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2035/2048) (2459/524288) (by norm_num) hx16
  have hc16r : (1354240687/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5495632307/10000000000) := cos_encl2 _ (2035/2048) (isub (1354240687/2500000000) (5495632307/10000000000) (imul_nn (4262709/7812500) (1091265507/2000000000) pt348.1 hd16.1 (by norm_num)) (imul_px (-9826193/2500000000) (9826193/2500000000) pt348.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (417728037/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8405835127/10000000000) := sin_encl2 _ (2035/2048) (iadd (417728037/500000000) (8405835127/10000000000) (imul_nn (4190075923/5000000000) (8380244021/10000000000) pt348.2 hd16.1 (by norm_num)) (imul_px (-12795553/5000000000) (12795553/5000000000) pt348.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1354240687/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5495632307/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (417728037/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8405835127/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (39657383/312500000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (65074367/500000000) := imul_nn (39657383/312500000) (65074367/500000000) hp16 hc16 (by norm_num)
  have hi16 : (48930743/250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (398137553/2000000000) := imul_nn (48930743/250000000) (398137553/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (1519856413/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1760731791/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (760840549/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1234873471/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3850025/16777216) := rpow_mid 17 (by norm_num) rp308 rp309 h1 h2
  have hx17r : (8096615433973964989/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (323941114119457900407/8192000000000000000) := imul_nn (8096615433973964989/204800000000000000) (323941114119457900407/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (962141/524288) (967075/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (471/256) (2467/524288) (by norm_num) hx17
  have hc17r : (-2703493993/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2612741581/10000000000) := cos_encl2 _ (471/256) (isub (-2703493993/10000000000) (-2612741581/10000000000) (imul_py (-2658132501/10000000000) (-2658103073/10000000000) pt349.1 hd17.1 (by norm_num)) (imul_px (-11340373/2500000000) (11340373/2500000000) pt349.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1925526207/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9652753067/10000000000) := sin_encl2 _ (471/256) (iadd (1925526207/2000000000) (9652753067/10000000000) (imul_nn (9640138689/10000000000) (9640245413/10000000000) pt349.2 hd17.1 (by norm_num)) (imul_nx (-6253827/5000000000) (6253827/5000000000) pt349.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2703493993/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2612741581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1925526207/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9652753067/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-310198053/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-148242599/2500000000) := imul_px (-310198053/5000000000) (-148242599/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (21850229/100000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2215107717/10000000000) := imul_nn (21850229/100000000) (2215107717/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (30241459/125000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1464246593/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2945863449/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (862495297/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3737377/16777216) := rpow_mid 18 (by norm_num) rp310 rp311 h1 h2
  have hx18r : (4129979945562538193/102400000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16523821784133807461/409600000000000000) := imul_nn (4129979945562538193/102400000000000000) (16523821784133807461/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1380303/524288) (1385521/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (2701/1024) (2609/524288) (by norm_num) hx18
  have hc18r : (-878110171/1000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-43664691/50000000) := cos_encl2 _ (2701/1024) (isub (-878110171/1000000000) (-43664691/50000000) (imul_py (-8757074169/10000000000) (-8756965741/10000000000) pt350.1 hd18.1 (by norm_num)) (imul_px (-24027541/10000000000) (24027541/10000000000) pt350.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4784783901/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (304499929/625000000) := sin_encl2 _ (2701/1024) (iadd (4784783901/10000000000) (304499929/625000000) (imul_nn (482836149/1000000000) (193136851/400000000) pt350.2 hd18.1 (by norm_num)) (imul_nx (-43577589/10000000000) (43577589/10000000000) pt350.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-878110171/1000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-43664691/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4784783901/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (304499929/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1956122373/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-38470989/200000000) := imul_px (-1956122373/10000000000) (-38470989/200000000) hp18 hc18 (by norm_num)
  have hi18 : (1053914299/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (542655483/5000000000) := imul_nn (1053914299/10000000000) (542655483/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (463194347/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (125617967/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (999944437/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2267646077/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (56779/262144) := rpow_mid 19 (by norm_num) rp312 rp313 h1 h2
  have hx19r : (33657881970840819069/819200000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42082289945131962029/1024000000000000000) := imul_nn (33657881970840819069/819200000000000000) (42082289945131962029/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (887925/262144) (890507/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6947/2048) (1291/262144) (by norm_num) hx19
  have hc19r : (-4850050381/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4837783829/5000000000) := cos_encl2 _ (6947/2048) (isub (-4850050381/5000000000) (-4837783829/5000000000) (imul_py (-1210986619/1250000000) (-2421943867/2500000000) pt351.1 hd19.1 (by norm_num)) (imul_nx (-1220781/1000000000) (1220781/1000000000) pt351.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2526567309/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2431115877/10000000000) := sin_encl2 _ (6947/2048) (iadd (-2526567309/10000000000) (-2431115877/10000000000) (imul_py (-154928539/625000000) (-1239413281/5000000000) pt351.2 hd19.1 (by norm_num)) (imul_nx (-9542137/2000000000) (9542137/2000000000) pt351.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4850050381/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4837783829/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2526567309/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2431115877/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2100990377/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1035854021/5000000000) := imul_px (-2100990377/10000000000) (-1035854021/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-547241079/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-260272187/5000000000) := imul_px (-547241079/10000000000) (-260272187/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-163779603/1000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-533382153/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3452536669/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (200737389/500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1769149/8388608) := rpow_mid 20 (by norm_num) rp314 rp315 h1 h2
  have hx20r : (34244215618984903119/819200000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (342523040961445114919/8192000000000000000) := imul_nn (34244215618984903119/819200000000000000) (342523040961445114919/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4302207/1048576) (4312705/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8413/2048) (5249/1048576) (by norm_num) hx20
  have hc20r : (-1431130313/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1128414831/2000000000) := cos_encl2 _ (8413/2048) (isub (-1431130313/2500000000) (-1128414831/2000000000) (imul_py (-1420833327/2500000000) (-5683262099/10000000000) pt352.1 hd20.1 (by norm_num)) (imul_nx (-5148493/1250000000) (5148493/1250000000) pt352.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-2064108487/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-409971559/500000000) := sin_encl2 _ (8413/2048) (iadd (-2064108487/2500000000) (-409971559/500000000) (imul_py (-822798411/1000000000) (-4113940509/5000000000) pt352.2 hd20.1 (by norm_num)) (imul_nx (-14224919/5000000000) (14224919/5000000000) pt352.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1431130313/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1128414831/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-2064108487/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-409971559/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-603647891/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-117606289/1000000000) := imul_px (-603647891/5000000000) (-117606289/1000000000) hp20 hc20 (by norm_num)
  have hi20 : (-870636813/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-213641439/1250000000) := imul_px (-870636813/5000000000) (-213641439/1250000000) hp20 hs20 (by norm_num)
  have hS20 : (-711272953/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-560706799/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1711263043/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (576404067/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3449737/16777216) := rpow_mid 21 (by norm_num) rp316 rp317 h1 h2
  have hx21r : (34801935985605680311/819200000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2175634762263034849/51200000000000000) := imul_nn (34801935985605680311/819200000000000000) (2175634762263034849/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5015743/1048576) (5026625/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9807/2048) (5441/1048576) (by norm_num) hx21
  have hc21r : (88670807/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (406427257/5000000000) := cos_encl2 _ (9807/2048) (isub (88670807/1250000000) (406427257/5000000000) (imul_nn (761105361/10000000000) (761115609/10000000000) pt353.1 hd21.1 (by norm_num)) (imul_nx (-10347781/2000000000) (10347781/2000000000) pt353.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9974942467/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-498345473/500000000) := sin_encl2 _ (9807/2048) (iadd (-9974942467/10000000000) (-498345473/500000000) (imul_py (-4985496541/5000000000) (-1994171769/2000000000) pt353.2 hd21.1 (by norm_num)) (imul_px (-789877/2000000000) (789877/2000000000) pt353.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (88670807/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (406427257/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9974942467/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-498345473/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (36033889/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (167139429/10000000000) := imul_nn (36033889/2500000000) (167139429/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1025525573/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2025167707/10000000000) := imul_px (-1025525573/5000000000) (-2025167707/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-84404883/312500000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2075687767/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-339788103/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (280448561/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3367361/16777216) := rpow_mid 22 (by norm_num) rp318 rp319 h1 h2
  have hx22r : (35333706284328130763/819200000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353420520989732336781/8192000000000000000) := imul_nn (35333706284328130763/819200000000000000) (353420520989732336781/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5696755/1048576) (5707533/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11137/2048) (5389/1048576) (by norm_num) hx22
  have hc22r : (3298651891/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6674286581/10000000000) := cos_encl2 _ (11137/2048) (isub (3298651891/5000000000) (6674286581/10000000000) (imul_nn (6635751363/10000000000) (6635839/10000000) pt354.1 hd22.1 (by norm_num)) (imul_nx (-38447581/10000000000) (38447581/10000000000) pt354.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3757561303/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1489363199/2000000000) := sin_encl2 _ (11137/2048) (iadd (-3757561303/5000000000) (-1489363199/2000000000) (imul_py (-74810187/100000000) (-7480919901/10000000000) pt354.2 hd22.1 (by norm_num)) (imul_px (-17051953/5000000000) (17051953/5000000000) pt354.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3298651891/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6674286581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3757561303/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1489363199/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (130825323/1000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (669799219/5000000000) := imul_nn (130825323/1000000000) (669799219/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-188545367/1250000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-738356259/5000000000) := imul_px (-188545367/1250000000) (-738356259/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-696351513/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-736089329/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1848151039/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1196263957/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1645243/8388608) := rpow_mid 23 (by norm_num) rp320 rp321 h1 h2
  have hx23r : (17920917191137661393/409600000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (358503002166793783839/8192000000000000000) := imul_nn (17920917191137661393/409600000000000000) (358503002166793783839/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6346759/1048576) (6358009/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12407/2048) (5625/1048576) (by norm_num) hx23
  have hc23r : (4867825063/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9759735449/10000000000) := cos_encl2 _ (12407/2048) (isub (4867825063/5000000000) (9759735449/10000000000) (imul_nn (9747622659/10000000000) (2436940729/2500000000) pt355.1 hd23.1 (by norm_num)) (imul_nx (-11972533/10000000000) (11972533/10000000000) pt355.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2284132951/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-435903737/2000000000) := sin_encl2 _ (12407/2048) (iadd (-2284132951/10000000000) (-435903737/2000000000) (imul_py (-3570947/16000000) (-2231809761/10000000000) pt355.2 hd23.1 (by norm_num)) (imul_px (-13072769/2500000000) (13072769/2500000000) pt355.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4867825063/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9759735449/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2284132951/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-435903737/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1886189017/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (957079913/5000000000) := imul_nn (1886189017/10000000000) (957079913/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-447982997/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-422260881/10000000000) := imul_px (-447982997/10000000000) (-422260881/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (493485991/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1178070497/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-574033509/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-809262419/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-28301303/500000000) (-235176917/10000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-6409498957/2000000000) (-22584664823/10000000000) hT hI23 (by norm_num)
  have e3 := icmul (43382347391/10000000000) (22012837999/5000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (5384413273/5000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (10602917129/5000000000) := iadd (5384413273/5000000000) (10602917129/5000000000) (iadd (-6522704169/2000000000) (-1140992087/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3443016579/5000000000) (16442510549/10000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (771328243/10000000000) (1103220651/10000000000) hM hI23 (by norm_num)
  have f3 := icmul (-10303608931/10000000000) (-9712000263/10000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (1549481277/1000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (25974791237/10000000000) := isub (1549481277/1000000000) (25974791237/10000000000) (isub (5782812507/10000000000) (7835591153/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (133/256) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (5/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-919693979/10000000000) (-898886953/10000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-50020539/80000000) (-92065127/156250000) hT hi23 (by norm_num)
  have hY := iadd (-3586130677/5000000000) (-6791055081/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (26319612613/10000000000) (6679055543/2500000000) hT hr23 (by norm_num)
  have v2 := imul_nx (201233701/10000000000) (215241831/10000000000) hM hi23 (by norm_num)
  have hYI := isub (13052185391/5000000000) (26514988471/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1257476807/5000000000) (-2475891113/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-975268120841/5000000000) (-1949577260613/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1090145111/2000000000) (6542415619/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-373363811299/10000000000) (-91931780419/2500000000) hw hr23 (by norm_num)
  have g2 := imul_px (-36636137/1250000000) (-230162817/10000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-74731380079/2000000000) (-367957284493/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1028109867/10000000000) (250464583/2000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (20580755291/2500000000) (87380707131/10000000000) hw hi23 (by norm_num)
  have hZI := isub (-5397037329/625000000) (-81070698249/10000000000) g3 g4 (by norm_num)
  have hPR2 : (200164449/156250000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (366543537/156250000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (481111701/2500000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (12628871433/10000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (200164449/156250000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (481111701/2500000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (133/256) (67/128) (114337/8192) (1645243/8388608) (200164449/156250000) (481111701/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

end RB2_H_c48
end EM

#print axioms EM.RB2_H_c48.tile0
#print axioms EM.RB2_H_c48.tile1
#print axioms EM.RB2_H_c48.tile2
#print axioms EM.RB2_H_c48.tile3
#print axioms EM.RB2_H_c48.tile4
#print axioms EM.RB2_H_c48.tile5
#print axioms EM.RB2_H_c48.tile6
#print axioms EM.RB2_H_c48.tile7
#print axioms EM.RB2_H_c48.tile8
#print axioms EM.RB2_H_c48.tile9
