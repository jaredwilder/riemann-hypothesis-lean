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
namespace RB2_H_c49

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

theorem logb34 : (3526360524615213/1000000000000000) ≤ Real.log (((34:ℕ)):ℝ) ∧ Real.log (((34:ℕ)):ℝ) ≤ (705272104923413/200000000000000) :=
  log_next 33 (by norm_num) 40 (874126890366383/250000000000000) (3496507561467383/1000000000000000) (3526360524615213/1000000000000000) (705272104923413/200000000000000) logb33.1 logb33.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb35 : (711069612297693/200000000000000) ≤ Real.log (((35:ℕ)):ℝ) ∧ Real.log (((35:ℕ)):ℝ) ≤ (1777674030745159/500000000000000) :=
  log_next 34 (by norm_num) 40 (3526360524615213/1000000000000000) (705272104923413/200000000000000) (711069612297693/200000000000000) (1777674030745159/500000000000000) logb34.1 logb34.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb36 : (3583518938455161/1000000000000000) ≤ Real.log (((36:ℕ)):ℝ) ∧ Real.log (((36:ℕ)):ℝ) ≤ (716703787691403/200000000000000) :=
  log_next 35 (by norm_num) 40 (711069612297693/200000000000000) (1777674030745159/500000000000000) (3583518938455161/1000000000000000) (716703787691403/200000000000000) logb35.1 logb35.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb37 : (144436716505731/40000000000000) ≤ Real.log (((37:ℕ)):ℝ) ∧ Real.log (((37:ℕ)):ℝ) ≤ (361091791264513/100000000000000) :=
  log_next 36 (by norm_num) 40 (3583518938455161/1000000000000000) (716703787691403/200000000000000) (144436716505731/40000000000000) (361091791264513/100000000000000) logb36.1 logb36.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((-1210986619/1250000000) ≤ Real.cos (6947/2048) ∧ Real.cos (6947/2048) ≤ (-9687892951/10000000000)) ∧ ((-154928539/625000000) ≤ Real.sin (6947/2048) ∧ Real.sin (6947/2048) ≤ (-2478856623/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 134 256 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5851881/8388608) :=
  rpow_hi 2 (by norm_num) (133/256) 133 256 (5851881/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-2328505777/2500000000) ≤ Real.cos (5671/2048) ∧ Real.cos (5671/2048) ≤ (-9314023107/10000000000)) ∧ ((909978487/2500000000) ≤ Real.sin (5671/2048) ∧ Real.sin (5671/2048) ≤ (3639913949/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 134 256 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (18517/32768) :=
  rpow_hi 3 (by norm_num) (133/256) 133 256 (18517/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((876879337/1000000000) ≤ Real.cos (1027/2048) ∧ Real.cos (1027/2048) ≤ (8768793371/10000000000)) ∧ ((4807105451/10000000000) ≤ Real.sin (1027/2048) ∧ Real.sin (1027/2048) ≤ (1201776363/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 134 256 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (8164527/16777216) :=
  rpow_hi 4 (by norm_num) (133/256) 133 256 (8164527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-8894672303/10000000000) ≤ Real.cos (3703/1024) ∧ Real.cos (3703/1024) ≤ (-4447336151/5000000000)) ∧ ((-2284994783/5000000000) ≤ Real.sin (3703/1024) ∧ Real.sin (3703/1024) ≤ (-913997913/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 134 256 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3635409/8388608) :=
  rpow_hi 5 (by norm_num) (133/256) 133 256 (3635409/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9925608361/10000000000) ≤ Real.cos (6309/1024) ∧ Real.cos (6309/1024) ≤ (4962804181/5000000000)) ∧ ((-608748441/5000000000) ≤ Real.sin (6309/1024) ∧ Real.sin (6309/1024) ≤ (-1217496881/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 134 256 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3306863/8388608) :=
  rpow_hi 6 (by norm_num) (133/256) 133 256 (3306863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-4430418183/10000000000) ≤ Real.cos (4157/2048) ∧ Real.cos (4157/2048) ≤ (-2215209091/5000000000)) ∧ ((4482504733/5000000000) ≤ Real.sin (4157/2048) ∧ Real.sin (4157/2048) ≤ (8965009467/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 134 256 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (6104713/16777216) :=
  rpow_hi 7 (by norm_num) (133/256) 133 256 (6104713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-7303500631/10000000000) ≤ Real.cos (3987/1024) ∧ Real.cos (3987/1024) ≤ (-730350063/1000000000)) ∧ ((-1366146091/2000000000) ≤ Real.sin (3987/1024) ∧ Real.sin (3987/1024) ≤ (-3415365227/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 134 256 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (2847781/8388608) :=
  rpow_hi 8 (by norm_num) (133/256) 133 256 (2847781/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((7350205289/10000000000) ≤ Real.cos (5671/1024) ∧ Real.cos (5671/1024) ≤ (735020529/1000000000)) ∧ ((-3390224263/5000000000) ≤ Real.sin (5671/1024) ∧ Real.sin (5671/1024) ≤ (-271217941/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 134 256 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5357489/16777216) :=
  rpow_hi 9 (by norm_num) (133/256) 133 256 (5357489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((59848859/80000000) ≤ Real.cos (743/1024) ∧ Real.cos (743/1024) ≤ (467569211/625000000)) ∧ ((3317869513/5000000000) ≤ Real.sin (743/1024) ∧ Real.sin (743/1024) ≤ (6635739027/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 134 256 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (317007/1048576) :=
  rpow_hi 10 (by norm_num) (133/256) 133 256 (317007/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-932182689/2000000000) ≤ Real.cos (2105/1024) ∧ Real.cos (2105/1024) ≤ (-1165228361/2500000000)) ∧ ((221184151/250000000) ≤ Real.sin (2105/1024) ∧ Real.sin (2105/1024) ≤ (8847366041/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 134 256 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4827075/16777216) :=
  rpow_hi 11 (by norm_num) (133/256) 133 256 (4827075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9917019427/10000000000) ≤ Real.cos (3349/1024) ∧ Real.cos (3349/1024) ≤ (-4958509713/5000000000)) ∧ ((-257116759/2000000000) ≤ Real.sin (3349/1024) ∧ Real.sin (3349/1024) ≤ (-642791897/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 134 256 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4613725/16777216) :=
  rpow_hi 12 (by norm_num) (133/256) 133 256 (4613725/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-3190184751/10000000000) ≤ Real.cos (4493/1024) ∧ Real.cos (4493/1024) ≤ (-12760739/40000000)) ∧ ((-1895496993/2000000000) ≤ Real.sin (4493/1024) ∧ Real.sin (4493/1024) ≤ (-2369371241/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 134 256 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (553225/2097152) :=
  rpow_hi 13 (by norm_num) (133/256) 133 256 (553225/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((1303628563/2000000000) ≤ Real.cos (11105/2048) ∧ Real.cos (11105/2048) ≤ (203691963/312500000)) ∧ ((-3791893137/5000000000) ≤ Real.sin (11105/2048) ∧ Real.sin (11105/2048) ≤ (-7583786273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 134 256 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4258639/16777216) :=
  rpow_hi 14 (by norm_num) (133/256) 133 256 (4258639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((1989594673/2000000000) ≤ Real.cos (209/2048) ∧ Real.cos (209/2048) ≤ (4973986683/5000000000)) ∧ ((1018737411/10000000000) ≤ Real.sin (209/2048) ∧ Real.sin (209/2048) ≤ (254684353/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (67/128) 134 256 (4065457/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (513587/2097152) :=
  rpow_hi 15 (by norm_num) (133/256) 133 256 (513587/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((1344586859/2500000000) ≤ Real.cos (1027/1024) ∧ Real.cos (1027/1024) ≤ (5378347437/10000000000)) ∧ ((4215251441/5000000000) ≤ Real.sin (1027/1024) ∧ Real.sin (1027/1024) ≤ (8430502883/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (67/128) 134 256 (982603/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (124163/524288) :=
  rpow_hi 16 (by norm_num) (133/256) 133 256 (124163/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-1373726349/5000000000) ≤ Real.cos (3787/2048) ∧ Real.cos (3787/2048) ≤ (-2747452697/10000000000)) ∧ ((150237039/156250000) ≤ Real.sin (3787/2048) ∧ Real.sin (3787/2048) ≤ (9615170497/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (67/128) 134 256 (3807645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3850025/16777216) :=
  rpow_hi 17 (by norm_num) (133/256) 133 256 (3850025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-2200372899/2500000000) ≤ Real.cos (5421/2048) ∧ Real.cos (5421/2048) ≤ (-1760298319/2000000000)) ∧ ((949394453/2000000000) ≤ Real.sin (5421/2048) ∧ Real.sin (5421/2048) ≤ (2373486133/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (67/128) 134 256 (923853/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3737377/16777216) :=
  rpow_hi 18 (by norm_num) (133/256) 133 256 (3737377/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9663223801/10000000000) ≤ Real.cos (6967/2048) ∧ Real.cos (6967/2048) ≤ (-48316119/50000000)) ∧ ((-10293381/40000000) ≤ Real.sin (6967/2048) ∧ Real.sin (6967/2048) ≤ (-2573345249/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (67/128) 134 256 (3592295/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (56779/262144) :=
  rpow_hi 19 (by norm_num) (133/256) 133 256 (56779/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-2801356089/5000000000) ≤ Real.cos (8433/2048) ∧ Real.cos (8433/2048) ≤ (-5602712177/10000000000)) ∧ ((-258846631/312500000) ≤ Real.sin (8433/2048) ∧ Real.sin (8433/2048) ≤ (-8283092191/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (67/128) 134 256 (3497129/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (1769149/8388608) :=
  rpow_hi 20 (by norm_num) (133/256) 133 256 (1769149/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((107914429/1250000000) ≤ Real.cos (2457/512) ∧ Real.cos (2457/512) ≤ (863315433/10000000000)) ∧ ((-9962664627/10000000000) ≤ Real.sin (2457/512) ∧ Real.sin (2457/512) ≤ (-4981332313/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (67/128) 134 256 (852237/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3449737/16777216) :=
  rpow_hi 21 (by norm_num) (133/256) 133 256 (3449737/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((6712198467/10000000000) ≤ Real.cos (5579/1024) ∧ Real.cos (5579/1024) ≤ (1678049617/2500000000)) ∧ ((-3706291669/5000000000) ≤ Real.sin (5579/1024) ∧ Real.sin (5579/1024) ≤ (-7412583337/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (67/128) 134 256 (1663471/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3367361/16777216) :=
  rpow_hi 22 (by norm_num) (133/256) 133 256 (3367361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((9771174903/10000000000) ≤ Real.cos (12429/2048) ∧ Real.cos (12429/2048) ≤ (1221396863/1250000000)) ∧ ((-1063501411/5000000000) ≤ Real.sin (12429/2048) ∧ Real.sin (12429/2048) ≤ (-2127002821/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (67/128) 134 256 (3250425/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (1645243/8388608) :=
  rpow_hi 23 (by norm_num) (133/256) 133 256 (1645243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((464444523/500000000) ≤ Real.cos (777/2048) ∧ Real.cos (777/2048) ≤ (9288890461/10000000000)) ∧ ((92589531/250000000) ≤ Real.sin (777/2048) ∧ Real.sin (777/2048) ≤ (3703581241/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (3178815/16777216) ≤ (((24:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (67/128) 134 256 (3178815/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3218529/16777216) :=
  rpow_hi 24 (by norm_num) (133/256) 133 256 (3218529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-4850533659/5000000000) ≤ Real.cos (867/256) ∧ Real.cos (867/256) ≤ (-9701067317/10000000000)) ∧ ((-2426786537/10000000000) ≤ Real.sin (867/256) ∧ Real.sin (867/256) ≤ (-303348317/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (135/256) 135 256 (5820275/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 134 256 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-9279854037/10000000000) ≤ Real.cos (1413/512) ∧ Real.cos (1413/512) ≤ (-2319963509/2500000000)) ∧ ((1863082731/5000000000) ≤ Real.sin (1413/512) ∧ Real.sin (1413/512) ≤ (3726165463/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (135/256) 135 256 (2349919/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 134 256 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((4411112657/5000000000) ≤ Real.cos (251/512) ∧ Real.cos (251/512) ≤ (1764445063/2000000000)) ∧ ((14713521/31250000) ≤ Real.sin (251/512) ∧ Real.sin (251/512) ≤ (4708326721/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (135/256) 135 256 (4038287/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 134 256 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-2238536619/2500000000) ≤ Real.cos (7379/2048) ∧ Real.cos (7379/2048) ≤ (-358165859/400000000)) ∧ ((-2226166037/5000000000) ≤ Real.sin (7379/2048) ∧ Real.sin (7379/2048) ≤ (-4452332073/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (135/256) 135 256 (1794991/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 134 256 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((9906709689/10000000000) ≤ Real.cos (3147/512) ∧ Real.cos (3147/512) ≤ (990670969/1000000000)) ∧ ((-272551143/2000000000) ≤ Real.sin (3147/512) ∧ Real.sin (3147/512) ≤ (-681377857/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (135/256) 135 256 (3260893/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 134 256 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-535674197/1250000000) ≤ Real.cos (1031/512) ∧ Real.cos (1031/512) ≤ (-171415743/400000000)) ∧ ((2258807787/2500000000) ≤ Real.sin (1031/512) ∧ Real.sin (1031/512) ≤ (9035231149/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (135/256) 135 256 (6012603/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 134 256 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-148383291/200000000) ≤ Real.cos (7939/2048) ∧ Real.cos (7939/2048) ≤ (-7419164549/10000000000)) ∧ ((-6704923369/10000000000) ≤ Real.sin (7939/2048) ∧ Real.sin (7939/2048) ≤ (-838115421/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (135/256) 135 256 (5603777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 134 256 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((112914283/156250000) ≤ Real.cos (11305/2048) ∧ Real.cos (11305/2048) ≤ (7226514113/10000000000)) ∧ ((-276485063/400000000) ≤ Real.sin (11305/2048) ∧ Real.sin (11305/2048) ≤ (-3456063287/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (135/256) 135 256 (5266303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((9:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (5311703/16777216) :=
  rpow_hi 9 (by norm_num) (67/128) 134 256 (5311703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((950763437/1250000000) ≤ Real.cos (1447/2048) ∧ Real.cos (1447/2048) ≤ (7606107497/10000000000)) ∧ ((1623020501/2500000000) ≤ Real.sin (1447/2048) ∧ Real.sin (1447/2048) ≤ (1298416401/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (135/256) 135 256 (4981681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((10:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (628337/2097152) :=
  rpow_hi 10 (by norm_num) (67/128) 134 256 (628337/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-4487235343/10000000000) ≤ Real.cos (2085/1024) ∧ Real.cos (2085/1024) ≤ (-2243617671/5000000000)) ∧ ((8936706271/10000000000) ≤ Real.sin (2085/1024) ∧ Real.sin (2085/1024) ≤ (279272071/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (135/256) 135 256 (1184371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((11:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (597759/2097152) :=
  rpow_hi 11 (by norm_num) (67/128) 134 256 (597759/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-9941296761/10000000000) ≤ Real.cos (13/4) ∧ Real.cos (13/4) ≤ (-248532419/250000000)) ∧ ((-540975673/5000000000) ≤ Real.sin (13/4) ∧ Real.sin (13/4) ≤ (-216390269/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (135/256) 135 256 (4525017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((12:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2284579/8388608) :=
  rpow_hi 12 (by norm_num) (67/128) 134 256 (2284579/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-677691429/2000000000) ≤ Real.cos (8943/2048) ∧ Real.cos (8943/2048) ≤ (-423557143/1250000000)) ∧ ((-9408419537/10000000000) ≤ Real.sin (8943/2048) ∧ Real.sin (8943/2048) ≤ (-588026221/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (135/256) 135 256 (2168995/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((13:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2190839/8388608) :=
  rpow_hi 13 (by norm_num) (67/128) 134 256 (2190839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((3174973443/5000000000) ≤ Real.cos (2765/512) ∧ Real.cos (2765/512) ≤ (6349946887/10000000000)) ∧ ((-3862582509/5000000000) ≤ Real.sin (2765/512) ∧ Real.sin (2765/512) ≤ (-7725165017/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (2085865/8388608) ≤ (((14:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (135/256) 135 256 (2085865/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((14:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4214963/16777216) :=
  rpow_hi 14 (by norm_num) (67/128) 134 256 (4214963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((9968343999/10000000000) ≤ Real.cos (163/2048) ∧ Real.cos (163/2048) ≤ (1246043/1250000)) ∧ ((198764607/2500000000) ≤ Real.sin (163/2048) ∧ Real.sin (163/2048) ≤ (795058429/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (2011339/8388608) ≤ (((15:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (135/256) 135 256 (2011339/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((15:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2032731/8388608) :=
  rpow_hi 15 (by norm_num) (67/128) 134 256 (2032731/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((5570387673/10000000000) ≤ Real.cos (2007/2048) ∧ Real.cos (2007/2048) ≤ (2785193837/5000000000)) ∧ ((8304864909/10000000000) ≤ Real.sin (2007/2048) ∧ Real.sin (2007/2048) ≤ (830486491/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (1944037/8388608) ≤ (((16:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (135/256) 135 256 (1944037/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((16:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3930417/16777216) :=
  rpow_hi 16 (by norm_num) (67/128) 134 256 (3930417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((-504272639/2000000000) ≤ Real.cos (3739/2048) ∧ Real.cos (3739/2048) ≤ (-1260681597/5000000000)) ∧ ((9676917259/10000000000) ≤ Real.sin (3739/2048) ∧ Real.sin (3739/2048) ≤ (483845863/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (1882869/8388608) ≤ (((17:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (135/256) 135 256 (1882869/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((17:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1903825/8388608) :=
  rpow_hi 17 (by norm_num) (67/128) 134 256 (1903825/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((-2171352089/2500000000) ≤ Real.cos (1343/512) ∧ Real.cos (1343/512) ≤ (-1737081671/2000000000)) ∧ ((1239044029/2500000000) ≤ Real.sin (1343/512) ∧ Real.sin (1343/512) ≤ (4956176117/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (913481/4194304) ≤ (((18:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (135/256) 135 256 (913481/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((18:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3695417/16777216) :=
  rpow_hi 18 (by norm_num) (67/128) 134 256 (3695417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-194463273/200000000) ≤ Real.cos (6917/2048) ∧ Real.cos (6917/2048) ≤ (-9723163649/10000000000)) ∧ ((-2336683257/10000000000) ≤ Real.sin (6917/2048) ∧ Real.sin (6917/2048) ≤ (-292085407/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (1775607/8388608) ≤ (((19:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (135/256) 135 256 (1775607/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((19:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (898075/4194304) :=
  rpow_hi 19 (by norm_num) (67/128) 134 256 (898075/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-1450811591/2500000000) ≤ Real.cos (8383/2048) ∧ Real.cos (8383/2048) ≤ (-5803246363/10000000000)) ∧ ((-254495387/312500000) ≤ Real.sin (8383/2048) ∧ Real.sin (8383/2048) ≤ (-8143852383/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (864111/4194304) ≤ (((20:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (135/256) 135 256 (864111/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((20:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1748567/8388608) :=
  rpow_hi 20 (by norm_num) (67/128) 134 256 (1748567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((122995941/2000000000) ≤ Real.cos (9777/2048) ∧ Real.cos (9777/2048) ≤ (307489853/5000000000)) ∧ ((-1996214417/2000000000) ≤ Real.sin (9777/2048) ∧ Real.sin (9777/2048) ≤ (-2495268021/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (3368647/16777216) ≤ (((21:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (135/256) 135 256 (3368647/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((21:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3408953/16777216) :=
  rpow_hi 21 (by norm_num) (67/128) 134 256 (3408953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((6521845059/10000000000) ≤ Real.cos (5553/1024) ∧ Real.cos (5553/1024) ≤ (326092253/500000000)) ∧ ((-7580602683/10000000000) ≤ Real.sin (5553/1024) ∧ Real.sin (5553/1024) ≤ (-3790301341/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (821753/4194304) ≤ (((22:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (135/256) 135 256 (821753/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((22:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3326947/16777216) :=
  rpow_hi 22 (by norm_num) (67/128) 134 256 (3326947/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((4856432379/5000000000) ≤ Real.cos (1547/256) ∧ Real.cos (1547/256) ≤ (9712864759/10000000000)) ∧ ((-2379129711/10000000000) ≤ Real.sin (1547/256) ∧ Real.sin (1547/256) ≤ (-237912971/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (401357/2097152) ≤ (((23:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (135/256) 135 256 (401357/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((23:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1625215/8388608) :=
  rpow_hi 23 (by norm_num) (67/128) 134 256 (1625215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((93816141/100000000) ≤ Real.cos (181/512) ∧ Real.cos (181/512) ≤ (9381614101/10000000000)) ∧ ((1730990819/5000000000) ≤ Real.sin (181/512) ∧ Real.sin (181/512) ≤ (3461981639/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (784899/4194304) ≤ (((24:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (135/256) 135 256 (784899/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((24:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (794705/4194304) :=
  rpow_hi 24 (by norm_num) (67/128) 134 256 (794705/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((188609059/312500000) ≤ Real.cos (945/1024) ∧ Real.cos (945/1024) ≤ (6035489889/10000000000)) ∧ ((797325917/1000000000) ≤ Real.sin (945/1024) ∧ Real.sin (945/1024) ≤ (7973259171/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (768183/4194304) ≤ (((25:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (135/256) 135 256 (768183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((25:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (48619/262144) :=
  rpow_hi 25 (by norm_num) (67/128) 134 256 (48619/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((1004119777/10000000000) ≤ Real.cos (3011/2048) ∧ Real.cos (3011/2048) ≤ (502059889/5000000000)) ∧ ((9716269/9765625) ≤ Real.sin (3011/2048) ∧ Real.sin (3011/2048) ≤ (9949459457/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (376229/2097152) ≤ (((26:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (135/256) 135 256 (376229/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((26:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3048387/16777216) :=
  rpow_hi 26 (by norm_num) (67/128) 134 256 (3048387/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((-516295577/1250000000) ≤ Real.cos (4089/2048) ∧ Real.cos (4089/2048) ≤ (-826072923/2000000000)) ∧ ((1821428979/2000000000) ≤ Real.sin (4089/2048) ∧ Real.sin (4089/2048) ≤ (142299139/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (1475261/8388608) ≤ (((27:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (135/256) 135 256 (1475261/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((27:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1494379/8388608) :=
  rpow_hi 27 (by norm_num) (67/128) 134 256 (1494379/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((-1004344099/1250000000) ≤ Real.cos (641/256) ∧ Real.cos (641/256) ≤ (-8034752791/10000000000)) ∧ ((1488345297/2500000000) ≤ Real.sin (641/256) ∧ Real.sin (641/256) ≤ (5953381189/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (2894475/16777216) ≤ (((28:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (135/256) 135 256 (2894475/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((28:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1466201/8388608) :=
  rpow_hi 28 (by norm_num) (67/128) 134 256 (1466201/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((-1978009371/2000000000) ≤ Real.cos (3065/1024) ∧ Real.cos (3065/1024) ≤ (-4945023427/5000000000)) ∧ ((1478841849/10000000000) ≤ Real.sin (3065/1024) ∧ Real.sin (3065/1024) ≤ (29576837/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp151 : (2841405/16777216) ≤ (((29:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (135/256) 135 256 (2841405/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((29:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2879031/16777216) :=
  rpow_hi 29 (by norm_num) (67/128) 134 256 (2879031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 136 256 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((2:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (11640555/16777216) :=
  rpow_hi 2 (by norm_num) (135/256) 135 256 (11640555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 136 256 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((3:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (9399681/16777216) :=
  rpow_hi 3 (by norm_num) (135/256) 135 256 (9399681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 136 256 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((4:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (8076579/16777216) :=
  rpow_hi 4 (by norm_num) (135/256) 135 256 (8076579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 136 256 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((5:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (7179969/16777216) :=
  rpow_hi 5 (by norm_num) (135/256) 135 256 (7179969/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 136 256 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((6:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (6521791/16777216) :=
  rpow_hi 6 (by norm_num) (135/256) 135 256 (6521791/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 136 256 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((7:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (93947/262144) :=
  rpow_hi 7 (by norm_num) (135/256) 135 256 (93947/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 136 256 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((8:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2801891/8388608) :=
  rpow_hi 8 (by norm_num) (135/256) 135 256 (2801891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 136 256 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (((9:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (1316577/4194304) :=
  rpow_hi 9 (by norm_num) (135/256) 135 256 (1316577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 136 256 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((10:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2490843/8388608) :=
  rpow_hi 10 (by norm_num) (135/256) 135 256 (2490843/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 136 256 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((11:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4737489/16777216) :=
  rpow_hi 11 (by norm_num) (135/256) 135 256 (4737489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 136 256 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (((12:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2262511/8388608) :=
  rpow_hi 12 (by norm_num) (135/256) 135 256 (2262511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 136 256 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((13:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4337995/16777216) :=
  rpow_hi 13 (by norm_num) (135/256) 135 256 (4337995/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 136 256 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((14:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4171735/16777216) :=
  rpow_hi 14 (by norm_num) (135/256) 135 256 (4171735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 136 256 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((15:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4022683/16777216) :=
  rpow_hi 15 (by norm_num) (135/256) 135 256 (4022683/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 136 256 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((16:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3888079/16777216) :=
  rpow_hi 16 (by norm_num) (135/256) 135 256 (3888079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (17/32) 136 256 (3724291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((17:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3765743/16777216) :=
  rpow_hi 17 (by norm_num) (135/256) 135 256 (3765743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (17/32) 136 256 (3612901/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((18:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3653929/16777216) :=
  rpow_hi 18 (by norm_num) (135/256) 135 256 (3653929/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 19 (by norm_num) (17/32) 136 256 (3510603/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((19:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3551219/16777216) :=
  rpow_hi 19 (by norm_num) (135/256) 135 256 (3551219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (427029/2097152) ≤ (((20:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 20 (by norm_num) (17/32) 136 256 (427029/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((20:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3456449/16777216) :=
  rpow_hi 20 (by norm_num) (135/256) 135 256 (3456449/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (1664411/8388608) ≤ (((21:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 21 (by norm_num) (17/32) 136 256 (1664411/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((21:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (842163/4194304) :=
  rpow_hi 21 (by norm_num) (135/256) 135 256 (842163/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (1623781/8388608) ≤ (((22:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 22 (by norm_num) (17/32) 136 256 (1623781/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((22:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3287017/16777216) :=
  rpow_hi 22 (by norm_num) (135/256) 135 256 (3287017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (1585885/8388608) ≤ (((23:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 23 (by norm_num) (17/32) 136 256 (1585885/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((23:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3210861/16777216) :=
  rpow_hi 23 (by norm_num) (135/256) 135 256 (3210861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (3100861/16777216) ≤ (((24:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 24 (by norm_num) (17/32) 136 256 (3100861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (((24:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3139601/16777216) :=
  rpow_hi 24 (by norm_num) (135/256) 135 256 (3139601/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (1517169/8388608) ≤ (((25:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 25 (by norm_num) (17/32) 136 256 (1517169/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (((25:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3072737/16777216) :=
  rpow_hi 25 (by norm_num) (135/256) 135 256 (3072737/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (371471/2097152) ≤ (((26:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 26 (by norm_num) (17/32) 136 256 (371471/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((26:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3009837/16777216) :=
  rpow_hi 26 (by norm_num) (135/256) 135 256 (3009837/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (2912779/16777216) ≤ (((27:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 27 (by norm_num) (17/32) 136 256 (2912779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (((27:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2950527/16777216) :=
  rpow_hi 27 (by norm_num) (135/256) 135 256 (2950527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (2857043/16777216) ≤ (((28:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 28 (by norm_num) (17/32) 136 256 (2857043/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (((28:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (180905/1048576) :=
  rpow_hi 28 (by norm_num) (135/256) 135 256 (180905/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (2804275/16777216) ≤ (((29:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 29 (by norm_num) (17/32) 136 256 (2804275/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (((29:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (1420705/8388608) :=
  rpow_hi 29 (by norm_num) (135/256) 135 256 (1420705/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt209 : ((-2423178997/2500000000) ≤ Real.cos (6943/2048) ∧ Real.cos (6943/2048) ≤ (-9692715987/10000000000)) ∧ ((-1229965121/5000000000) ≤ Real.sin (6943/2048) ∧ Real.sin (6943/2048) ≤ (-2459930241/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt210 : ((-929973367/1000000000) ≤ Real.cos (5663/2048) ∧ Real.cos (5663/2048) ≤ (-9299733669/10000000000)) ∧ ((919067247/2500000000) ≤ Real.sin (5663/2048) ∧ Real.sin (5663/2048) ≤ (3676268989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt211 : ((8789833607/10000000000) ≤ Real.cos (509/1024) ∧ Real.cos (509/1024) ≤ (1098729201/1250000000)) ∧ ((4768524421/10000000000) ≤ Real.sin (509/1024) ∧ Real.sin (509/1024) ≤ (2384262211/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt212 : ((-139360777/156250000) ≤ Real.cos (7395/2048) ∧ Real.cos (7395/2048) ≤ (-8919089727/10000000000)) ∧ ((-2261074879/5000000000) ≤ Real.sin (7395/2048) ∧ Real.sin (7395/2048) ≤ (-4522149757/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt213 : ((9918304247/10000000000) ≤ Real.cos (6303/1024) ∧ Real.cos (6303/1024) ≤ (1239788031/1250000000)) ∧ ((-1275633511/10000000000) ≤ Real.sin (6303/1024) ∧ Real.sin (6303/1024) ≤ (-127563351/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt214 : ((-437342251/1000000000) ≤ Real.cos (259/128) ∧ Real.cos (259/128) ≤ (-4373422509/10000000000)) ∧ ((8992951437/10000000000) ≤ Real.sin (259/128) ∧ Real.sin (259/128) ≤ (4496475719/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt215 : ((-1837506017/2500000000) ≤ Real.cos (995/256) ∧ Real.cos (995/256) ≤ (-7350024067/10000000000)) ∧ ((-6780644971/10000000000) ≤ Real.sin (995/256) ∧ Real.sin (995/256) ≤ (-678064497/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt216 : ((7300347097/10000000000) ≤ Real.cos (11327/2048) ∧ Real.cos (11327/2048) ≤ (3650173549/5000000000)) ∧ ((-6834100691/10000000000) ≤ Real.sin (11327/2048) ∧ Real.sin (11327/2048) ≤ (-683410069/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt217 : ((1506544051/2000000000) ≤ Real.cos (735/1024) ∧ Real.cos (735/1024) ≤ (58849377/78125000)) ∧ ((1644272741/2500000000) ≤ Real.sin (735/1024) ∧ Real.sin (735/1024) ≤ (1315418193/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt218 : ((-2295825931/5000000000) ≤ Real.cos (2097/1024) ∧ Real.cos (2097/1024) ≤ (-4591651861/10000000000)) ∧ ((8883509057/10000000000) ≤ Real.sin (2097/1024) ∧ Real.sin (2097/1024) ≤ (4441754529/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt219 : ((-9927349/10000000) ≤ Real.cos (6681/2048) ∧ Real.cos (6681/2048) ≤ (-9927348999/10000000000)) ∧ ((-601610721/5000000000) ≤ Real.sin (6681/2048) ∧ Real.sin (6681/2048) ≤ (-1203221441/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt220 : ((-3268744471/10000000000) ≤ Real.cos (8969/2048) ∧ Real.cos (8969/2048) ≤ (-326874447/1000000000)) ∧ ((-2362669433/2500000000) ≤ Real.sin (8969/2048) ∧ Real.sin (8969/2048) ≤ (-9450677731/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt221 : ((1612809387/2500000000) ≤ Real.cos (11087/2048) ∧ Real.cos (11087/2048) ≤ (6451237549/10000000000)) ∧ ((-1910195247/2500000000) ≤ Real.sin (11087/2048) ∧ Real.sin (11087/2048) ≤ (-7640780987/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt222 : ((9956542771/10000000000) ≤ Real.cos (191/2048) ∧ Real.cos (191/2048) ≤ (2489135693/2500000000)) ∧ ((93126583/1000000000) ≤ Real.sin (191/2048) ∧ Real.sin (191/2048) ≤ (931265831/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt223 : ((2728163767/5000000000) ≤ Real.cos (2035/2048) ∧ Real.cos (2035/2048) ≤ (1091265507/2000000000)) ∧ ((419012201/500000000) ≤ Real.sin (2035/2048) ∧ Real.sin (2035/2048) ≤ (8380244021/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt224 : ((-2658132501/10000000000) ≤ Real.cos (471/256) ∧ Real.cos (471/256) ≤ (-1063253/4000000)) ∧ ((2410061353/2500000000) ≤ Real.sin (471/256) ∧ Real.sin (471/256) ≤ (9640245413/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt225 : ((-8757074169/10000000000) ≤ Real.cos (2701/1024) ∧ Real.cos (2701/1024) ≤ (-1094634271/1250000000)) ∧ ((2414210637/5000000000) ≤ Real.sin (2701/1024) ∧ Real.sin (2701/1024) ≤ (193136851/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt226 : ((-1420833327/2500000000) ≤ Real.cos (8413/2048) ∧ Real.cos (8413/2048) ≤ (-5683333307/10000000000)) ∧ ((-822798411/1000000000) ≤ Real.sin (8413/2048) ∧ Real.sin (8413/2048) ≤ (-8227984109/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt227 : ((95139451/1250000000) ≤ Real.cos (9807/2048) ∧ Real.cos (9807/2048) ≤ (761115609/10000000000)) ∧ ((-4985496541/5000000000) ≤ Real.sin (9807/2048) ∧ Real.sin (9807/2048) ≤ (-9970993081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt228 : ((6635838999/10000000000) ≤ Real.cos (11137/2048) ∧ Real.cos (11137/2048) ≤ (6635839/10000000)) ∧ ((-74810187/100000000) ≤ Real.sin (11137/2048) ∧ Real.sin (11137/2048) ≤ (-7481018699/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt229 : ((1949552583/2000000000) ≤ Real.cos (12407/2048) ∧ Real.cos (12407/2048) ≤ (2436940729/2500000000)) ∧ ((-3570947/16000000) ≤ Real.sin (12407/2048) ∧ Real.sin (12407/2048) ≤ (-1115920937/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt230 : ((-969030909/1000000000) ≤ Real.cos (6945/2048) ∧ Real.cos (6945/2048) ≤ (-9690309089/10000000000)) ∧ ((-2469394611/10000000000) ≤ Real.sin (6945/2048) ∧ Real.sin (6945/2048) ≤ (-246939461/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt231 : ((-465344807/500000000) ≤ Real.cos (5667/2048) ∧ Real.cos (5667/2048) ≤ (-9306896139/10000000000)) ∧ ((1829049223/5000000000) ≤ Real.sin (5667/2048) ∧ Real.sin (5667/2048) ≤ (3658098447/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt232 : ((8780503323/10000000000) ≤ Real.cos (511/1024) ∧ Real.cos (511/1024) ≤ (2195125831/2500000000)) ∧ ((4785682959/10000000000) ≤ Real.sin (511/1024) ∧ Real.sin (511/1024) ≤ (59821037/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt233 : ((-1781160597/2000000000) ≤ Real.cos (7401/2048) ∧ Real.cos (7401/2048) ≤ (-1113225373/1250000000)) ∧ ((-4548260459/10000000000) ≤ Real.sin (7401/2048) ∧ Real.sin (7401/2048) ≤ (-2274130229/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt234 : ((1984399777/2000000000) ≤ Real.cos (3153/512) ∧ Real.cos (3153/512) ≤ (4960999443/5000000000)) ∧ ((-623285273/5000000000) ≤ Real.sin (3153/512) ∧ Real.sin (3153/512) ≤ (-249314109/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt235 : ((-4404134531/10000000000) ≤ Real.cos (4151/2048) ∧ Real.cos (4151/2048) ≤ (-440413453/1000000000)) ∧ ((4488975357/5000000000) ≤ Real.sin (4151/2048) ∧ Real.sin (4151/2048) ≤ (1795590143/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt236 : ((-7326805147/10000000000) ≤ Real.cos (7967/2048) ∧ Real.cos (7967/2048) ≤ (-3663402573/5000000000)) ∧ ((-6805727467/10000000000) ≤ Real.sin (7967/2048) ∧ Real.sin (7967/2048) ≤ (-3402863733/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt237 : ((7323663151/10000000000) ≤ Real.cos (5667/1024) ∧ Real.cos (5667/1024) ≤ (457728947/625000000)) ∧ ((-3404554231/5000000000) ≤ Real.sin (5667/1024) ∧ Real.sin (5667/1024) ≤ (-6809108461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt238 : ((7506971089/10000000000) ≤ Real.cos (739/1024) ∧ Real.cos (739/1024) ≤ (750697109/1000000000)) ∧ ((3303232699/5000000000) ≤ Real.sin (739/1024) ∧ Real.sin (739/1024) ≤ (6606465399/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt239 : ((-92526359/200000000) ≤ Real.cos (2101/1024) ∧ Real.cos (2101/1024) ≤ (-4626317949/10000000000)) ∧ ((8865505187/10000000000) ≤ Real.sin (2101/1024) ∧ Real.sin (2101/1024) ≤ (2216376297/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt240 : ((-9922573189/10000000000) ≤ Real.cos (6689/2048) ∧ Real.cos (6689/2048) ≤ (-2480643297/2500000000)) ∧ ((-124199087/1000000000) ≤ Real.sin (6689/2048) ∧ Real.sin (6689/2048) ≤ (-1241990869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt241 : ((-807950729/2500000000) ≤ Real.cos (8977/2048) ∧ Real.cos (8977/2048) ≤ (-646360583/2000000000)) ∧ ((-946337413/1000000000) ≤ Real.sin (8977/2048) ∧ Real.sin (8977/2048) ≤ (-9463374129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt242 : ((3242376399/5000000000) ≤ Real.cos (1387/256) ∧ Real.cos (1387/256) ≤ (6484752799/10000000000)) ∧ ((-1522471427/2000000000) ≤ Real.sin (1387/256) ∧ Real.sin (1387/256) ≤ (-3806178567/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt243 : ((9952354167/10000000000) ≤ Real.cos (25/256) ∧ Real.cos (25/256) ≤ (1244044271/1250000000)) ∧ ((195002207/2000000000) ≤ Real.sin (25/256) ∧ Real.sin (25/256) ≤ (243752759/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt244 : ((1353835873/2500000000) ≤ Real.cos (2045/2048) ∧ Real.cos (2045/2048) ≤ (5415343493/10000000000)) ∧ ((4203393119/5000000000) ≤ Real.sin (2045/2048) ∧ Real.sin (2045/2048) ≤ (8406786239/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt245 : ((-2705172137/10000000000) ≤ Real.cos (1889/1024) ∧ Real.cos (1889/1024) ≤ (-338146517/1250000000)) ∧ ((481357569/500000000) ≤ Real.sin (1889/1024) ∧ Real.sin (1889/1024) ≤ (9627151381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt246 : ((-8778208191/10000000000) ≤ Real.cos (5411/2048) ∧ Real.cos (5411/2048) ≤ (-877820819/1000000000)) ∧ ((4789891539/10000000000) ≤ Real.sin (5411/2048) ∧ Real.sin (5411/2048) ≤ (239494577/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt247 : ((-9675673719/10000000000) ≤ Real.cos (6957/2048) ∧ Real.cos (6957/2048) ≤ (-4837836859/5000000000)) ∧ ((-2526131051/10000000000) ≤ Real.sin (6957/2048) ∧ Real.sin (6957/2048) ≤ (-50522621/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt248 : ((-2821545007/5000000000) ≤ Real.cos (8423/2048) ∧ Real.cos (8423/2048) ≤ (-5643090013/10000000000)) ∧ ((-4127818283/5000000000) ≤ Real.sin (8423/2048) ∧ Real.sin (8423/2048) ≤ (-1651127313/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt249 : ((81465951/1000000000) ≤ Real.cos (4909/1024) ∧ Real.cos (4909/1024) ≤ (814659511/10000000000)) ∧ ((-4983380627/5000000000) ≤ Real.sin (4909/1024) ∧ Real.sin (4909/1024) ≤ (-9966761253/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt250 : ((41701801/62500000) ≤ Real.cos (11147/2048) ∧ Real.cos (11147/2048) ≤ (6672288161/10000000000)) ∧ ((-744852809/1000000000) ≤ Real.sin (11147/2048) ∧ Real.sin (11147/2048) ≤ (-7448528089/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt251 : ((2439902421/2500000000) ≤ Real.cos (6209/1024) ∧ Real.cos (6209/1024) ≤ (1951921937/2000000000)) ∧ ((-1089726893/5000000000) ≤ Real.sin (6209/1024) ∧ Real.sin (6209/1024) ≤ (-435890757/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt252 : ((9306863549/10000000000) ≤ Real.cos (767/2048) ∧ Real.cos (767/2048) ≤ (186137271/200000000)) ∧ ((45727267/125000000) ≤ Real.sin (767/2048) ∧ Real.sin (767/2048) ≤ (3658181361/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt253 : ((5866764609/10000000000) ≤ Real.cos (1933/2048) ∧ Real.cos (1933/2048) ≤ (586676461/1000000000)) ∧ ((4049107093/5000000000) ≤ Real.sin (1933/2048) ∧ Real.sin (1933/2048) ≤ (8098214187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt254 : ((197536643/2500000000) ≤ Real.cos (3055/2048) ∧ Real.cos (3055/2048) ≤ (790146573/10000000000)) ∧ ((9968734543/10000000000) ≤ Real.sin (3055/2048) ∧ Real.sin (3055/2048) ≤ (623045909/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt255 : ((-2162528837/5000000000) ≤ Real.cos (4133/2048) ∧ Real.cos (4133/2048) ≤ (-4325057673/10000000000)) ∧ ((9016311669/10000000000) ≤ Real.sin (4133/2048) ∧ Real.sin (4133/2048) ≤ (901631167/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt256 : ((-8163614363/10000000000) ≤ Real.cos (5173/2048) ∧ Real.cos (5173/2048) ≤ (-4081807181/5000000000)) ∧ ((5775413451/10000000000) ≤ Real.sin (5173/2048) ∧ Real.sin (5173/2048) ≤ (1443853363/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt257 : ((-1240095701/1250000000) ≤ Real.cos (193/64) ∧ Real.cos (193/64) ≤ (-9920765607/10000000000)) ∧ ((251269557/2000000000) ≤ Real.sin (193/64) ∧ Real.sin (193/64) ≤ (628173893/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt258 : ((-9403370107/10000000000) ≤ Real.cos (7145/2048) ∧ Real.cos (7145/2048) ≤ (-4701685053/5000000000)) ∧ ((-680488961/2000000000) ≤ Real.sin (7145/2048) ∧ Real.sin (7145/2048) ≤ (-850611201/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp259 : (2754221/16777216) ≤ (((30:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 30 (by norm_num) (17/32) 136 256 (2754221/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp260 : (((30:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2791063/16777216) :=
  rpow_hi 30 (by norm_num) (135/256) 135 256 (2791063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt261 : ((-6933300409/10000000000) ≤ Real.cos (4041/1024) ∧ Real.cos (4041/1024) ≤ (-866662551/1250000000)) ∧ ((-3603100937/5000000000) ≤ Real.sin (4041/1024) ∧ Real.sin (4041/1024) ≤ (-7206201873/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp262 : (2706659/16777216) ≤ (((31:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 31 (by norm_num) (17/32) 136 256 (2706659/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp263 : (((31:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (171451/1048576) :=
  rpow_hi 31 (by norm_num) (135/256) 135 256 (171451/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt264 : ((-634333593/2000000000) ≤ Real.cos (4495/1024) ∧ Real.cos (4495/1024) ≤ (-792916991/2500000000)) ∧ ((-4741848857/5000000000) ≤ Real.sin (4495/1024) ∧ Real.sin (4495/1024) ≤ (-9483697713/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp265 : (1330695/8388608) ≤ (((32:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 32 (by norm_num) (17/32) 136 256 (1330695/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp266 : (((32:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (1348835/8388608) :=
  rpow_hi 32 (by norm_num) (135/256) 135 256 (1348835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt267 : ((1062576991/10000000000) ≤ Real.cos (9869/2048) ∧ Real.cos (9869/2048) ≤ (33205531/312500000)) ∧ ((-2485846563/2500000000) ≤ Real.sin (9869/2048) ∧ Real.sin (9869/2048) ≤ (-9943386251/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp268 : (2618237/16777216) ≤ (((33:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 33 (by norm_num) (17/32) 136 256 (2618237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp269 : (((33:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (331781/2097152) :=
  rpow_hi 33 (by norm_num) (135/256) 135 256 (331781/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt270 : ((4998718987/10000000000) ≤ Real.cos (10723/2048) ∧ Real.cos (10723/2048) ≤ (1249679747/2500000000)) ∧ ((-1732198701/2000000000) ≤ Real.sin (10723/2048) ∧ Real.sin (10723/2048) ≤ (-270656047/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp271 : (2577041/16777216) ≤ (((34:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 34 (by norm_num) (17/32) 136 256 (2577041/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp272 : (((34:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (1306395/8388608) :=
  rpow_hi 34 (by norm_num) (135/256) 135 256 (1306395/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt273 : ((4001357151/5000000000) ≤ Real.cos (11551/2048) ∧ Real.cos (11551/2048) ≤ (8002714303/10000000000)) ∧ ((-5996379223/10000000000) ≤ Real.sin (11551/2048) ∧ Real.sin (11551/2048) ≤ (-2998189611/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp274 : (2537659/16777216) ≤ (((35:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 35 (by norm_num) (17/32) 136 256 (2537659/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp275 : (((35:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2573153/16777216) :=
  rpow_hi 35 (by norm_num) (135/256) 135 256 (2573153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt276 : ((9689168297/10000000000) ≤ Real.cos (3089/512) ∧ Real.cos (3089/512) ≤ (4844584149/5000000000)) ∧ ((-1236933477/5000000000) ≤ Real.sin (3089/512) ∧ Real.sin (3089/512) ≤ (-2473866953/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp277 : (624991/4194304) ≤ (((36:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 36 (by norm_num) (17/32) 136 256 (624991/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp278 : (((36:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (1267605/8388608) :=
  rpow_hi 36 (by norm_num) (135/256) 135 256 (1267605/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt279 : ((2477983441/2500000000) ≤ Real.cos (17/128) ∧ Real.cos (17/128) ≤ (1982386753/2000000000)) ∧ ((66211197/500000000) ≤ Real.sin (17/128) ∧ Real.sin (17/128) ≤ (1324223941/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp280 : (2463839/16777216) ≤ (((37:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 37 (by norm_num) (17/32) 136 256 (2463839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp281 : (((37:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2498843/16777216) :=
  rpow_hi 37 (by norm_num) (135/256) 135 256 (2498843/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt282 : ((-968181219/1000000000) ≤ Real.cos (869/256) ∧ Real.cos (869/256) ≤ (-9681812189/10000000000)) ∧ ((-156406331/625000000) ≤ Real.sin (869/256) ∧ Real.sin (869/256) ≤ (-500500259/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp283 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (133/256) 133 256 (11703757/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp284 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 132 256 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt285 : ((-932640979/1000000000) ≤ Real.cos (2839/1024) ∧ Real.cos (2839/1024) ≤ (-9326409789/10000000000)) ∧ ((3608057709/10000000000) ≤ Real.sin (2839/1024) ∧ Real.sin (2839/1024) ≤ (360805771/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp286 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (133/256) 133 256 (9480699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp287 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 132 256 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt288 : ((546723987/625000000) ≤ Real.cos (259/512) ∧ Real.cos (259/512) ≤ (8747583793/10000000000)) ∧ ((2422796823/5000000000) ≤ Real.sin (259/512) ∧ Real.sin (259/512) ≤ (4845593647/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp289 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (133/256) 133 256 (4082261/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp290 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 132 256 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt291 : ((-221749957/250000000) ≤ Real.cos (7417/2048) ∧ Real.cos (7417/2048) ≤ (-8869998279/10000000000)) ∧ ((-18037881/39062500) ≤ Real.sin (7417/2048) ∧ Real.sin (7417/2048) ≤ (-923539507/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp292 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (133/256) 133 256 (7270813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp293 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 132 256 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt294 : ((9932571707/10000000000) ≤ Real.cos (6315/1024) ∧ Real.cos (6315/1024) ≤ (2483142927/2500000000)) ∧ ((-579659227/5000000000) ≤ Real.sin (6315/1024) ∧ Real.sin (6315/1024) ≤ (-1159318453/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp295 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (133/256) 133 256 (6613721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp296 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 132 256 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp297 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (133/256) 133 256 (1526177/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp298 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 132 256 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt299 : ((-3628317951/5000000000) ≤ Real.cos (1997/512) ∧ Real.cos (1997/512) ≤ (-7256635901/10000000000)) ∧ ((-6880496741/10000000000) ≤ Real.sin (1997/512) ∧ Real.sin (1997/512) ≤ (-344024837/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp300 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (133/256) 133 256 (5695557/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp301 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 132 256 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt302 : ((7396383913/10000000000) ≤ Real.cos (2839/512) ∧ Real.cos (2839/512) ≤ (3698191957/5000000000)) ∧ ((-6730044949/10000000000) ≤ Real.sin (2839/512) ∧ Real.sin (2839/512) ≤ (-1682511237/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp303 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (133/256) 133 256 (1339371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp304 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 132 256 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt305 : ((1858076387/2500000000) ≤ Real.cos (1501/2048) ∧ Real.cos (1501/2048) ≤ (7432305549/10000000000)) ∧ ((334517691/500000000) ≤ Real.sin (1501/2048) ∧ Real.sin (1501/2048) ≤ (6690353821/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp306 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (133/256) 133 256 (5072107/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp307 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 132 256 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt308 : ((-4734192077/10000000000) ≤ Real.cos (4227/2048) ∧ Real.cos (4227/2048) ≤ (-1183548019/2500000000)) ∧ ((8808372459/10000000000) ≤ Real.sin (4227/2048) ∧ Real.sin (4227/2048) ≤ (440418623/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp309 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (133/256) 133 256 (2413535/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp310 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 132 256 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt311 : ((-4953003273/5000000000) ≤ Real.cos (6715/2048) ∧ Real.cos (6715/2048) ≤ (-1981201309/2000000000)) ∧ ((-1367857569/10000000000) ≤ Real.sin (6715/2048) ∧ Real.sin (6715/2048) ≤ (-42745549/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp312 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (133/256) 133 256 (576715/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp313 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 132 256 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt314 : ((-3111405219/10000000000) ≤ Real.cos (9003/2048) ∧ Real.cos (9003/2048) ≤ (-1555702609/5000000000)) ∧ ((-380145567/400000000) ≤ Real.sin (9003/2048) ∧ Real.sin (9003/2048) ≤ (-4751819587/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp315 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (133/256) 133 256 (4425795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp316 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 132 256 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt317 : ((1316173777/2000000000) ≤ Real.cos (5561/1024) ∧ Real.cos (5561/1024) ≤ (3290434443/5000000000)) ∧ ((-3764709973/5000000000) ≤ Real.sin (5561/1024) ∧ Real.sin (5561/1024) ≤ (-1505883989/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp318 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (133/256) 133 256 (2129317/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp319 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 132 256 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt320 : ((2484658877/2500000000) ≤ Real.cos (227/2048) ∧ Real.cos (227/2048) ≤ (9938635509/10000000000)) ∧ ((553065149/5000000000) ≤ Real.sin (227/2048) ∧ Real.sin (227/2048) ≤ (1106130299/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp321 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (133/256) 133 256 (4108691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp322 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 132 256 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt323 : ((331244027/625000000) ≤ Real.cos (2073/2048) ∧ Real.cos (2073/2048) ≤ (5299904433/10000000000)) ∧ ((530002259/625000000) ≤ Real.sin (2073/2048) ∧ Real.sin (2073/2048) ≤ (1696007229/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp324 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (133/256) 133 256 (3973211/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp325 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 132 256 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt326 : ((-113461457/400000000) ≤ Real.cos (1903/1024) ∧ Real.cos (1903/1024) ≤ (-354567053/1250000000)) ∧ ((9589268017/10000000000) ≤ Real.sin (1903/1024) ∧ Real.sin (1903/1024) ≤ (4794634009/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp327 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (133/256) 133 256 (962505/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp328 : (((17:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1946435/8388608) :=
  rpow_hi 17 (by norm_num) (33/64) 132 256 (1946435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt329 : ((-4423714163/5000000000) ≤ Real.cos (5441/2048) ∧ Real.cos (5441/2048) ≤ (-353897133/400000000)) ∧ ((4660795213/10000000000) ≤ Real.sin (5441/2048) ∧ Real.sin (5441/2048) ≤ (2330397607/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp330 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (133/256) 133 256 (934343/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp331 : (((18:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3779813/16777216) :=
  rpow_hi 18 (by norm_num) (33/64) 132 256 (3779813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt332 : ((-9637633101/10000000000) ≤ Real.cos (6987/2048) ∧ Real.cos (6987/2048) ≤ (-96376331/100000000)) ∧ ((-166724279/625000000) ≤ Real.sin (6987/2048) ∧ Real.sin (6987/2048) ≤ (-2667588463/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp333 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (133/256) 133 256 (3633851/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp334 : (((19:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3675893/16777216) :=
  rpow_hi 19 (by norm_num) (33/64) 132 256 (3675893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt335 : ((-1104311347/2000000000) ≤ Real.cos (8453/2048) ∧ Real.cos (8453/2048) ≤ (-2760778367/5000000000)) ∧ ((-8337410343/10000000000) ≤ Real.sin (8453/2048) ∧ Real.sin (8453/2048) ≤ (-4168705171/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp336 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (133/256) 133 256 (3538293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp337 : (((20:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3579947/16777216) :=
  rpow_hi 20 (by norm_num) (33/64) 132 256 (3579947/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt338 : ((480282183/5000000000) ≤ Real.cos (1231/256) ∧ Real.cos (1231/256) ≤ (960564367/10000000000)) ∧ ((-9953758893/10000000000) ≤ Real.sin (1231/256) ∧ Real.sin (1231/256) ≤ (-2488439723/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp339 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (133/256) 133 256 (862433/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp340 : (((21:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (54547/262144) :=
  rpow_hi 21 (by norm_num) (33/64) 132 256 (54547/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt341 : ((1696963051/2500000000) ≤ Real.cos (11179/2048) ∧ Real.cos (11179/2048) ≤ (1357570441/2000000000)) ∧ ((-1835842151/2500000000) ≤ Real.sin (11179/2048) ∧ Real.sin (11179/2048) ≤ (-7343368603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp342 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (133/256) 133 256 (841839/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp343 : (((22:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1704133/8388608) :=
  rpow_hi 22 (by norm_num) (33/64) 132 256 (1704133/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt344 : ((979247093/1000000000) ≤ Real.cos (6225/1024) ∧ Real.cos (6225/1024) ≤ (9792470931/10000000000)) ∧ ((-126668753/625000000) ≤ Real.sin (6225/1024) ∧ Real.sin (6225/1024) ≤ (-2026700047/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp345 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (133/256) 133 256 (3290481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp346 : (((23:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (832759/4194304) :=
  rpow_hi 23 (by norm_num) (33/64) 132 256 (832759/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt347 : ((9248570723/10000000000) ≤ Real.cos (799/2048) ∧ Real.cos (799/2048) ≤ (2312142681/2500000000)) ∧ ((3803148639/10000000000) ≤ Real.sin (799/2048) ∧ Real.sin (799/2048) ≤ (23769679/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp348 : (804631/4194304) ≤ (((24:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (133/256) 133 256 (804631/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp349 : (((24:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3258733/16777216) :=
  rpow_hi 24 (by norm_num) (33/64) 132 256 (3258733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt350 : ((5735519853/10000000000) ≤ Real.cos (983/1024) ∧ Real.cos (983/1024) ≤ (2867759927/5000000000)) ∧ ((1638338329/2000000000) ≤ Real.sin (983/1024) ∧ Real.sin (983/1024) ≤ (4095845823/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp351 : (3150983/16777216) ≤ (((25:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (133/256) 133 256 (3150983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp352 : (((25:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1595429/8388608) :=
  rpow_hi 25 (by norm_num) (33/64) 132 256 (1595429/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt353 : ((-373617303/400000000) ≤ Real.cos (2843/1024) ∧ Real.cos (2843/1024) ≤ (-4670216287/5000000000)) ∧ ((1785799493/5000000000) ≤ Real.sin (2843/1024) ∧ Real.sin (2843/1024) ≤ (3571598987/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt354 : ((4361909741/5000000000) ≤ Real.cos (523/1024) ∧ Real.cos (523/1024) ≤ (8723819483/10000000000)) ∧ ((1222062131/2500000000) ≤ Real.sin (523/1024) ∧ Real.sin (523/1024) ≤ (195529941/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt355 : ((-8845068369/10000000000) ≤ Real.cos (1857/512) ∧ Real.cos (1857/512) ≤ (-552816773/625000000)) ∧ ((-1166318073/2500000000) ≤ Real.sin (1857/512) ∧ Real.sin (1857/512) ≤ (-4665272291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt356 : ((4969597023/5000000000) ≤ Real.cos (6321/1024) ∧ Real.cos (6321/1024) ≤ (9939194047/10000000000)) ∧ ((-1101100223/10000000000) ≤ Real.sin (6321/1024) ∧ Real.sin (6321/1024) ≤ (-550550111/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt357 : ((-45438717/100000000) ≤ Real.cos (4183/2048) ∧ Real.cos (4183/2048) ≤ (-4543871699/10000000000)) ∧ ((8908042993/10000000000) ≤ Real.sin (4183/2048) ∧ Real.sin (4183/2048) ≤ (4454021497/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt358 : ((-1801511863/2500000000) ≤ Real.cos (8003/2048) ∧ Real.cos (8003/2048) ≤ (-7206047451/10000000000)) ∧ ((-3466730453/5000000000) ≤ Real.sin (8003/2048) ∧ Real.sin (8003/2048) ≤ (-1386692181/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt359 : ((232671169/312500000) ≤ Real.cos (11371/2048) ∧ Real.cos (11371/2048) ≤ (7445477409/10000000000)) ∧ ((-3337846093/5000000000) ≤ Real.sin (11371/2048) ∧ Real.sin (11371/2048) ≤ (-1335138437/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt360 : ((59038487/80000000) ≤ Real.cos (1517/2048) ∧ Real.cos (1517/2048) ≤ (1844952719/2500000000)) ∧ ((843526743/1250000000) ≤ Real.sin (1517/2048) ∧ Real.sin (1517/2048) ≤ (1349642789/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt361 : ((-600357789/1250000000) ≤ Real.cos (4243/2048) ∧ Real.cos (4243/2048) ≤ (-4802862311/10000000000)) ∧ ((175422363/200000000) ≤ Real.sin (4243/2048) ∧ Real.sin (4243/2048) ≤ (8771118151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt362 : ((-9895017961/10000000000) ≤ Real.cos (6731/2048) ∧ Real.cos (6731/2048) ≤ (-247375449/250000000)) ∧ ((-722602857/5000000000) ≤ Real.sin (6731/2048) ∧ Real.sin (6731/2048) ≤ (-1445205713/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt363 : ((-1513879021/5000000000) ≤ Real.cos (9021/2048) ∧ Real.cos (9021/2048) ≤ (-3027758041/10000000000)) ∧ ((-4765309047/5000000000) ≤ Real.sin (9021/2048) ∧ Real.sin (9021/2048) ≤ (-9530618093/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt364 : ((6646790399/10000000000) ≤ Real.cos (2785/512) ∧ Real.cos (2785/512) ≤ (1038561/1562500)) ∧ ((-747129021/1000000000) ≤ Real.sin (2785/512) ∧ Real.sin (2785/512) ≤ (-7471290209/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt365 : ((4963973001/5000000000) ≤ Real.cos (123/1024) ∧ Real.cos (123/1024) ≤ (9927946003/10000000000)) ∧ ((149785689/1250000000) ≤ Real.sin (123/1024) ∧ Real.sin (123/1024) ≤ (1198285513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt366 : ((2612584561/5000000000) ≤ Real.cos (2091/2048) ∧ Real.cos (2091/2048) ≤ (5225169123/10000000000)) ∧ ((4263144603/5000000000) ≤ Real.sin (2091/2048) ∧ Real.sin (2091/2048) ≤ (8526289207/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt367 : ((-2925376017/10000000000) ≤ Real.cos (3825/2048) ∧ Real.cos (3825/2048) ≤ (-182836001/625000000)) ∧ ((2390635051/2500000000) ≤ Real.sin (3825/2048) ∧ Real.sin (3825/2048) ≤ (1912508041/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt368 : ((-8890286763/10000000000) ≤ Real.cos (1365/512) ∧ Real.cos (1365/512) ≤ (-4445143381/5000000000)) ∧ ((4578515183/10000000000) ≤ Real.sin (1365/512) ∧ Real.sin (1365/512) ≤ (286157199/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt369 : ((-9612470573/10000000000) ≤ Real.cos (3503/1024) ∧ Real.cos (3503/1024) ≤ (-2403117643/2500000000)) ∧ ((-2756884019/10000000000) ≤ Real.sin (3503/1024) ∧ Real.sin (3503/1024) ≤ (-1378442009/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt370 : ((-5435776937/10000000000) ≤ Real.cos (4237/1024) ∧ Real.cos (4237/1024) ≤ (-679472117/1250000000)) ∧ ((-2098397143/2500000000) ≤ Real.sin (4237/1024) ∧ Real.sin (4237/1024) ≤ (-8393588571/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt371 : ((1372558451/2000000000) ≤ Real.cos (175/32) ∧ Real.cos (175/32) ≤ (107231129/156250000)) ∧ ((-7273381777/10000000000) ≤ Real.sin (175/32) ∧ Real.sin (175/32) ≤ (-454586361/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt372 : ((9812737359/10000000000) ≤ Real.cos (12471/2048) ∧ Real.cos (12471/2048) ≤ (122659217/125000000)) ∧ ((-1926184183/10000000000) ≤ Real.sin (12471/2048) ∧ Real.sin (12471/2048) ≤ (-963092091/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt373 : ((9209088071/10000000000) ≤ Real.cos (205/512) ∧ Real.cos (205/512) ≤ (1151136009/1250000000)) ∧ ((194889051/500000000) ≤ Real.sin (205/512) ∧ Real.sin (205/512) ≤ (3897781021/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt374 : ((5647193937/10000000000) ≤ Real.cos (497/512) ∧ Real.cos (497/512) ≤ (2823596969/5000000000)) ∧ ((257900933/312500000) ≤ Real.sin (497/512) ∧ Real.sin (497/512) ≤ (8252829857/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt375 : ((105410977/2000000000) ≤ Real.cos (3109/2048) ∧ Real.cos (3109/2048) ≤ (263527443/5000000000)) ∧ ((4993050499/5000000000) ≤ Real.sin (3109/2048) ∧ Real.sin (3109/2048) ≤ (9986100999/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp376 : (3087427/16777216) ≤ (((26:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (133/256) 133 256 (3087427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp377 : (((26:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (48859/262144) :=
  rpow_hi 26 (by norm_num) (33/64) 132 256 (48859/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp378 : (3111611/16777216) ≤ (((25:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (67/128) 134 256 (3111611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp379 : (((25:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (787747/4194304) :=
  rpow_hi 25 (by norm_num) (133/256) 133 256 (787747/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp380 : (1524191/8388608) ≤ (((26:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (67/128) 134 256 (1524191/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp381 : (((26:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (385929/2097152) :=
  rpow_hi 26 (by norm_num) (133/256) 133 256 (385929/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (114337/8192) ≤ t) (h4 : t ≤ (28591/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114337/8192) ≤ t ∧ t ≤ (28591/2048) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (39626184591787991859/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9908885519707402447/1024000000000000000) := imul_nn (39626184591787991859/4096000000000000000) (9908885519707402447/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3555425/1048576) (3558303/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6947/2048) (1439/1048576) (by norm_num) hx2
  have hc2r : (-484564739/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4842241/5000000) := cos_encl2 _ (6947/2048) (isub (-484564739/500000000) (-4842241/5000000) (imul_py (-1210986619/1250000000) (-2421970957/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-850457/2500000000) (850457/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1246075841/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-246555923/1000000000) := sin_encl2 _ (6947/2048) (iadd (-1246075841/5000000000) (-246555923/1000000000) (imul_py (-154928539/625000000) (-154928393/625000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-6647529/5000000000) (6647529/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-484564739/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4842241/5000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1246075841/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-246555923/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1690158361/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6737610631/10000000000) := imul_px (-1690158361/2500000000) (-6737610631/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-869260733/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-107207451/625000000) := imul_px (-869260733/5000000000) (-107207451/625000000) hp2 hs2 (by norm_num)
  have hS2 : (809841639/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3262389369/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-869260733/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-107207451/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (62806016624669565493/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31410423945335350409/2048000000000000000) := imul_nn (62806016624669565493/4096000000000000000) (31410423945335350409/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (362693/131072) (363195/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5671/2048) (251/131072) (by norm_num) hx3
  have hc3r : (-1165124183/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9307035673/10000000000) := cos_encl2 _ (5671/2048) (isub (-1165124183/1250000000) (-9307035673/10000000000) (imul_py (-2328505777/2500000000) (-9314006029/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-1742589/2500000000) (1742589/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3622071123/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3657750099/10000000000) := sin_encl2 _ (5671/2048) (iadd (3622071123/10000000000) (3657750099/10000000000) (imul_nn (3639907273/10000000000) (3639913949/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-356723/200000000) (356723/200000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1165124183/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9307035673/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3622071123/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3657750099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2633618713/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-20947303/40000000) := imul_px (-2633618713/5000000000) (-20947303/40000000) hp3 hc3 (by norm_num)
  have hi3 : (509511191/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1033486307/5000000000) := imul_nn (509511191/2500000000) (1033486307/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-202787087/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1974436381/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (149761649/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (175826699/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (79252369183629150423/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1981777103940211049/102400000000000000) := imul_nn (79252369183629150423/4096000000000000000) (1981777103940211049/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (130853/262144) (132059/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (1027/2048) (603/262144) (by norm_num) hx4
  have hc4r : (4378856283/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (274370343/312500000) := cos_encl2 _ (1027/2048) (isub (4378856283/5000000000) (274370343/312500000) (imul_nn (8768770171/10000000000) (8768793371/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-2211521/2000000000) (2211521/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2393461103/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4827275979/10000000000) := sin_encl2 _ (1027/2048) (iadd (2393461103/5000000000) (4827275979/10000000000) (imul_nn (4807092733/10000000000) (1201776363/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-20170527/10000000000) (20170527/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4378856283/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (274370343/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2393461103/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4827275979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (66232293/156250000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2136329721/5000000000) := imul_nn (66232293/156250000) (2136329721/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (14480897/62500000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (587290899/2500000000) := imul_nn (14480897/62500000) (587290899/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (1105497941/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2298223061/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1308233409/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1350408497/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (184018302593871015279/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4601543935442879909/204800000000000000) := imul_nn (184018302593871015279/8192000000000000000) (4601543935442879909/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1894513/524288) (1897359/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3703/1024) (1423/524288) (by norm_num) hx5
  have hc5r : (-8907075973/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-888223587/1000000000) := cos_encl2 _ (3703/1024) (isub (-8907075973/10000000000) (-888223587/1000000000) (imul_py (-8894672303/10000000000) (-444731977/500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-1240367/1000000000) (1240367/1000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-918826221/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4545831193/10000000000) := sin_encl2 _ (3703/1024) (iadd (-918826221/2000000000) (-4545831193/10000000000) (imul_py (-2284994783/5000000000) (-1142493183/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-24141539/10000000000) (24141539/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8907075973/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-888223587/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-918826221/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4545831193/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-965024953/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-38252079/100000000) := imul_px (-965024953/2500000000) (-38252079/100000000) hp5 hc5 (by norm_num)
  have hi5 : (-995489691/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-78307983/400000000) := imul_px (-995489691/5000000000) (-78307983/400000000) hp5 hs5 (by norm_num)
  have hS5 : (-164910393/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1526984839/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (156371859/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (743117419/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (204864402433021333777/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10245638996944953299/409600000000000000) := imul_nn (204864402433021333777/8192000000000000000) (10245638996944953299/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (201787/32768) (201989/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (6309/1024) (101/32768) (by norm_num) hx6
  have hc6r : (9921808551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9929361023/10000000000) := cos_encl2 _ (6309/1024) (isub (9921808551/10000000000) (9929361023/10000000000) (imul_nn (2481390303/2500000000) (4962804181/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-3752661/10000000000) (3752661/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1248090341/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-593448819/5000000000) := sin_encl2 _ (6309/1024) (iadd (-1248090341/10000000000) (-593448819/5000000000) (imul_py (-608748441/5000000000) (-1217491097/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-30593459/10000000000) (30593459/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9921808551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9929361023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1248090341/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-593448819/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (242748821/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (489280173/1250000000) := imul_nn (242748821/625000000) (489280173/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-246004091/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-116155437/2500000000) := imul_px (-246004091/5000000000) (-116155437/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1117438603/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (477451309/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (66739627/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (278495671/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (222489528712430531723/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13908879267916482141/512000000000000000) := imul_nn (222489528712430531723/8192000000000000000) (13908879267916482141/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2124967/1048576) (2131801/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4157/2048) (3417/1048576) (by norm_num) hx7
  have hc7r : (-2229816253/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-880236067/2000000000) := cos_encl2 _ (4157/2048) (isub (-2229816253/5000000000) (-880236067/2000000000) (imul_py (-4430418183/10000000000) (-2215197329/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29214323/10000000000) (29214323/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4475262219/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4489723447/5000000000) := sin_encl2 _ (4157/2048) (iadd (4475262219/5000000000) (4489723447/5000000000) (imul_nn (1792992373/2000000000) (8965009467/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-14437427/10000000000) (14437427/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2229816253/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-880236067/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4475262219/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4489723447/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-324544627/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1589325847/10000000000) := imul_px (-324544627/2000000000) (-1589325847/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1616077819/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1633672303/5000000000) := imul_nn (1616077819/5000000000) (1633672303/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (612154071/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (398965349/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (841408723/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3545840277/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (237757107550940503637/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59453313118193665657/2048000000000000000) := imul_nn (237757107550940503637/8192000000000000000) (59453313118193665657/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4078863/1048576) (4086513/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3987/1024) (3825/1048576) (by norm_num) hx8
  have hc8r : (-7328417799/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-727853487/1000000000) := cos_encl2 _ (3987/1024) (isub (-7328417799/10000000000) (-727853487/1000000000) (imul_py (-7303500631/10000000000) (-3651726019/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-1557323/625000000) (1557323/625000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1714343049/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3402021633/5000000000) := sin_encl2 _ (3987/1024) (iadd (-1714343049/2500000000) (-3402021633/5000000000) (imul_py (-1366146091/2000000000) (-6830685007/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-26641741/10000000000) (26641741/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7328417799/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-727853487/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1714343049/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3402021633/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-621966391/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1225469841/5000000000) := imul_px (-621966391/2500000000) (-1225469841/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-581988521/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-458232321/2000000000) := imul_px (-581988521/2500000000) (-458232321/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1875711493/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-206626123/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (129710101/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (78417417/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (62806016624696091677/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62820847890645340601/2048000000000000000) := imul_nn (62806016624696091677/2048000000000000000) (62820847890645340601/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (362693/65536) (363195/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (5671/1024) (251/65536) (by norm_num) hx9
  have hc9r : (45776141/62500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (737617411/1000000000) := cos_encl2 _ (5671/1024) (isub (45776141/62500000) (737617411/1000000000) (imul_nn (367507569/500000000) (735020529/1000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-1298441/500000000) (1298441/500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-680859949/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6752247831/10000000000) := sin_encl2 _ (5671/1024) (iadd (-680859949/1000000000) (-6752247831/10000000000) (imul_py (-3390224263/5000000000) (-1356079759/2000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-7037741/2500000000) (7037741/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (45776141/62500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (737617411/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-680859949/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6752247831/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (289856239/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1177721371/5000000000) := imul_nn (289856239/1250000000) (1177721371/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1087099221/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1068887153/5000000000) := imul_px (-1087099221/5000000000) (-1068887153/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (443138419/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (351216879/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-568258817/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-441547817/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (26327067177755321807/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32916605196909136179/1024000000000000000) := imul_nn (26327067177755321807/819200000000000000) (32916605196909136179/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (756655/1048576) (765009/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (743/1024) (4177/1048576) (by norm_num) hx10
  have hc10r : (7454614567/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7507540827/10000000000) := cos_encl2 _ (743/1024) (isub (7454614567/10000000000) (7507540827/10000000000) (imul_nn (3740524009/5000000000) (467569211/625000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-26433451/10000000000) (26433451/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6605885403/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6665540001/10000000000) := sin_encl2 _ (743/1024) (iadd (6605885403/10000000000) (6665540001/10000000000) (imul_nn (6635686377/10000000000) (6635739027/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-14900487/5000000000) (14900487/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7454614567/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7507540827/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6605885403/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6665540001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (558376967/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2269690509/10000000000) := imul_nn (558376967/2500000000) (2269690509/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1979216617/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (503783903/2500000000) := imul_nn (1979216617/10000000000) (503783903/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2676646287/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2972124267/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (842698983/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (566019989/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (137084075902920105629/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68558223744603728433/2048000000000000000) := imul_nn (137084075902920105629/4096000000000000000) (68558223744603728433/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2151209/1048576) (2159831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2105/1024) (4311/1048576) (by norm_num) hx11
  have hc11r : (-4697287533/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1156124991/2500000000) := cos_encl2 _ (2105/1024) (isub (-4697287533/10000000000) (-1156124991/2500000000) (imul_py (-932182689/2000000000) (-1165218513/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-4546761/1250000000) (4546761/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (88281289/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1108316051/1250000000) := sin_encl2 _ (2105/1024) (iadd (88281289/100000000) (1108316051/1250000000) (imul_nn (8847291267/10000000000) (8847366041/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-19162367/10000000000) (19162367/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4697287533/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1156124991/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (88281289/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1108316051/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-675742603/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-131813697/1000000000) := imul_px (-675742603/5000000000) (-131813697/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (1258155819/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (637760723/2500000000) := imul_nn (1258155819/5000000000) (637760723/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1325161081/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1653987297/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3359010621/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (368308287/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (284116771616703422231/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (71045966024114239763/2048000000000000000) := imul_nn (284116771616703422231/8192000000000000000) (71045966024114239763/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (856239/262144) (858449/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (3349/1024) (1105/262144) (by norm_num) hx12
  have hc12r : (-1240304809/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2477878069/2500000000) := cos_encl2 _ (3349/1024) (isub (-1240304809/1250000000) (-2477878069/2500000000) (imul_py (-9917019427/10000000000) (-9916931321/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-1083809/2000000000) (1083809/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1327386417/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4975079/40000000) := sin_encl2 _ (3349/1024) (iadd (-1327386417/10000000000) (-4975079/40000000) (imul_py (-257116759/2000000000) (-321393093/2500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-20901311/5000000000) (20901311/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1240304809/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2477878069/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1327386417/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4975079/40000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2728665021/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-107973137/400000000) := imul_px (-2728665021/10000000000) (-107973137/400000000) hp12 hc12 (by norm_num)
  have hi12 : (-365030521/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-338731663/10000000000) := imul_px (-365030521/10000000000) (-338731663/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-70175197/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-130667641/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (29939801/100000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3344351207/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (553225/2097152) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (293268614683972507863/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7333446707920833613/204800000000000000) := imul_nn (293268614683972507863/8192000000000000000) (7333446707920833613/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (574549/131072) (575659/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (4493/1024) (555/131072) (by norm_num) hx13
  have hc13r : (-1615157699/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3150025503/10000000000) := cos_encl2 _ (4493/1024) (isub (-1615157699/5000000000) (-3150025503/10000000000) (imul_py (-3190184751/10000000000) (-63803123/200000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-40130647/10000000000) (40130647/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9490993209/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9463891757/10000000000) := sin_encl2 _ (4493/1024) (iadd (-9490993209/10000000000) (-9463891757/10000000000) (imul_py (-1895496993/2000000000) (-9477400001/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-3377061/2500000000) (3377061/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1615157699/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3150025503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9490993209/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9463891757/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-852151507/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-411343029/5000000000) := imul_px (-852151507/10000000000) (-411343029/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-100148291/400000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-98866651/400000000) := imul_px (-100148291/400000000) (-98866651/400000000) hp13 hs13 (by norm_num)
  have hS13 : (-2255655447/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-934013593/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (19610913/400000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (218171233/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4258639/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (3771773723701406323/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9431661013881925229/256000000000000000) := imul_nn (3771773723701406323/102400000000000000) (9431661013881925229/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1420243/262144) (1422637/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11105/2048) (1197/262144) (by norm_num) hx14
  have hc14r : (6483445833/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1310554369/2000000000) := cos_encl2 _ (11105/2048) (isub (6483445833/10000000000) (1310554369/2000000000) (imul_nn (3259037431/5000000000) (203691963/312500000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-34629029/10000000000) (34629029/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-761354937/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1510788823/2000000000) := sin_encl2 _ (11105/2048) (iadd (-761354937/1000000000) (-1510788823/2000000000) (imul_py (-3791893137/5000000000) (-7583707211/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-3720387/1250000000) (3720387/1250000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6483445833/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1310554369/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-761354937/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1510788823/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (814421531/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (332664129/2000000000) := imul_nn (814421531/5000000000) (332664129/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1932582753/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-379557099/2000000000) := imul_px (-1932582753/10000000000) (-379557099/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-125362477/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-204706541/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-180288741/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1025100563/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (513587/2097152) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (309630335843316022327/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (302444778514604869/8000000000000000) := imul_nn (309630335843316022327/8192000000000000000) (302444778514604869/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (51147/524288) (55861/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (209/2048) (2357/524288) (by norm_num) hx15
  have hc15r : (9943292979/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1244069153/1250000000) := cos_encl2 _ (209/2048) (isub (9943292979/10000000000) (1244069153/1250000000) (imul_nn (9947872837/10000000000) (4973986683/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-2289929/5000000000) (2289929/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (608753/6250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (66466233/625000000) := sin_encl2 _ (209/2048) (iadd (608753/6250000) (66466233/625000000) (imul_nn (254681779/2500000000) (254684353/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-11180579/2500000000) (11180579/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9943292979/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1244069153/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (608753/6250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (66466233/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2409459951/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1218677033/5000000000) := imul_nn (2409459951/10000000000) (1218677033/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (1475131/62500000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (130219243/5000000000) := imul_nn (1475131/62500000) (130219243/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (891323783/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (89305901/400000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-150786121/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-764662077/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (124163/524288) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (158504738367311238877/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19817771039395791879/512000000000000000) := imul_nn (158504738367311238877/4096000000000000000) (19817771039395791879/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (130853/131072) (132059/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1027/1024) (603/131072) (by norm_num) hx16
  have hc16r : (5339505781/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (338570761/625000000) := cos_encl2 _ (1027/1024) (isub (5339505781/10000000000) (338570761/625000000) (imul_nn (134457263/250000000) (5378347437/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-38784739/10000000000) (38784739/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2101417611/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1691049221/2000000000) := sin_encl2 _ (1027/1024) (iadd (2101417611/2500000000) (1691049221/2000000000) (imul_nn (4215206833/5000000000) (8430502883/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-12371611/5000000000) (12371611/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5339505781/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (338570761/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2101417611/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1691049221/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (25017807/200000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (320724193/2500000000) := imul_nn (25017807/200000000) (320724193/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (61537601/312500000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1001194689/5000000000) := imul_nn (61537601/312500000) (1001194689/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (758384479/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3515544297/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (95364283/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1237727301/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3850025/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (80985278529812023003/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (81004402719936860601/2048000000000000000) := imul_nn (80985278529812023003/2048000000000000000) (81004402719936860601/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1934009/1048576) (1943879/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3787/2048) (4935/1048576) (by norm_num) hx17
  have hc17r : (-2792705371/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-540433919/2000000000) := cos_encl2 _ (3787/2048) (isub (-2792705371/10000000000) (-540433919/2000000000) (imul_py (-1373726349/5000000000) (-686855567/2500000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-45252673/10000000000) (45252673/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9602133443/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9628101061/10000000000) := sin_encl2 _ (3787/2048) (iadd (9602133443/10000000000) (9628101061/10000000000) (imul_nn (9615064007/10000000000) (9615170497/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-3232641/2500000000) (3232641/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2792705371/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-540433919/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9602133443/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9628101061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-640868277/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-613266381/10000000000) := imul_px (-640868277/10000000000) (-613266381/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2179236137/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (220945059/1000000000) := imul_nn (2179236137/10000000000) (220945059/1000000000) hp17 hs17 (by norm_num)
  have hS17 : (2392669639/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (725569479/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2942150401/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3447177891/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3737377/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (41309554460308278311/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4131930946501742123/102400000000000000) := imul_nn (41309554460308278311/1024000000000000000) (4131930946501742123/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1385253/524288) (1390299/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5421/2048) (2523/524288) (by norm_num) hx18
  have hc18r : (-8824335169/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8778546111/10000000000) := cos_encl2 _ (5421/2048) (isub (-8824335169/10000000000) (-8778546111/10000000000) (imul_py (-2200372899/2500000000) (-2200347421/2500000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-22843573/10000000000) (22843573/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1176140601/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2394663581/5000000000) := sin_encl2 _ (5421/2048) (iadd (1176140601/2500000000) (2394663581/5000000000) (imul_nn (47469173/100000000) (2373486133/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-2647181/625000000) (2647181/625000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8824335169/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8778546111/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1176140601/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2394663581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-491438319/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-966797609/5000000000) := imul_px (-491438319/2500000000) (-966797609/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (518122207/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (533447301/5000000000) := imul_nn (518122207/5000000000) (533447301/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (426916363/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (484341349/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (795678963/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4514072493/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (56779/262144) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (336658319560845659163/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10523056856671662947/256000000000000000) := imul_nn (336658319560845659163/8192000000000000000) (10523056856671662947/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (890469/262144) (893083/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6967/2048) (1307/262144) (by norm_num) hx19
  have hc19r : (-967605401/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1930054697/2000000000) := cos_encl2 _ (6967/2048) (isub (-967605401/1000000000) (-1930054697/2000000000) (imul_py (-9663223801/10000000000) (-4831551847/5000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-12830209/10000000000) (12830209/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1310762121/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-39455223/156250000) := sin_encl2 _ (6967/2048) (iadd (-1310762121/5000000000) (-39455223/156250000) (imul_py (-10293381/40000000) (-160832079/625000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-3011187/625000000) (3011187/625000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-967605401/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1930054697/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1310762121/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-39455223/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1047890989/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1033146059/5000000000) := imul_px (-1047890989/5000000000) (-1033146059/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-567808247/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-108135071/2000000000) := imul_px (-567808247/10000000000) (-108135071/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-333773123/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-54880471/500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (426323321/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1986698569/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1769149/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (342523040961234963513/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85650981433207774217/2048000000000000000) := imul_nn (342523040961234963513/8192000000000000000) (85650981433207774217/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4312465/1048576) (4322927/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8433/2048) (5231/1048576) (by norm_num) hx20
  have hc20r : (-1128806759/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5561320843/10000000000) := cos_encl2 _ (8433/2048) (isub (-1128806759/2000000000) (-5561320843/10000000000) (imul_py (-2801356089/5000000000) (-280132123/500000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-41321617/10000000000) (41321617/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8311042277/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2063759759/2500000000) := sin_encl2 _ (8433/2048) (iadd (-8311042277/10000000000) (-2063759759/2500000000) (imul_py (-258846631/312500000) (-8282989121/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-5590017/2000000000) (5590017/2000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1128806759/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5561320843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8311042277/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2063759759/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-595160529/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-231846051/2000000000) := imul_px (-595160529/5000000000) (-231846051/2000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1752790467/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1720722699/10000000000) := imul_px (-1752790467/10000000000) (-1720722699/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2859186673/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-90273587/400000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1657796101/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2252674439/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3449737/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (348101561961875310097/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (544037131356100207/12800000000000000) := imul_nn (348101561961875310097/8192000000000000000) (544037131356100207/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5026611/1048576) (5037261/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (2457/512) (5325/1048576) (by norm_num) hx21
  have hc21r : (406355371/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (91390899/1000000000) := cos_encl2 _ (2457/512) (isub (406355371/5000000000) (91390899/1000000000) (imul_nn (863304299/10000000000) (863315433/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-50593557/10000000000) (50593557/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-622940551/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9958151971/10000000000) := sin_encl2 _ (2457/512) (iadd (-622940551/625000000) (-9958151971/10000000000) (imul_py (-9962664627/10000000000) (-62265851/62500000) pt57.2 hd21.1 (by norm_num)) (imul_px (-4384189/10000000000) (4384189/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (406355371/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (91390899/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-622940551/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9958151971/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (20641749/1250000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (37583657/2000000000) := imul_nn (20641749/1250000000) (37583657/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2049428051/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2023388281/10000000000) := imul_px (-2049428051/10000000000) (-2023388281/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2694052681/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-206892139/1000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-7832639/200000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (114643079/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3367361/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (353420520989521956701/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (88375994783993258883/2048000000000000000) := imul_nn (353420520989521956701/8192000000000000000) (88375994783993258883/2048000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2853719/524288) (2859177/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5579/1024) (2729/524288) (by norm_num) hx22
  have hc22r : (6673523897/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6750782109/10000000000) := cos_encl2 _ (5579/1024) (isub (6673523897/10000000000) (6750782109/10000000000) (imul_nn (3356053769/5000000000) (1678049617/2500000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-38583641/10000000000) (38583641/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-930940171/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-737754489/1000000000) := sin_encl2 _ (5579/1024) (iadd (-930940171/1250000000) (-737754489/1000000000) (imul_py (-3706291669/5000000000) (-185312073/250000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-3493803/1000000000) (3493803/1000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6673523897/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6750782109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-930940171/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-737754489/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (132336777/1000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (677475941/5000000000) := imul_nn (132336777/1000000000) (677475941/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1494794667/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-58519039/400000000) := imul_px (-1494794667/10000000000) (-58519039/400000000) hp22 hs22 (by norm_num)
  have hS22 : (-1370684911/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-178492377/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1886426617/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1233689817/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1645243/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (179251501083291644711/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (89646915127655973777/2048000000000000000) := imul_nn (179251501083291644711/4096000000000000000) (89646915127655973777/2048000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1589499/262144) (1592325/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12429/2048) (1413/262144) (by norm_num) hx23
  have hc23r : (1219946007/1250000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1956527961/2000000000) := cos_encl2 _ (12429/2048) (isub (1219946007/1250000000) (1956527961/2000000000) (imul_nn (9771032957/10000000000) (1221396863/1250000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-11464901/10000000000) (11464901/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2179671089/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-414860731/2000000000) := sin_encl2 _ (12429/2048) (iadd (-2179671089/10000000000) (-414860731/2000000000) (imul_py (-1063501411/5000000000) (-1063485961/5000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-52668267/10000000000) (52668267/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (1219946007/1250000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (1956527961/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2179671089/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-414860731/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1890822887/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (959326009/5000000000) := imul_nn (1890822887/10000000000) (959326009/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-17099803/400000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-100469119/2500000000) := imul_px (-17099803/400000000) (-100469119/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (65017247/1250000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (120468251/1000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-578480423/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1635566293/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3178815/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3218529/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (363369140800385053337/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (90863737063503770213/2048000000000000000) := imul_nn (363369140800385053337/8192000000000000000) (90863737063503770213/2048000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (196093/524288) (201731/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (777/2048) (2819/524288) (by norm_num) hx24
  have hc24r : (9268842713/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (290900123/312500000) := cos_encl2 _ (777/2048) (isub (9268842713/10000000000) (290900123/312500000) (imul_nn (2322189047/2500000000) (9288890461/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-796539/400000000) (796539/400000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (3653583051/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1876762947/5000000000) := sin_encl2 _ (777/2048) (iadd (3653583051/10000000000) (1876762947/5000000000) (imul_nn (462940963/1250000000) (3703581241/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-49944653/10000000000) (49944653/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9268842713/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (290900123/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (3653583051/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1876762947/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1756187453/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (111612139/625000000) := imul_nn (1756187453/10000000000) (111612139/625000000) hp24 hc24 (by norm_num)
  have hi24 : (138450439/2000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (720073697/10000000000) := imul_nn (138450439/2000000000) (720073697/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2276325429/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1495238367/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1621669497/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-228873149/2500000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-1436830619/10000000000) (-1084811337/10000000000) hM hS24 (by norm_num)
  have e2 := imul_px (-22639234663/10000000000) (-511106821/400000000) hT hI24 (by norm_num)
  have e3 := icmul (5268562359/1250000000) (334836417/78125000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (1807243359/1000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (14498289757/5000000000) := iadd (1807243359/1000000000) (14498289757/5000000000) (iadd (-12038032641/5000000000) (-6931240931/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (31771023019/10000000000) (8349679717/2000000000) hT hS24 (by norm_num)
  have f2 := imul_nx (2726809/62500000) (779161517/10000000000) hM hI24 (by norm_num)
  have f3 := icmul (415351317/250000000) (2160221091/1250000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (6855046387/5000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (4939611293/2000000000) := isub (6855046387/5000000000) (4939611293/2000000000) (isub (15495930751/5000000000) (8262421829/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (133/256) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (5/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-858018319/10000000000) (-836933083/10000000000) hM hr24 (by norm_num)
  have u2 := imul_nn (9661870021/10000000000) (10052552281/10000000000) hT hi24 (by norm_num)
  have hY := iadd (4401925851/5000000000) (4607809599/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1225568877/500000000) (1246524479/500000000) hT hr24 (by norm_num)
  have v2 := imul_py (-34597291/1000000000) (-82475359/2500000000) hM hi24 (by norm_num)
  have hYI := isub (48518123/19531250) (2527646249/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1257476807/5000000000) (-2475891113/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1951456377507/10000000000) (-97524858959/500000000) hm hsq (by norm_num)
  have hwi := imul_nn (1090402603/2000000000) (1635990143/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-174244976367/5000000000) (-171271933659/5000000000) hw hr24 (by norm_num)
  have g2 := imul_nn (377416797/10000000000) (471213389/10000000000) hwi hi24 (by norm_num)
  have hZ := iadd (-348112535937/10000000000) (-342072653929/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (191495137/2000000000) (11686167/100000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-140519240829/10000000000) (-67511797681/5000000000) hw hi24 (by norm_num)
  have hZI := isub (135981071047/10000000000) (141687857529/10000000000) g3 g4 (by norm_num)
  have hPR2 : (12255899907/10000000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (23406901393/10000000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (61760721/400000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (2553877741/2000000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (12255899907/10000000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (61760721/400000000)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 24 σ t (133/256) (67/128) (28591/2048) (3218529/16777216) (12255899907/10000000000) (61760721/400000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (135/256)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (57155/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (57155/4096) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-121/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp70 rp71 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3961682710495446727/409600000000000000) := imul_nn (2474882008185959487/256000000000000000) (3961682710495446727/409600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1774359/524288) (1776873/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (867/256) (1257/524288) (by norm_num) hx2
  have hc2r : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9695221123/10000000000) := cos_encl2 _ (867/256) (isub (-970688563/1000000000) (-9695221123/10000000000) (imul_py (-4850533659/5000000000) (-1940207887/2000000000) pt69.1 hd2.1 (by norm_num)) (imul_nx (-727289/1250000000) (727289/1250000000) pt69.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240352089/1000000000) := sin_encl2 _ (867/256) (iadd (-306255651/1250000000) (-240352089/1000000000) (imul_py (-2426786537/10000000000) (-2426779561/10000000000) pt69.2 hd2.1 (by norm_num)) (imul_nx (-23258671/10000000000) (23258671/10000000000) pt69.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9695221123/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-240352089/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6753199999/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-672684349/1000000000) := imul_px (-6753199999/10000000000) (-672684349/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-26633229/156250000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-208454617/1250000000) := imul_px (-26633229/156250000) (-208454617/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (3246800001/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (327315651/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-26633229/156250000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-208454617/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp73 rp74 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12558237071775327569/819200000000000000) := imul_nn (3922595176686159049/256000000000000000) (12558237071775327569/819200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (361237/131072) (362219/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (1413/512) (491/131072) (by norm_num) hx3
  have hc3r : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9265830587/10000000000) := cos_encl2 _ (1413/512) (isub (-74350499/80000000) (-9265830587/10000000000) (imul_py (-9279854037/10000000000) (-371191557/400000000) pt72.1 hd3.1 (by norm_num)) (imul_px (-6979169/5000000000) (6979169/5000000000) pt72.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (37609281/100000000) := sin_encl2 _ (1413/512) (iadd (92284417/250000000) (37609281/100000000) (imul_nn (3726139317/10000000000) (3726165463/10000000000) pt72.2 hd3.1 (by norm_num)) (imul_nx (-34762637/10000000000) (34762637/10000000000) pt72.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9265830587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (37609281/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1307347029/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5191314541/10000000000) := imul_px (-1307347029/2500000000) (-5191314541/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (32314793/156250000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1058088539/5000000000) := imul_nn (32314793/156250000) (1058088539/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-396517623/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1918158031/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1420391/39062500) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (224270071/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp76 rp77 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (792336542098581809/40960000000000000) := imul_nn (4949764016375239539/256000000000000000) (792336542098581809/40960000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (509039/1048576) (519057/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (251/512) (5009/1048576) (by norm_num) hx4
  have hc4r : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8844716779/10000000000) := cos_encl2 _ (251/512) (isub (8799633191/10000000000) (8844716779/10000000000) (imul_nn (1764424931/2000000000) (1764445063/2000000000) pt75.1 hd4.1 (by norm_num)) (imul_px (-2811433/1250000000) (2811433/1250000000) pt75.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1187617523/2500000000) := sin_encl2 _ (251/512) (iadd (1166532407/2500000000) (1187617523/2500000000) (imul_nn (4708272999/10000000000) (4708326721/10000000000) pt75.2 hd4.1 (by norm_num)) (imul_px (-42143371/10000000000) (42143371/10000000000) pt75.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8844716779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1187617523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4236155071/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2140490379/5000000000) := imul_nn (4236155071/10000000000) (2140490379/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1123140491/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (574825389/2500000000) := imul_nn (1123140491/5000000000) (574825389/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (563391739/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2362822727/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1304950539/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1373920849/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp79 rp80 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1839748477704437069/81920000000000000) := imul_nn (11492996132685245547/512000000000000000) (1839748477704437069/81920000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3772461/1048576) (3783635/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7379/2048) (5587/1048576) (by norm_num) hx5
  have hc5r : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8930296553/10000000000) := cos_encl2 _ (7379/2048) (isub (-561116831/625000000) (-8930296553/10000000000) (imul_py (-2238536619/2500000000) (-8954019373/10000000000) pt78.1 hd5.1 (by norm_num)) (imul_nx (-1186141/500000000) (1186141/500000000) pt78.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404559583/10000000000) := sin_encl2 _ (7379/2048) (iadd (-1125010341/2500000000) (-4404559583/10000000000) (imul_py (-2226166037/5000000000) (-4452268873/10000000000) pt78.2 hd5.1 (by norm_num)) (imul_nx (-4770929/1000000000) (4770929/1000000000) pt78.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8930296553/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4404559583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1933197949/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3821802601/10000000000) := imul_px (-1933197949/5000000000) (-3821802601/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1937981151/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1884971811/10000000000) := imul_px (-1937981151/10000000000) (-1884971811/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-806414471/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-729489937/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (671919927/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (862869887/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp82 rp83 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4096320498551214059/163840000000000000) := imul_nn (12794954369750871061/512000000000000000) (4096320498551214059/163840000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (100607/16384) (100801/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (3147/512) (97/16384) (by norm_num) hx6
  have hc6r : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9914777763/10000000000) := cos_encl2 _ (3147/512) (isub (4949233997/5000000000) (9914777763/10000000000) (imul_nn (9906536067/10000000000) (990670969/1000000000) pt81.1 hd6.1 (by norm_num)) (imul_nx (-8068073/10000000000) (8068073/10000000000) pt81.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-260816009/2000000000) := sin_encl2 _ (3147/512) (iadd (-568563/4000000) (-260816009/2000000000) (imul_py (-272551143/2000000000) (-136273183/1000000000) pt81.2 hd6.1 (by norm_num)) (imul_px (-11730357/2000000000) (11730357/2000000000) pt81.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9914777763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-260816009/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3847818969/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3881231827/10000000000) := imul_nn (3847818969/10000000000) (3881231827/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-278211583/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-506933389/10000000000) := imul_px (-278211583/5000000000) (-506933389/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2234990027/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2422251953/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (115496761/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (177968249/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp85 rp86 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (5560924728465366981/204800000000000000) := imul_nn (13895744374397320439/512000000000000000) (5560924728465366981/204800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2104625/1048576) (2118351/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1031/512) (6863/1048576) (by norm_num) hx7
  have hc7r : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2113082797/5000000000) := cos_encl2 _ (1031/512) (isub (-543066221/1250000000) (-2113082797/5000000000) (imul_py (-535674197/1250000000) (-2142650893/5000000000) pt84.1 hd7.1 (by norm_num)) (imul_px (-924003/156250000) (924003/156250000) pt84.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9063279337/10000000000) := sin_encl2 _ (1031/512) (iadd (4503494717/5000000000) (9063279337/10000000000) (imul_nn (4517518811/5000000000) (9035231149/10000000000) pt84.2 hd7.1 (by norm_num)) (imul_nx (-7012047/2500000000) (7012047/2500000000) pt84.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2113082797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9063279337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-313773971/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-757284639/5000000000) := imul_px (-313773971/2000000000) (-757284639/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (161395823/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1636437831/5000000000) := imul_nn (161395823/500000000) (1636437831/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (166530043/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (36307307/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3343413221/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5670019/15625000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp88 rp89 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (23770096262952390337/819200000000000000) := imul_nn (14849292049129032041/512000000000000000) (23770096262952390337/819200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1014349/262144) (1018035/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7939/2048) (1843/262144) (by norm_num) hx8
  have hc8r : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1474368463/2000000000) := cos_encl2 _ (7939/2048) (isub (-7466303427/10000000000) (-1474368463/2000000000) (imul_py (-148383291/200000000) (-927372649/1250000000) pt87.1 hd8.1 (by norm_num)) (imul_nx (-47138877/10000000000) (47138877/10000000000) pt87.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3326298661/5000000000) := sin_encl2 _ (7939/2048) (iadd (-675708371/1000000000) (-3326298661/5000000000) (imul_py (-6704923369/10000000000) (-6704757663/10000000000) pt87.2 hd8.1 (by norm_num)) (imul_nx (-52160341/10000000000) (52160341/10000000000) pt87.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1474368463/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3326298661/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2514170211/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-615569359/2500000000) := imul_px (-2514170211/10000000000) (-615569359/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-56883767/250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1111020799/5000000000) := imul_px (-56883767/250000000) (-1111020799/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1848050039/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1554594761/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1068062541/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (703385281/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp91 rp92 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (25116474143540515841/819200000000000000) := imul_nn (3922595176687815761/128000000000000000) (25116474143540515841/819200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5780307/1048576) (5796013/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11305/2048) (7853/1048576) (by norm_num) hx9
  have hc9r : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3639140221/5000000000) := cos_encl2 _ (11305/2048) (isub (7174545121/10000000000) (3639140221/5000000000) (imul_nn (144526229/200000000) (7226514113/10000000000) pt90.1 hd9.1 (by norm_num)) (imul_nx (-51766329/10000000000) (51766329/10000000000) pt90.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857811887/10000000000) := sin_encl2 _ (11305/2048) (iadd (-6966247417/10000000000) (-6857811887/10000000000) (imul_py (-276485063/400000000) (-6911932729/10000000000) pt90.2 hd9.1 (by norm_num)) (imul_px (-27060421/5000000000) (27060421/5000000000) pt90.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3639140221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6857811887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2252061873/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1152159693/5000000000) := imul_nn (2252061873/10000000000) (1152159693/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2205529053/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-107632027/500000000) := imul_px (-2205529053/10000000000) (-107632027/500000000) hp9 hs9 (by norm_num)
  have hS9 : (202005917/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5997797/80000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-71091657/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-372934989/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp94 rp95 h1 h2
  have hx10r : (1644276014906379851/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13160425099012568139/409600000000000000) := imul_nn (1644276014906379851/51200000000000000) (13160425099012568139/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (366391/524288) (374473/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1447/2048) (4041/524288) (by norm_num) hx10
  have hc10r : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3828072921/5000000000) := cos_encl2 _ (1447/2048) (isub (3777921611/5000000000) (3828072921/5000000000) (imul_nn (7605881567/10000000000) (7606107497/10000000000) pt93.1 hd10.1 (by norm_num)) (imul_px (-10007669/2000000000) (10007669/2000000000) pt93.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (818838351/1250000000) := sin_encl2 _ (1447/2048) (iadd (6433264363/10000000000) (818838351/1250000000) (imul_nn (3245944583/5000000000) (1298416401/2000000000) pt93.2 hd10.1 (by norm_num)) (imul_px (-58624803/10000000000) (58624803/10000000000) pt93.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3828072921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (818838351/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2243566549/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2293891769/10000000000) := imul_nn (2243566549/10000000000) (2293891769/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (47755943/250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1962686283/10000000000) := imul_nn (47755943/250000000) (1962686283/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2647578383/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1521808197/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (96596401/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (243363261/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp97 rp98 h1 h2
  have hx11r : (8561685071523238097/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (27410340863368375353/819200000000000000) := imul_nn (8561685071523238097/256000000000000000) (27410340863368375353/819200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2126671/1048576) (2143409/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2085/1024) (8369/1048576) (by norm_num) hx11
  have hc11r : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4415765883/10000000000) := cos_encl2 _ (2085/1024) (isub (-113964047/250000000) (-4415765883/10000000000) (imul_py (-4487235343/10000000000) (-224354621/500000000) pt96.1 hd11.1 (by norm_num)) (imul_px (-71326537/10000000000) (71326537/10000000000) pt96.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4486260123/5000000000) := sin_encl2 _ (2085/1024) (iadd (8900607657/10000000000) (4486260123/5000000000) (imul_nn (8936421631/10000000000) (279272071/312500000) pt96.2 hd11.1 (by norm_num)) (imul_nx (-17906987/5000000000) (17906987/5000000000) pt96.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4415765883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4486260123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1299343773/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1246906531/10000000000) := imul_px (-1299343773/10000000000) (-1246906531/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2513318441/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (255747067/1000000000) := imul_nn (2513318441/10000000000) (255747067/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (134823461/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1796709863/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3286089649/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (150971479/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp100 rp101 h1 h2
  have hx12r : (17744718386129416883/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (28404967913736835883/819200000000000000) := imul_nn (17744718386129416883/512000000000000000) (28404967913736835883/819200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3399193/1048576) (3416551/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (13/4) (8679/1048576) (by norm_num) hx12
  have hc12r : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4966000493/5000000000) := cos_encl2 _ (13/4) (isub (-9950252007/10000000000) (-4966000493/5000000000) (imul_py (-9941296761/10000000000) (-1242619529/1250000000) pt99.1 hd12.1 (by norm_num)) (imul_nx (-4477623/5000000000) (4477623/5000000000) pt99.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249907693/2500000000) := sin_encl2 _ (13/4) (iadd (-1164234857/10000000000) (-249907693/2500000000) (imul_py (-540975673/5000000000) (-1081914283/10000000000) pt99.2 hd12.1 (by norm_num)) (imul_nx (-82283511/10000000000) (82283511/10000000000) pt99.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4966000493/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-249907693/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-677470469/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-669695039/2500000000) := imul_px (-677470469/2500000000) (-669695039/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-15853563/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-53922489/2000000000) := imul_px (-15853563/500000000) (-53922489/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-680823633/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-882070293/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2969018389/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (350467453/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp103 rp104 h1 h2
  have hx13r : (18316303361626137459/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2931993610515303733/81920000000000000) := imul_nn (18316303361626137459/512000000000000000) (2931993610515303733/81920000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4569799/1048576) (4587833/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8943/2048) (9017/1048576) (by norm_num) hx13
  have hc13r : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-826856553/2500000000) := cos_encl2 _ (8943/2048) (isub (-433670349/1250000000) (-826856553/2500000000) (imul_py (-677691429/2000000000) (-3388331859/10000000000) pt102.1 hd13.1 (by norm_num)) (imul_nx (-80905647/10000000000) (80905647/10000000000) pt102.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9378933373/10000000000) := sin_encl2 _ (8943/2048) (iadd (-4718778917/5000000000) (-9378933373/10000000000) (imul_py (-9408419537/10000000000) (-940807167/1000000000) pt102.2 hd13.1 (by norm_num)) (imul_nx (-29138297/10000000000) (29138297/10000000000) pt102.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-826856553/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9378933373/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-453043897/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-427591259/5000000000) := imul_px (-453043897/5000000000) (-427591259/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2464791509/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2425057839/10000000000) := imul_px (-2464791509/10000000000) (-2425057839/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-113386753/500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1737252811/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1575709/31250000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1079616691/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2085865/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp106 rp107 h1 h2
  have hx14r : (235568854884698239/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3770883041855279189/102400000000000000) := imul_nn (235568854884698239/6400000000000000) (3770883041855279189/102400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5653577/1048576) (5671863/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2765/512) (9143/1048576) (by norm_num) hx14
  have hc14r : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6417306033/10000000000) := cos_encl2 _ (2765/512) (isub (125646927/200000000) (6417306033/10000000000) (imul_nn (793713187/1250000000) (6349946887/10000000000) pt105.1 hd14.1 (by norm_num)) (imul_nx (-33679573/5000000000) (33679573/5000000000) pt105.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383475167/500000000) := sin_encl2 _ (2765/512) (iadd (-7780533027/10000000000) (-383475167/500000000) (imul_py (-3862582509/5000000000) (-7724871349/10000000000) pt105.2 hd14.1 (by norm_num)) (imul_px (-55368009/10000000000) (55368009/10000000000) pt105.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6417306033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-383475167/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (781066797/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (806114301/5000000000) := imul_nn (781066797/5000000000) (806114301/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1954713991/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1907056401/10000000000) := imul_px (-1954713991/10000000000) (-1907056401/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-352800733/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-125024209/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1450487111/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-82743971/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2011339/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp109 rp110 h1 h2
  have hx15r : (19338186486064176211/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (120920788471912429/3200000000000000) := imul_nn (19338186486064176211/512000000000000000) (120920788471912429/3200000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (73963/1048576) (92949/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (163/2048) (9493/1048576) (by norm_num) hx15
  have hc15r : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246942731/1250000000) := cos_encl2 _ (163/2048) (isub (9960737643/10000000000) (1246942731/1250000000) (imul_nn (9967935491/10000000000) (1246043/1250000) pt108.1 hd15.1 (by norm_num)) (imul_px (-899731/1250000000) (899731/1250000000) pt108.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (885304143/10000000000) := sin_encl2 _ (163/2048) (iadd (176195033/2500000000) (885304143/10000000000) (imul_nn (397512923/5000000000) (795058429/10000000000) pt108.2 hd15.1 (by norm_num)) (imul_px (-45122857/5000000000) (45122857/5000000000) pt108.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1246942731/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (885304143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (477657797/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1208638737/5000000000) := imul_nn (477657797/2000000000) (1208638737/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (84492669/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (214527271/10000000000) := imul_nn (84492669/5000000000) (214527271/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1682687519/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (458450653/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1281501773/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-612912439/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1944037/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp112 rp113 h1 h2
  have hx16r : (9899528032753785361/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (7923365420983291839/204800000000000000) := imul_nn (9899528032753785361/256000000000000000) (7923365420983291839/204800000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (127239/131072) (129657/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (2007/2048) (1209/131072) (by norm_num) hx16
  have hc16r : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5646991233/10000000000) := cos_encl2 _ (2007/2048) (isub (2746773573/5000000000) (5646991233/10000000000) (imul_nn (1114030141/2000000000) (2785193837/5000000000) pt111.1 hd16.1 (by norm_num)) (imul_px (-76603559/10000000000) (76603559/10000000000) pt111.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8356245821/10000000000) := sin_encl2 _ (2007/2048) (iadd (515820669/625000000) (8356245821/10000000000) (imul_nn (1660902323/2000000000) (830486491/1000000000) pt111.2 hd16.1 (by norm_num)) (imul_px (-51380911/10000000000) (51380911/10000000000) pt111.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5646991233/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8356245821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1273114551/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (13229269/100000000) := imul_nn (1273114551/10000000000) (13229269/100000000) hp16 hc16 (by norm_num)
  have hi16 : (956320253/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1957626977/10000000000) := imul_nn (956320253/5000000000) (1957626977/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (295580207/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (723036033/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (631138733/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (672357269/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1882869/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp115 rp116 h1 h2
  have hx17r : (5057994122474681479/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (32386461735916835841/819200000000000000) := imul_nn (5057994122474681479/128000000000000000) (32386461735916835841/819200000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (238055/131072) (240537/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3739/2048) (1241/131072) (by norm_num) hx17
  have hc17r : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1214814183/5000000000) := cos_encl2 _ (3739/2048) (isub (-2612985009/10000000000) (-1214814183/5000000000) (imul_py (-504272639/2000000000) (-126062509/500000000) pt114.1 hd17.1 (by norm_num)) (imul_px (-45810907/5000000000) (45810907/5000000000) pt114.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (388031589/400000000) := sin_encl2 _ (3739/2048) (iadd (2413152763/2500000000) (388031589/400000000) (imul_nn (9676483517/10000000000) (483845863/500000000) pt114.2 hd17.1 (by norm_num)) (imul_nx (-4774493/2000000000) (4774493/2000000000) pt114.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1214814183/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (388031589/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-296513211/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-54534339/1000000000) := imul_px (-296513211/5000000000) (-54534339/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (1083290703/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2201629401/10000000000) := imul_nn (1083290703/5000000000) (2201629401/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (73836739/312500000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (122793471/400000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2797720139/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3546343939/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (913481/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp118 rp119 h1 h2
  have hx18r : (2580018090391224323/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1651991978226064643/40960000000000000) := imul_nn (2580018090391224323/64000000000000000) (1651991978226064643/40960000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2740309/1048576) (2760619/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1343/512) (10155/1048576) (by norm_num) hx18
  have hc18r : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-172740053/200000000) := cos_encl2 _ (1343/512) (isub (-1746681351/2000000000) (-172740053/200000000) (imul_py (-2171352089/2500000000) (-8685001049/10000000000) pt117.1 hd18.1 (by norm_num)) (imul_px (-47998399/10000000000) (47998399/10000000000) pt117.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5040290499/10000000000) := sin_encl2 _ (1343/512) (iadd (76122333/156250000) (5040290499/10000000000) (imul_nn (2477971847/5000000000) (4956176117/10000000000) pt117.2 hd18.1 (by norm_num)) (imul_nx (-42057191/5000000000) (42057191/5000000000) pt117.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-172740053/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (5040290499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-96182763/500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1881060079/10000000000) := imul_px (-96182763/500000000) (-1881060079/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (16578747/156250000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (277548659/2500000000) := imul_nn (16578747/156250000) (277548659/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (109780097/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (148597087/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3858759947/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (186261543/400000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1775607/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (898075/4194304) := rpow_mid 19 (by norm_num) rp121 rp122 h1 h2
  have hx19r : (21026238750220828359/512000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (4207235246357727227/102400000000000000) := imul_nn (21026238750220828359/512000000000000000) (4207235246357727227/102400000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1765647/524288) (1775857/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6917/2048) (5105/524288) (by norm_num) hx19
  have hc19r : (-974591597/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1939990081/2000000000) := cos_encl2 _ (6917/2048) (isub (-974591597/1000000000) (-1939990081/2000000000) (imul_py (-194463273/200000000) (-388908109/400000000) pt120.1 hd19.1 (by norm_num)) (imul_nx (-71101/31250000) (71101/31250000) pt120.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1215678923/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2241897897/10000000000) := sin_encl2 _ (6917/2048) (iadd (-1215678923/5000000000) (-2241897897/10000000000) (imul_py (-2336683257/10000000000) (-1168286243/5000000000) pt120.2 hd19.1 (by norm_num)) (imul_nx (-94674589/10000000000) (94674589/10000000000) pt120.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-974591597/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1939990081/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1215678923/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2241897897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1669419/8000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2053177337/10000000000) := imul_px (-1669419/8000000) (-2053177337/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-520596909/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-474539947/10000000000) := imul_px (-520596909/10000000000) (-474539947/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-823826681/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-864400641/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1669081519/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1045499657/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (864111/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1748567/8388608) := rpow_mid 20 (by norm_num) rp124 rp125 h1 h2
  have hx20r : (21392524165442322909/512000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (34244215619005913297/819200000000000000) := imul_nn (21392524165442322909/512000000000000000) (34244215619005913297/819200000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4281501/1048576) (4302691/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8383/2048) (10595/1048576) (by norm_num) hx20
  have hc20r : (-588553331/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5720663177/10000000000) := cos_encl2 _ (8383/2048) (isub (-588553331/1000000000) (-5720663177/10000000000) (imul_py (-1450811591/2500000000) (-5802950123/10000000000) pt123.1 hd20.1 (by norm_num)) (imul_nx (-41143473/5000000000) (41143473/5000000000) pt123.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8202489427/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4042399809/5000000000) := sin_encl2 _ (8383/2048) (iadd (-8202489427/10000000000) (-4042399809/5000000000) (imul_py (-254495387/312500000) (-8143436661/10000000000) pt123.2 hd20.1 (by norm_num)) (imul_nx (-58637043/10000000000) (58637043/10000000000) pt123.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-588553331/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5720663177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8202489427/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4042399809/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1226812521/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-235714339/2000000000) := imul_px (-1226812521/10000000000) (-235714339/2000000000) hp20 hc20 (by norm_num)
  have hi20 : (-341954287/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1665631361/10000000000) := imul_px (-341954287/2000000000) (-1665631361/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2874465883/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-127685771/625000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1628391603/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2516367267/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3368647/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3408953/16777216) := rpow_mid 21 (by norm_num) rp127 rp128 h1 h2
  have hx21r : (21740934727776236821/512000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (217512099910166887/5120000000000000) := imul_nn (21740934727776236821/512000000000000000) (217512099910166887/5120000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2497523/524288) (2508301/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (9777/2048) (5389/524288) (by norm_num) hx21
  have hc21r : (256177377/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (71757217/1000000000) := cos_encl2 _ (9777/2048) (isub (256177377/5000000000) (71757217/1000000000) (imul_nn (307473609/5000000000) (307489853/5000000000) pt126.1 hd21.1 (by norm_num)) (imul_nx (-6412029/625000000) (6412029/625000000) pt126.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9987393279/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9974223631/10000000000) := sin_encl2 _ (9777/2048) (iadd (-9987393279/10000000000) (-9974223631/10000000000) (imul_py (-1996214417/2000000000) (-399221793/400000000) pt126.2 hd21.1 (by norm_num)) (imul_px (-3160597/5000000000) (3160597/5000000000) pt126.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (256177377/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (71757217/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9987393279/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9974223631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (102874177/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (145803083/10000000000) := imul_nn (102874177/10000000000) (145803083/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1014666387/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1001347259/5000000000) := imul_px (-1014666387/5000000000) (-1001347259/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1385795853/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1897169253/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-400941171/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (513672749/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (821753/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3326947/16777216) := rpow_mid 22 (by norm_num) rp130 rp131 h1 h2
  have hx22r : (22073134159425000593/512000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (35333706284349163803/819200000000000000) := imul_nn (22073134159425000593/512000000000000000) (35333706284349163803/819200000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2837695/524288) (2848577/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5553/1024) (5441/524288) (by norm_num) hx22
  have hc22r : (6442823241/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (264020627/400000000) := cos_encl2 _ (5553/1024) (isub (6442823241/10000000000) (264020627/400000000) (imul_nn (203796683/312500000) (326092253/500000000) pt129.1 hd22.1 (by norm_num)) (imul_nx (-15734123/2000000000) (15734123/2000000000) pt129.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3824142817/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7512511513/10000000000) := sin_encl2 _ (5553/1024) (iadd (-3824142817/5000000000) (-7512511513/10000000000) (imul_py (-7580602683/10000000000) (-236881077/312500000) pt129.2 hd22.1 (by norm_num)) (imul_px (-67682951/10000000000) (67682951/10000000000) pt129.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6442823241/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (264020627/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3824142817/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7512511513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (315571387/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1308892121/10000000000) := imul_nn (315571387/2500000000) (1308892121/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1516666469/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-73593007/500000000) := imul_px (-1516666469/10000000000) (-73593007/500000000) hp22 hs22 (by norm_num)
  have hS22 : (-754653079/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-147069283/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-47940191/250000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-958187391/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (401357/2097152) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1625215/8388608) := rpow_mid 23 (by norm_num) rp133 rp134 h1 h2
  have hx23r : (11195282097971659523/256000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (35841834382296367257/819200000000000000) := imul_nn (11195282097971659523/256000000000000000) (35841834382296367257/819200000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6325487/1048576) (6347537/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (1547/256) (11025/1048576) (by norm_num) hx23
  have hc23r : (4843656547/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4868939773/5000000000) := cos_encl2 _ (1547/256) (isub (4843656547/5000000000) (4868939773/5000000000) (imul_nn (9712327881/10000000000) (9712864759/10000000000) pt132.1 hd23.1 (by norm_num)) (imul_nx (-25014787/10000000000) (25014787/10000000000) pt132.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-248125329/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18214997/80000000) := sin_encl2 _ (1547/256) (iadd (-248125329/1000000000) (-18214997/80000000) (imul_py (-2379129711/10000000000) (-594749551/2500000000) pt132.2 hd23.1 (by norm_num)) (imul_px (-102123579/10000000000) (102123579/10000000000) pt132.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4843656547/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4868939773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-248125329/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-18214997/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1853976689/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1886623849/10000000000) := imul_nn (1853976689/10000000000) (1886623849/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-480719813/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-435752663/10000000000) := imul_px (-480719813/10000000000) (-435752663/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (344670531/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1298346717/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2398327453/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-696970027/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (784899/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (794705/4194304) := rpow_mid 24 (by norm_num) rp136 rp137 h1 h2
  have hx24r : (22694482402507934141/512000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (36328333334717624333/819200000000000000) := imul_nn (22694482402507934141/512000000000000000) (36328333334717624333/819200000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (359513/1048576) (381863/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (181/512) (11175/1048576) (by norm_num) hx24
  have hc24r : (1168023239/1250000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1883701903/2000000000) := cos_encl2 _ (181/512) (isub (1168023239/1250000000) (1883701903/2000000000) (imul_nn (4690540663/5000000000) (9381614101/10000000000) pt135.1 hd24.1 (by norm_num)) (imul_px (-18447707/5000000000) (18447707/5000000000) pt135.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (168090113/500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1780982207/5000000000) := sin_encl2 _ (181/512) (iadd (168090113/500000000) (1780982207/5000000000) (imul_nn (692357007/2000000000) (3461981639/10000000000) pt135.2 hd24.1 (by norm_num)) (imul_px (-3999311/400000000) (3999311/400000000) pt135.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1168023239/1250000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1883701903/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (168090113/500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1780982207/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (874309799/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (35690959/200000000) := imul_nn (874309799/5000000000) (35690959/200000000) hp24 hc24 (by norm_num)
  have hi24 : (629109199/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (337447039/5000000000) := imul_nn (629109199/10000000000) (337447039/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (2093290129/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3082894667/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-884609127/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-89880747/1250000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (768183/4194304) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (48619/262144) := rpow_mid 25 (by norm_num) rp139 rp140 h1 h2
  have hx25r : (2873249033172134387/64000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (36794969554078670669/819200000000000000) := imul_nn (2873249033172134387/64000000000000000) (36794969554078670669/819200000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (956525/1048576) (978835/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (945/1024) (11155/1048576) (by norm_num) hx25
  have hc25r : (2975163471/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (612031131/1000000000) := cos_encl2 _ (945/1024) (isub (2975163471/5000000000) (612031131/1000000000) (imul_nn (6035148363/10000000000) (6035489889/10000000000) pt138.1 hd25.1 (by norm_num)) (imul_px (-84821421/10000000000) (84821421/10000000000) pt138.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (3954300511/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8037466143/10000000000) := sin_encl2 _ (945/1024) (iadd (3954300511/5000000000) (8037466143/10000000000) (imul_nn (3986403997/5000000000) (7973259171/10000000000) pt138.2 hd25.1 (by norm_num)) (imul_px (-16051743/2500000000) (16051743/2500000000) pt138.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (2975163471/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (612031131/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (3954300511/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8037466143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (54489851/500000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (283778587/2500000000) := imul_nn (54489851/500000000) (283778587/2500000000) hp25 hc25 (by norm_num)
  have hi25 : (724226577/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (186335357/1250000000) := imul_nn (724226577/5000000000) (186335357/1250000000) hp25 hs25 (by norm_num)
  have hS25 : (3183087149/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (843601803/2000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-3207651/100000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (9645461/125000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (376229/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3048387/16777216) := rpow_mid 26 (by norm_num) rp142 rp143 h1 h2
  have hx26r : (23266067378004654717/512000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (37243301526133837211/819200000000000000) := imul_nn (23266067378004654717/512000000000000000) (37243301526133837211/819200000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1530119/1048576) (1553145/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3011/2048) (11513/1048576) (by norm_num) hx26
  have hc26r : (178963529/2000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (222672277/2000000000) := cos_encl2 _ (3011/2048) (isub (178963529/2000000000) (222672277/2000000000) (imul_nn (251014813/2500000000) (502059889/5000000000) pt141.1 hd26.1 (by norm_num)) (imul_px (-109241607/10000000000) (109241607/10000000000) pt141.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9937834851/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1245060543/1250000000) := sin_encl2 _ (3011/2048) (iadd (9937834851/10000000000) (1245060543/1250000000) (imul_nn (4974429869/5000000000) (9949459457/10000000000) pt141.2 hd26.1 (by norm_num)) (imul_px (-11024887/10000000000) (11024887/10000000000) pt141.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (178963529/2000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (222672277/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9937834851/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (1245060543/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (10033141/625000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (50573891/2500000000) := imul_nn (10033141/625000000) (50573891/2500000000) hp26 hc26 (by norm_num)
  have hi26 : (891423623/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1809800327/10000000000) := imul_nn (891423623/5000000000) (1809800327/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (668723481/2000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4420304579/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (731041073/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2581437207/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1475261/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (1494379/8388608) := rpow_mid 27 (by norm_num) rp145 rp146 h1 h2
  have hx27r : (2941946382516270643/64000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (37674711215305772699/819200000000000000) := imul_nn (2941946382516270643/64000000000000000) (37674711215305772699/819200000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2082063/1048576) (2105073/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (4089/2048) (11505/1048576) (by norm_num) hx27
  have hc27r : (-211514421/500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4030192193/10000000000) := cos_encl2 _ (4089/2048) (isub (-211514421/500000000) (-4030192193/10000000000) (imul_py (-516295577/1250000000) (-4130115997/10000000000) pt144.1 hd27.1 (by norm_num)) (imul_px (-24980951/2500000000) (24980951/2500000000) pt144.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (1812255651/2000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1144057919/1250000000) := sin_encl2 _ (4089/2048) (iadd (1812255651/2000000000) (1144057919/1250000000) (imul_nn (9106596711/10000000000) (142299139/156250000) pt144.2 hd27.1 (by norm_num)) (imul_nx (-5664807/1250000000) (5664807/1250000000) pt144.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-211514421/500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-4030192193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (1812255651/2000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (1144057919/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-23549997/312500000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-708769007/10000000000) := imul_px (-23549997/312500000) (-708769007/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (159356003/1000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1630455141/10000000000) := imul_nn (159356003/1000000000) (1630455141/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (2590017501/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (927883893/2500000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (47744409/156250000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (1052973087/2500000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2894475/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1466201/8388608) := rpow_mid 28 (by norm_num) rp148 rp149 h1 h2
  have hx28r : (11897636203577188189/256000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4761303719477880603/102400000000000000) := imul_nn (11897636203577188189/256000000000000000) (4761303719477880603/102400000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (2613931/1048576) (2637141/1048576) hx28r (by norm_num)
  have hd28 := dtrig _ (641/256) (11605/1048576) (by norm_num) hx28
  have hc28r : (-8100641187/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7968372319/10000000000) := cos_encl2 _ (641/256) (isub (-8100641187/10000000000) (-7968372319/10000000000) (imul_py (-1004344099/1250000000) (-4017130357/5000000000) pt147.1 hd28.1 (by norm_num)) (imul_px (-13177679/2000000000) (13177679/2000000000) pt147.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (2932046417/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (755288117/1250000000) := sin_encl2 _ (641/256) (iadd (2932046417/5000000000) (755288117/1250000000) (imul_nn (5953016581/10000000000) (5953381189/10000000000) pt147.2 hd28.1 (by norm_num)) (imul_nx (-88923747/10000000000) (88923747/10000000000) pt147.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-8100641187/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7968372319/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (2932046417/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (755288117/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-283173757/2000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-687368347/5000000000) := imul_px (-283173757/2000000000) (-687368347/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (126462207/1250000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (1056102937/10000000000) := imul_nn (126462207/1250000000) (1056102937/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (293537179/2500000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (1168399439/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (508417479/1250000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (1053599057/2000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2841405/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (2879031/16777216) := rpow_mid 29 (by norm_num) rp151 rp152 h1 h2
  have hx29r : (3005732440240831931/64000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (307932469060685469/6553600000000000) := imul_nn (3005732440240831931/64000000000000000) (307932469060685469/6553600000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (390837/131072) (393803/131072) hx29r (by norm_num)
  have hd29 := dtrig _ (3065/1024) (1483/131072) (by norm_num) hx29
  have hc29r : (-2476694763/2500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9872681617/10000000000) := cos_encl2 _ (3065/1024) (isub (-2476694763/2500000000) (-9872681617/10000000000) (imul_py (-1978009371/2000000000) (-4944706907/5000000000) pt150.1 hd29.1 (by norm_num)) (imul_px (-16732197/10000000000) (16732197/10000000000) pt150.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (1366847323/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (795370859/5000000000) := sin_encl2 _ (3065/1024) (iadd (1366847323/10000000000) (795370859/5000000000) (imul_nn (1478747191/10000000000) (29576837/200000000) pt150.2 hd29.1 (by norm_num)) (imul_nx (-27974967/2500000000) (27974967/2500000000) pt150.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-2476694763/2500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9872681617/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (1366847323/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (795370859/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-1700039149/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-418011649/2500000000) := imul_px (-1700039149/10000000000) (-418011649/2500000000) hp29 hc29 (by norm_num)
  have hi29 : (231490541/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (136488519/5000000000) := imul_nn (231490541/10000000000) (136488519/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-525890433/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (332376141/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (4298830373/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (5540972323/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (-31679601/1000000000) (12530983/500000000) hM hS29 (by norm_num)
  have e2 := imul_nn (59956929089/10000000000) (38658968887/5000000000) hT hI29 (by norm_num)
  have e3 := icmul (-49301135321/10000000000) (-12122337821/2500000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (5169498879/5000000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (581584123/200000000) := iadd (5169498879/5000000000) (581584123/200000000) (iadd (59640133079/10000000000) (38784278717/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3669100061/5000000000) (2318964641/2500000000) hT hS29 (by norm_num)
  have f2 := imul_py (-2640619623/10000000000) (-2031869043/10000000000) hM hI29 (by norm_num)
  have f3 := icmul (6713225689/10000000000) (3958167051/5000000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (-13222665181/10000000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (2601626249/5000000000) := isub (-13222665181/10000000000) (2601626249/5000000000) (isub (-5306331079/10000000000) (11916478187/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (67/128) ≤ σ ∧ σ ≤ (135/256) := ⟨h1, h2⟩
  have h2s : (3/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (790303273/10000000000) (810174907/10000000000) hM hr29 (by norm_num)
  have u2 := imul_nn (645732013/2000000000) (952270667/2500000000) hT hi29 (by norm_num)
  have hY := iadd (2009481669/5000000000) (184770303/400000000) u1 u2 (by norm_num)
  have v1 := imul_px (-23722103897/10000000000) (-23320478011/10000000000) hT hr29 (by norm_num)
  have v2 := imul_py (-6504531/500000000) (-109415451/10000000000) hM hi29 (by norm_num)
  have hYI := isub (-11806344223/5000000000) (-23190387391/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2513122559/10000000000) (-1237030029/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-97480724603/500000000) (-1947736244201/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6537780761/10000000000) (3815507889/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (162835287851/5000000000) (82860524049/2500000000) hw hr29 (by norm_num)
  have g2 := imul_nn (1891793/125000000) (208309209/10000000000) hwi hi29 (by norm_num)
  have hZ := iadd (162910959571/5000000000) (66330081081/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1297302557/10000000000) (-546573703/5000000000) hwi hr29 (by norm_num)
  have g4 := imul_py (-53219998929/10000000000) (-45088251689/10000000000) hw hi29 (by norm_num)
  have hZI := isub (10947737283/2500000000) (52126851523/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2241409713/2500000000) ≤ PRe2 29 σ t ∧ PRe2 29 σ t ≤ (3502842861/1250000000) := PRe2_encl 29 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-750817713/5000000000) ≤ PIm2 29 σ t ∧ PIm2 29 σ t ≤ (686375461/400000000) := PIm2_encl 29 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2241409713/2500000000)^2 ≤ PRe2 29 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 29 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 29 σ t (67/128) (135/256) (57155/4096) (2879031/16777216) (2241409713/2500000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (135/256) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (57155/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (57155/4096) := ⟨h3, h4⟩
  have hM : (-121/256) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11640555/16777216) := rpow_mid 2 (by norm_num) rp153 rp154 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3961682710495446727/409600000000000000) := imul_nn (2474882008185959487/256000000000000000) (3961682710495446727/409600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1774359/524288) (1776873/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (867/256) (1257/524288) (by norm_num) hx2
  have hc2r : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9695221123/10000000000) := cos_encl2 _ (867/256) (isub (-970688563/1000000000) (-9695221123/10000000000) (imul_py (-4850533659/5000000000) (-1940207887/2000000000) pt69.1 hd2.1 (by norm_num)) (imul_nx (-727289/1250000000) (727289/1250000000) pt69.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240352089/1000000000) := sin_encl2 _ (867/256) (iadd (-306255651/1250000000) (-240352089/1000000000) (imul_py (-2426786537/10000000000) (-2426779561/10000000000) pt69.2 hd2.1 (by norm_num)) (imul_nx (-23258671/10000000000) (23258671/10000000000) pt69.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9695221123/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-240352089/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6734939579/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6708654711/10000000000) := imul_px (-6734939579/10000000000) (-6708654711/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-849958837/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-415781949/2500000000) := imul_px (-849958837/5000000000) (-415781949/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3265060421/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3291345289/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-849958837/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-415781949/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9399681/16777216) := rpow_mid 3 (by norm_num) rp155 rp156 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12558237071775327569/819200000000000000) := imul_nn (3922595176686159049/256000000000000000) (12558237071775327569/819200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (361237/131072) (362219/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (1413/512) (491/131072) (by norm_num) hx3
  have hc3r : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9265830587/10000000000) := cos_encl2 _ (1413/512) (isub (-74350499/80000000) (-9265830587/10000000000) (imul_py (-9279854037/10000000000) (-371191557/400000000) pt72.1 hd3.1 (by norm_num)) (imul_px (-6979169/5000000000) (6979169/5000000000) pt72.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (37609281/100000000) := sin_encl2 _ (1413/512) (iadd (92284417/250000000) (37609281/100000000) (imul_nn (3726139317/10000000000) (3726165463/10000000000) pt72.2 hd3.1 (by norm_num)) (imul_nx (-34762637/10000000000) (34762637/10000000000) pt72.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9265830587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (37609281/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-520699451/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5169083903/10000000000) := imul_px (-520699451/1000000000) (-5169083903/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1029645189/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (421423011/2000000000) := imul_nn (1029645189/5000000000) (421423011/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1941934089/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-938869307/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (11230397/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (443987259/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8076579/16777216) := rpow_mid 4 (by norm_num) rp157 rp158 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (792336542098581809/40960000000000000) := imul_nn (4949764016375239539/256000000000000000) (792336542098581809/40960000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (509039/1048576) (519057/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (251/512) (5009/1048576) (by norm_num) hx4
  have hc4r : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8844716779/10000000000) := cos_encl2 _ (251/512) (isub (8799633191/10000000000) (8844716779/10000000000) (imul_nn (1764424931/2000000000) (1764445063/2000000000) pt75.1 hd4.1 (by norm_num)) (imul_px (-2811433/1250000000) (2811433/1250000000) pt75.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1187617523/2500000000) := sin_encl2 _ (251/512) (iadd (1166532407/2500000000) (1187617523/2500000000) (imul_nn (4708272999/10000000000) (4708326721/10000000000) pt75.2 hd4.1 (by norm_num)) (imul_px (-42143371/10000000000) (42143371/10000000000) pt75.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8844716779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1187617523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4213277473/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4257861007/10000000000) := imul_nn (4213277473/10000000000) (4257861007/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2234149813/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2286884009/10000000000) := imul_nn (2234149813/10000000000) (2286884009/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (283917923/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2380122393/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2593522517/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (682717817/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7179969/16777216) := rpow_mid 5 (by norm_num) rp159 rp160 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1839748477704437069/81920000000000000) := imul_nn (11492996132685245547/512000000000000000) (1839748477704437069/81920000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3772461/1048576) (3783635/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7379/2048) (5587/1048576) (by norm_num) hx5
  have hc5r : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8930296553/10000000000) := cos_encl2 _ (7379/2048) (isub (-561116831/625000000) (-8930296553/10000000000) (imul_py (-2238536619/2500000000) (-8954019373/10000000000) pt78.1 hd5.1 (by norm_num)) (imul_nx (-1186141/500000000) (1186141/500000000) pt78.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404559583/10000000000) := sin_encl2 _ (7379/2048) (iadd (-1125010341/2500000000) (-4404559583/10000000000) (imul_py (-2226166037/5000000000) (-4452268873/10000000000) pt78.2 hd5.1 (by norm_num)) (imul_nx (-4770929/1000000000) (4770929/1000000000) pt78.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8930296553/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4404559583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3842164471/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-474731343/1250000000) := imul_px (-3842164471/10000000000) (-474731343/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-96291773/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1873158387/10000000000) := imul_px (-96291773/500000000) (-1873158387/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1570821087/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1417728351/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (667687057/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (857712881/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6521791/16777216) := rpow_mid 6 (by norm_num) rp161 rp162 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4096320498551214059/163840000000000000) := imul_nn (12794954369750871061/512000000000000000) (4096320498551214059/163840000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (100607/16384) (100801/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (3147/512) (97/16384) (by norm_num) hx6
  have hc6r : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9914777763/10000000000) := cos_encl2 _ (3147/512) (isub (4949233997/5000000000) (9914777763/10000000000) (imul_nn (9906536067/10000000000) (990670969/1000000000) pt81.1 hd6.1 (by norm_num)) (imul_nx (-8068073/10000000000) (8068073/10000000000) pt81.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-260816009/2000000000) := sin_encl2 _ (3147/512) (iadd (-568563/4000000) (-260816009/2000000000) (imul_py (-272551143/2000000000) (-136273183/1000000000) pt81.2 hd6.1 (by norm_num)) (imul_px (-11730357/2000000000) (11730357/2000000000) pt81.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9914777763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-260816009/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1910490941/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3854162001/10000000000) := imul_nn (1910490941/5000000000) (3854162001/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-17266949/312500000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-12584943/250000000) := imul_px (-17266949/312500000) (-12584943/250000000) hp6 hs6 (by norm_num)
  have hS6 : (450032159/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (48728673/200000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (115144689/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (354315161/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (93947/262144) := rpow_mid 7 (by norm_num) rp163 rp164 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (5560924728465366981/204800000000000000) := imul_nn (13895744374397320439/512000000000000000) (5560924728465366981/204800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2104625/1048576) (2118351/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1031/512) (6863/1048576) (by norm_num) hx7
  have hc7r : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2113082797/5000000000) := cos_encl2 _ (1031/512) (isub (-543066221/1250000000) (-2113082797/5000000000) (imul_py (-535674197/1250000000) (-2142650893/5000000000) pt84.1 hd7.1 (by norm_num)) (imul_px (-924003/156250000) (924003/156250000) pt84.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9063279337/10000000000) := sin_encl2 _ (1031/512) (iadd (4503494717/5000000000) (9063279337/10000000000) (imul_nn (4517518811/5000000000) (9035231149/10000000000) pt84.2 hd7.1 (by norm_num)) (imul_nx (-7012047/2500000000) (7012047/2500000000) pt84.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2113082797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9063279337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-194623727/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-187887539/1250000000) := imul_px (-194623727/1250000000) (-187887539/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (3203473297/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (649618457/2000000000) := imul_nn (3203473297/10000000000) (649618457/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (693170979/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (466666669/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1659308993/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1801203723/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2801891/8388608) := rpow_mid 8 (by norm_num) rp165 rp166 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (23770096262952390337/819200000000000000) := imul_nn (14849292049129032041/512000000000000000) (23770096262952390337/819200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1014349/262144) (1018035/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7939/2048) (1843/262144) (by norm_num) hx8
  have hc8r : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1474368463/2000000000) := cos_encl2 _ (7939/2048) (isub (-7466303427/10000000000) (-1474368463/2000000000) (imul_py (-148383291/200000000) (-927372649/1250000000) pt87.1 hd8.1 (by norm_num)) (imul_nx (-47138877/10000000000) (47138877/10000000000) pt87.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3326298661/5000000000) := sin_encl2 _ (7939/2048) (iadd (-675708371/1000000000) (-3326298661/5000000000) (imul_py (-6704923369/10000000000) (-6704757663/10000000000) pt87.2 hd8.1 (by norm_num)) (imul_nx (-52160341/10000000000) (52160341/10000000000) pt87.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1474368463/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3326298661/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1246915363/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-76323683/312500000) := imul_px (-1246915363/5000000000) (-76323683/312500000) hp8 hc8 (by norm_num)
  have hi8 : (-225694323/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1102032751/5000000000) := imul_px (-225694323/1000000000) (-1102032751/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1800659747/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-754512259/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (265418689/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (174792743/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1316577/4194304) := rpow_mid 9 (by norm_num) rp167 rp168 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (25116474143540515841/819200000000000000) := imul_nn (3922595176687815761/128000000000000000) (25116474143540515841/819200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5780307/1048576) (5796013/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11305/2048) (7853/1048576) (by norm_num) hx9
  have hc9r : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3639140221/5000000000) := cos_encl2 _ (11305/2048) (isub (7174545121/10000000000) (3639140221/5000000000) (imul_nn (144526229/200000000) (7226514113/10000000000) pt90.1 hd9.1 (by norm_num)) (imul_nx (-51766329/10000000000) (51766329/10000000000) pt90.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857811887/10000000000) := sin_encl2 _ (11305/2048) (iadd (-6966247417/10000000000) (-6857811887/10000000000) (imul_py (-276485063/400000000) (-6911932729/10000000000) pt90.2 hd9.1 (by norm_num)) (imul_px (-27060421/5000000000) (27060421/5000000000) pt90.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3639140221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6857811887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (8931261/40000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1142313079/5000000000) := imul_nn (8931261/40000000) (1142313079/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2186680109/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1067121797/5000000000) := imul_px (-2186680109/10000000000) (-1067121797/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (432155503/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (19390041/250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1125005353/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-14718033/200000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2490843/8388608) := rpow_mid 10 (by norm_num) rp169 rp170 h1 h2
  have hx10r : (1644276014906379851/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13160425099012568139/409600000000000000) := imul_nn (1644276014906379851/51200000000000000) (13160425099012568139/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (366391/524288) (374473/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1447/2048) (4041/524288) (by norm_num) hx10
  have hc10r : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3828072921/5000000000) := cos_encl2 _ (1447/2048) (isub (3777921611/5000000000) (3828072921/5000000000) (imul_nn (7605881567/10000000000) (7606107497/10000000000) pt93.1 hd10.1 (by norm_num)) (imul_px (-10007669/2000000000) (10007669/2000000000) pt93.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (818838351/1250000000) := sin_encl2 _ (1447/2048) (iadd (6433264363/10000000000) (818838351/1250000000) (imul_nn (3245944583/5000000000) (1298416401/2000000000) pt93.2 hd10.1 (by norm_num)) (imul_px (-58624803/10000000000) (58624803/10000000000) pt93.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3828072921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (818838351/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2223477191/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1136675911/5000000000) := imul_nn (2223477191/10000000000) (1136675911/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1893133057/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (972556007/5000000000) := imul_nn (1893133057/10000000000) (972556007/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1327816347/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1524476731/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (96015963/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (302302591/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4737489/16777216) := rpow_mid 11 (by norm_num) rp171 rp172 h1 h2
  have hx11r : (8561685071523238097/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (27410340863368375353/819200000000000000) := imul_nn (8561685071523238097/256000000000000000) (27410340863368375353/819200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2126671/1048576) (2143409/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2085/1024) (8369/1048576) (by norm_num) hx11
  have hc11r : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4415765883/10000000000) := cos_encl2 _ (2085/1024) (isub (-113964047/250000000) (-4415765883/10000000000) (imul_py (-4487235343/10000000000) (-224354621/500000000) pt96.1 hd11.1 (by norm_num)) (imul_px (-71326537/10000000000) (71326537/10000000000) pt96.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4486260123/5000000000) := sin_encl2 _ (2085/1024) (iadd (8900607657/10000000000) (4486260123/5000000000) (imul_nn (8936421631/10000000000) (279272071/312500000) pt96.2 hd11.1 (by norm_num)) (imul_nx (-17906987/5000000000) (17906987/5000000000) pt96.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4415765883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4486260123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1287230061/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1235281507/10000000000) := imul_px (-1287230061/10000000000) (-1235281507/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2489886541/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2533627509/10000000000) := imul_nn (2489886541/10000000000) (2533627509/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1368402633/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (362734391/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (651602849/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3742837873/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2262511/8388608) := rpow_mid 12 (by norm_num) rp173 rp174 h1 h2
  have hx12r : (17744718386129416883/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (28404967913736835883/819200000000000000) := imul_nn (17744718386129416883/512000000000000000) (28404967913736835883/819200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3399193/1048576) (3416551/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (13/4) (8679/1048576) (by norm_num) hx12
  have hc12r : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4966000493/5000000000) := cos_encl2 _ (13/4) (isub (-9950252007/10000000000) (-4966000493/5000000000) (imul_py (-9941296761/10000000000) (-1242619529/1250000000) pt99.1 hd12.1 (by norm_num)) (imul_nx (-4477623/5000000000) (4477623/5000000000) pt99.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249907693/2500000000) := sin_encl2 _ (13/4) (iadd (-1164234857/10000000000) (-249907693/2500000000) (imul_py (-540975673/5000000000) (-1081914283/10000000000) pt99.2 hd12.1 (by norm_num)) (imul_nx (-82283511/10000000000) (82283511/10000000000) pt99.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4966000493/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-249907693/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2683705643/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2652903533/10000000000) := imul_px (-2683705643/10000000000) (-2652903533/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-62801699/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-267008029/10000000000) := imul_px (-62801699/2000000000) (-267008029/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-131530301/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-419615789/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (11776023/40000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (868957461/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4337995/16777216) := rpow_mid 13 (by norm_num) rp175 rp176 h1 h2
  have hx13r : (18316303361626137459/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2931993610515303733/81920000000000000) := imul_nn (18316303361626137459/512000000000000000) (2931993610515303733/81920000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4569799/1048576) (4587833/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8943/2048) (9017/1048576) (by norm_num) hx13
  have hc13r : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-826856553/2500000000) := cos_encl2 _ (8943/2048) (isub (-433670349/1250000000) (-826856553/2500000000) (imul_py (-677691429/2000000000) (-3388331859/10000000000) pt102.1 hd13.1 (by norm_num)) (imul_nx (-80905647/10000000000) (80905647/10000000000) pt102.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9378933373/10000000000) := sin_encl2 _ (8943/2048) (iadd (-4718778917/5000000000) (-9378933373/10000000000) (imul_py (-9408419537/10000000000) (-940807167/1000000000) pt102.2 hd13.1 (by norm_num)) (imul_nx (-29138297/10000000000) (29138297/10000000000) pt102.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-826856553/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9378933373/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-44852729/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-84665709/1000000000) := imul_px (-44852729/500000000) (-84665709/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-76256839/312500000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1200441057/5000000000) := imul_px (-76256839/312500000) (-1200441057/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-221235759/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-421472167/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (251893451/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (107494773/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4171735/16777216) := rpow_mid 14 (by norm_num) rp177 rp178 h1 h2
  have hx14r : (235568854884698239/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3770883041855279189/102400000000000000) := imul_nn (235568854884698239/6400000000000000) (3770883041855279189/102400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5653577/1048576) (5671863/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2765/512) (9143/1048576) (by norm_num) hx14
  have hc14r : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6417306033/10000000000) := cos_encl2 _ (2765/512) (isub (125646927/200000000) (6417306033/10000000000) (imul_nn (793713187/1250000000) (6349946887/10000000000) pt105.1 hd14.1 (by norm_num)) (imul_nx (-33679573/5000000000) (33679573/5000000000) pt105.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383475167/500000000) := sin_encl2 _ (2765/512) (iadd (-7780533027/10000000000) (-383475167/500000000) (imul_py (-3862582509/5000000000) (-7724871349/10000000000) pt105.2 hd14.1 (by norm_num)) (imul_px (-55368009/10000000000) (55368009/10000000000) pt105.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6417306033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-383475167/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (30922249/200000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (797846919/5000000000) := imul_nn (30922249/200000000) (797846919/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-7738667/40000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1887497751/10000000000) := imul_px (-7738667/40000000) (-1887497751/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-33312257/500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-9019483/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-178859981/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-812550021/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4022683/16777216) := rpow_mid 15 (by norm_num) rp179 rp180 h1 h2
  have hx15r : (19338186486064176211/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (120920788471912429/3200000000000000) := imul_nn (19338186486064176211/512000000000000000) (120920788471912429/3200000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (73963/1048576) (92949/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (163/2048) (9493/1048576) (by norm_num) hx15
  have hc15r : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246942731/1250000000) := cos_encl2 _ (163/2048) (isub (9960737643/10000000000) (1246942731/1250000000) (imul_nn (9967935491/10000000000) (1246043/1250000) pt108.1 hd15.1 (by norm_num)) (imul_px (-899731/1250000000) (899731/1250000000) pt108.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (885304143/10000000000) := sin_encl2 _ (163/2048) (iadd (176195033/2500000000) (885304143/10000000000) (imul_nn (397512923/5000000000) (795058429/10000000000) pt108.2 hd15.1 (by norm_num)) (imul_px (-45122857/5000000000) (45122857/5000000000) pt108.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1246942731/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (885304143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1181578997/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (74745049/312500000) := imul_nn (1181578997/5000000000) (74745049/312500000) hp15 hc15 (by norm_num)
  have hi15 : (6688287/400000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (106134949/5000000000) := imul_nn (6688287/400000000) (106134949/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (848456427/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1150823369/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1263672673/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-600280123/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3888079/16777216) := rpow_mid 16 (by norm_num) rp181 rp182 h1 h2
  have hx16r : (9899528032753785361/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (7923365420983291839/204800000000000000) := imul_nn (9899528032753785361/256000000000000000) (7923365420983291839/204800000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (127239/131072) (129657/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (2007/2048) (1209/131072) (by norm_num) hx16
  have hc16r : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5646991233/10000000000) := cos_encl2 _ (2007/2048) (isub (2746773573/5000000000) (5646991233/10000000000) (imul_nn (1114030141/2000000000) (2785193837/5000000000) pt111.1 hd16.1 (by norm_num)) (imul_px (-76603559/10000000000) (76603559/10000000000) pt111.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8356245821/10000000000) := sin_encl2 _ (2007/2048) (iadd (515820669/625000000) (8356245821/10000000000) (imul_nn (1660902323/2000000000) (830486491/1000000000) pt111.2 hd16.1 (by norm_num)) (imul_px (-51380911/10000000000) (51380911/10000000000) pt111.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5646991233/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8356245821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1259400343/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1308676483/10000000000) := imul_nn (1259400343/10000000000) (1308676483/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (946018607/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (484134911/2500000000) := imul_nn (946018607/5000000000) (484134911/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (2956313197/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3610323221/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (628364541/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1336259521/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3765743/16777216) := rpow_mid 17 (by norm_num) rp183 rp184 h1 h2
  have hx17r : (5057994122474681479/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (32386461735916835841/819200000000000000) := imul_nn (5057994122474681479/128000000000000000) (32386461735916835841/819200000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (238055/131072) (240537/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3739/2048) (1241/131072) (by norm_num) hx17
  have hc17r : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1214814183/5000000000) := cos_encl2 _ (3739/2048) (isub (-2612985009/10000000000) (-1214814183/5000000000) (imul_py (-504272639/2000000000) (-126062509/500000000) pt114.1 hd17.1 (by norm_num)) (imul_px (-45810907/5000000000) (45810907/5000000000) pt114.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (388031589/400000000) := sin_encl2 _ (3739/2048) (iadd (2413152763/2500000000) (388031589/400000000) (imul_nn (9676483517/10000000000) (483845863/500000000) pt114.2 hd17.1 (by norm_num)) (imul_nx (-4774493/2000000000) (4774493/2000000000) pt114.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1214814183/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (388031589/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-586499573/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-107868231/2000000000) := imul_px (-586499573/10000000000) (-107868231/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (214273527/1000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (435479653/2000000000) := imul_nn (214273527/1000000000) (435479653/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (296226703/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1535491033/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2771099811/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1756828893/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3653929/16777216) := rpow_mid 18 (by norm_num) rp185 rp186 h1 h2
  have hx18r : (2580018090391224323/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1651991978226064643/40960000000000000) := imul_nn (2580018090391224323/64000000000000000) (1651991978226064643/40960000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2740309/1048576) (2760619/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1343/512) (10155/1048576) (by norm_num) hx18
  have hc18r : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-172740053/200000000) := cos_encl2 _ (1343/512) (isub (-1746681351/2000000000) (-172740053/200000000) (imul_py (-2171352089/2500000000) (-8685001049/10000000000) pt117.1 hd18.1 (by norm_num)) (imul_px (-47998399/10000000000) (47998399/10000000000) pt117.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5040290499/10000000000) := sin_encl2 _ (1343/512) (iadd (76122333/156250000) (5040290499/10000000000) (imul_nn (2477971847/5000000000) (4956176117/10000000000) pt117.2 hd18.1 (by norm_num)) (imul_nx (-42057191/5000000000) (42057191/5000000000) pt117.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-172740053/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (5040290499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-951029307/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-929970607/5000000000) := imul_px (-951029307/5000000000) (-929970607/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (1049127399/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (219546123/2000000000) := imul_nn (1049127399/10000000000) (219546123/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (46775501/1000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (302760213/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (382022721/1000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4611388401/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3551219/16777216) := rpow_mid 19 (by norm_num) rp187 rp188 h1 h2
  have hx19r : (21026238750220828359/512000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (4207235246357727227/102400000000000000) := imul_nn (21026238750220828359/512000000000000000) (4207235246357727227/102400000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1765647/524288) (1775857/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6917/2048) (5105/524288) (by norm_num) hx19
  have hc19r : (-974591597/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1939990081/2000000000) := cos_encl2 _ (6917/2048) (isub (-974591597/1000000000) (-1939990081/2000000000) (imul_py (-194463273/200000000) (-388908109/400000000) pt120.1 hd19.1 (by norm_num)) (imul_nx (-71101/31250000) (71101/31250000) pt120.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1215678923/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2241897897/10000000000) := sin_encl2 _ (6917/2048) (iadd (-1215678923/5000000000) (-2241897897/10000000000) (imul_py (-2336683257/10000000000) (-1168286243/5000000000) pt120.2 hd19.1 (by norm_num)) (imul_nx (-94674589/10000000000) (94674589/10000000000) pt120.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-974591597/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1939990081/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1215678923/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2241897897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2062909721/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-507424399/2500000000) := imul_px (-2062909721/10000000000) (-507424399/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-257321721/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-469113199/10000000000) := imul_px (-257321721/5000000000) (-469113199/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1595154711/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-102332093/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (413197971/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2071137601/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (427029/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3456449/16777216) := rpow_mid 20 (by norm_num) rp189 rp190 h1 h2
  have hx20r : (21392524165442322909/512000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (34244215619005913297/819200000000000000) := imul_nn (21392524165442322909/512000000000000000) (34244215619005913297/819200000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4281501/1048576) (4302691/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8383/2048) (10595/1048576) (by norm_num) hx20
  have hc20r : (-588553331/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5720663177/10000000000) := cos_encl2 _ (8383/2048) (isub (-588553331/1000000000) (-5720663177/10000000000) (imul_py (-1450811591/2500000000) (-5802950123/10000000000) pt123.1 hd20.1 (by norm_num)) (imul_nx (-41143473/5000000000) (41143473/5000000000) pt123.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8202489427/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4042399809/5000000000) := sin_encl2 _ (8383/2048) (iadd (-8202489427/10000000000) (-4042399809/5000000000) (imul_py (-254495387/312500000) (-8143436661/10000000000) pt123.2 hd20.1 (by norm_num)) (imul_nx (-58637043/10000000000) (58637043/10000000000) pt123.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-588553331/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5720663177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8202489427/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4042399809/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-242508003/2000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-291215071/2500000000) := imul_px (-242508003/2000000000) (-291215071/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-67595211/400000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-51445423/312500000) := imul_px (-67595211/400000000) (-51445423/312500000) hp20 hs20 (by norm_num)
  have hS20 : (-1403847363/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-495879257/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1615703493/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1248010833/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1664411/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (842163/4194304) := rpow_mid 21 (by norm_num) rp191 rp192 h1 h2
  have hx21r : (21740934727776236821/512000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (217512099910166887/5120000000000000) := imul_nn (21740934727776236821/512000000000000000) (217512099910166887/5120000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2497523/524288) (2508301/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (9777/2048) (5389/524288) (by norm_num) hx21
  have hc21r : (256177377/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (71757217/1000000000) := cos_encl2 _ (9777/2048) (isub (256177377/5000000000) (71757217/1000000000) (imul_nn (307473609/5000000000) (307489853/5000000000) pt126.1 hd21.1 (by norm_num)) (imul_nx (-6412029/625000000) (6412029/625000000) pt126.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9987393279/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9974223631/10000000000) := sin_encl2 _ (9777/2048) (iadd (-9987393279/10000000000) (-9974223631/10000000000) (imul_py (-1996214417/2000000000) (-399221793/400000000) pt126.2 hd21.1 (by norm_num)) (imul_px (-3160597/5000000000) (3160597/5000000000) pt126.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (256177377/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (71757217/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9987393279/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9974223631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (101657973/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (144079383/10000000000) := imul_nn (101657973/10000000000) (144079383/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2005341789/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-395803631/2000000000) := imul_px (-2005341789/10000000000) (-395803631/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2706036753/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-367887529/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-48704787/1250000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (517003511/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1623781/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3287017/16777216) := rpow_mid 22 (by norm_num) rp193 rp194 h1 h2
  have hx22r : (22073134159425000593/512000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (35333706284349163803/819200000000000000) := imul_nn (22073134159425000593/512000000000000000) (35333706284349163803/819200000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2837695/524288) (2848577/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5553/1024) (5441/524288) (by norm_num) hx22
  have hc22r : (6442823241/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (264020627/400000000) := cos_encl2 _ (5553/1024) (isub (6442823241/10000000000) (264020627/400000000) (imul_nn (203796683/312500000) (326092253/500000000) pt129.1 hd22.1 (by norm_num)) (imul_nx (-15734123/2000000000) (15734123/2000000000) pt129.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3824142817/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7512511513/10000000000) := sin_encl2 _ (5553/1024) (iadd (-3824142817/5000000000) (-7512511513/10000000000) (imul_py (-7580602683/10000000000) (-236881077/312500000) pt129.2 hd22.1 (by norm_num)) (imul_px (-67682951/10000000000) (67682951/10000000000) pt129.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6442823241/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (264020627/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3824142817/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7512511513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1247135873/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (258636561/2000000000) := imul_nn (1247135873/10000000000) (258636561/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-749231723/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-363548799/2500000000) := imul_px (-749231723/5000000000) (-363548799/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-18236261/125000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-13656371/250000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-944050871/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-187438337/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1585885/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3210861/16777216) := rpow_mid 23 (by norm_num) rp195 rp196 h1 h2
  have hx23r : (11195282097971659523/256000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (35841834382296367257/819200000000000000) := imul_nn (11195282097971659523/256000000000000000) (35841834382296367257/819200000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6325487/1048576) (6347537/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (1547/256) (11025/1048576) (by norm_num) hx23
  have hc23r : (4843656547/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4868939773/5000000000) := cos_encl2 _ (1547/256) (isub (4843656547/5000000000) (4868939773/5000000000) (imul_nn (9712327881/10000000000) (9712864759/10000000000) pt132.1 hd23.1 (by norm_num)) (imul_nx (-25014787/10000000000) (25014787/10000000000) pt132.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-248125329/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18214997/80000000) := sin_encl2 _ (1547/256) (iadd (-248125329/1000000000) (-18214997/80000000) (imul_py (-2379129711/10000000000) (-594749551/2500000000) pt132.2 hd23.1 (by norm_num)) (imul_px (-102123579/10000000000) (102123579/10000000000) pt132.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4843656547/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4868939773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-248125329/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-18214997/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (915704043/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1863657097/10000000000) := imul_nn (915704043/5000000000) (1863657097/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-474867787/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-430448211/10000000000) := imul_px (-474867787/10000000000) (-430448211/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (186253603/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1317402257/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2362969529/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-170954987/1250000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3100861/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3139601/16777216) := rpow_mid 24 (by norm_num) rp197 rp198 h1 h2
  have hx24r : (22694482402507934141/512000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (36328333334717624333/819200000000000000) := imul_nn (22694482402507934141/512000000000000000) (36328333334717624333/819200000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (359513/1048576) (381863/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (181/512) (11175/1048576) (by norm_num) hx24
  have hc24r : (1168023239/1250000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1883701903/2000000000) := cos_encl2 _ (181/512) (isub (1168023239/1250000000) (1883701903/2000000000) (imul_nn (4690540663/5000000000) (9381614101/10000000000) pt135.1 hd24.1 (by norm_num)) (imul_px (-18447707/5000000000) (18447707/5000000000) pt135.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (168090113/500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1780982207/5000000000) := sin_encl2 _ (181/512) (iadd (168090113/500000000) (1780982207/5000000000) (imul_nn (692357007/2000000000) (3461981639/10000000000) pt135.2 hd24.1 (by norm_num)) (imul_px (-3999311/400000000) (3999311/400000000) pt135.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1168023239/1250000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1883701903/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (168090113/500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1780982207/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (863522937/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1762530917/10000000000) := imul_nn (863522937/5000000000) (1762530917/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (621347517/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (666567507/10000000000) := imul_nn (621347517/10000000000) (666567507/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (52488827/250000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1539966587/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-435405503/2500000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-701072389/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1517169/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3072737/16777216) := rpow_mid 25 (by norm_num) rp199 rp200 h1 h2
  have hx25r : (2873249033172134387/64000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (36794969554078670669/819200000000000000) := imul_nn (2873249033172134387/64000000000000000) (36794969554078670669/819200000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (956525/1048576) (978835/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (945/1024) (11155/1048576) (by norm_num) hx25
  have hc25r : (2975163471/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (612031131/1000000000) := cos_encl2 _ (945/1024) (isub (2975163471/5000000000) (612031131/1000000000) (imul_nn (6035148363/10000000000) (6035489889/10000000000) pt138.1 hd25.1 (by norm_num)) (imul_px (-84821421/10000000000) (84821421/10000000000) pt138.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (3954300511/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8037466143/10000000000) := sin_encl2 _ (945/1024) (iadd (3954300511/5000000000) (8037466143/10000000000) (imul_nn (3986403997/5000000000) (7973259171/10000000000) pt138.2 hd25.1 (by norm_num)) (imul_px (-16051743/2500000000) (16051743/2500000000) pt138.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (2975163471/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (612031131/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (3954300511/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8037466143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (107617993/1000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (1120931329/10000000000) := imul_nn (107617993/1000000000) (1120931329/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (1430354631/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1472057081/10000000000) := imul_nn (1430354631/10000000000) (1472057081/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (317573301/1000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4200864503/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-311267381/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (192746173/2500000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (371471/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3009837/16777216) := rpow_mid 26 (by norm_num) rp201 rp202 h1 h2
  have hx26r : (23266067378004654717/512000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (37243301526133837211/819200000000000000) := imul_nn (23266067378004654717/512000000000000000) (37243301526133837211/819200000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1530119/1048576) (1553145/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3011/2048) (11513/1048576) (by norm_num) hx26
  have hc26r : (178963529/2000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (222672277/2000000000) := cos_encl2 _ (3011/2048) (isub (178963529/2000000000) (222672277/2000000000) (imul_nn (251014813/2500000000) (502059889/5000000000) pt141.1 hd26.1 (by norm_num)) (imul_px (-109241607/10000000000) (109241607/10000000000) pt141.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9937834851/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1245060543/1250000000) := sin_encl2 _ (3011/2048) (iadd (9937834851/10000000000) (1245060543/1250000000) (imul_nn (4974429869/5000000000) (9949459457/10000000000) pt141.2 hd26.1 (by norm_num)) (imul_px (-11024887/10000000000) (11024887/10000000000) pt141.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (178963529/2000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (222672277/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9937834851/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (1245060543/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (158500101/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (12483583/625000000) := imul_nn (158500101/10000000000) (12483583/625000000) hp26 hc26 (by norm_num)
  have hi26 : (880150187/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (893456767/5000000000) := imul_nn (880150187/5000000000) (893456767/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (3334233111/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4400601831/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1449032993/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1278949113/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2912779/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (2950527/16777216) := rpow_mid 27 (by norm_num) rp203 rp204 h1 h2
  have hx27r : (2941946382516270643/64000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (37674711215305772699/819200000000000000) := imul_nn (2941946382516270643/64000000000000000) (37674711215305772699/819200000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2082063/1048576) (2105073/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (4089/2048) (11505/1048576) (by norm_num) hx27
  have hc27r : (-211514421/500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4030192193/10000000000) := cos_encl2 _ (4089/2048) (isub (-211514421/500000000) (-4030192193/10000000000) (imul_py (-516295577/1250000000) (-4130115997/10000000000) pt144.1 hd27.1 (by norm_num)) (imul_px (-24980951/2500000000) (24980951/2500000000) pt144.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (1812255651/2000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1144057919/1250000000) := sin_encl2 _ (4089/2048) (iadd (1812255651/2000000000) (1144057919/1250000000) (imul_nn (9106596711/10000000000) (142299139/156250000) pt144.2 hd27.1 (by norm_num)) (imul_nx (-5664807/1250000000) (5664807/1250000000) pt144.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-211514421/500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-4030192193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (1812255651/2000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (1144057919/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-148792031/2000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-174925613/2500000000) := imul_px (-148792031/2000000000) (-174925613/2500000000) hp27 hc27 (by norm_num)
  have hi27 : (393293813/2500000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1609599009/10000000000) := imul_nn (393293813/2500000000) (1609599009/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (647568239/2500000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3700899379/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (604441649/2000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (833499447/2000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2857043/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (180905/1048576) := rpow_mid 28 (by norm_num) rp205 rp206 h1 h2
  have hx28r : (11897636203577188189/256000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4761303719477880603/102400000000000000) := imul_nn (11897636203577188189/256000000000000000) (4761303719477880603/102400000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (2613931/1048576) (2637141/1048576) hx28r (by norm_num)
  have hd28 := dtrig _ (641/256) (11605/1048576) (by norm_num) hx28
  have hc28r : (-8100641187/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7968372319/10000000000) := cos_encl2 _ (641/256) (isub (-8100641187/10000000000) (-7968372319/10000000000) (imul_py (-1004344099/1250000000) (-4017130357/5000000000) pt147.1 hd28.1 (by norm_num)) (imul_px (-13177679/2000000000) (13177679/2000000000) pt147.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (2932046417/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (755288117/1250000000) := sin_encl2 _ (641/256) (iadd (2932046417/5000000000) (755288117/1250000000) (imul_nn (5953016581/10000000000) (5953381189/10000000000) pt147.2 hd28.1 (by norm_num)) (imul_nx (-88923747/10000000000) (88923747/10000000000) pt147.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-8100641187/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7968372319/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (2932046417/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (755288117/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-349389671/2500000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1356958291/10000000000) := imul_px (-349389671/2500000000) (-1356958291/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (199722831/2000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (20848907/200000000) := imul_nn (199722831/2000000000) (20848907/200000000) hp28 hs28 (by norm_num)
  have hS28 : (37272321/312500000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (73248159/312500000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (1256507/3125000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (1041988517/2000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2804275/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1420705/8388608) := rpow_mid 29 (by norm_num) rp207 rp208 h1 h2
  have hx29r : (3005732440240831931/64000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (307932469060685469/6553600000000000) := imul_nn (3005732440240831931/64000000000000000) (307932469060685469/6553600000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (390837/131072) (393803/131072) hx29r (by norm_num)
  have hd29 := dtrig _ (3065/1024) (1483/131072) (by norm_num) hx29
  have hc29r : (-2476694763/2500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9872681617/10000000000) := cos_encl2 _ (3065/1024) (isub (-2476694763/2500000000) (-9872681617/10000000000) (imul_py (-1978009371/2000000000) (-4944706907/5000000000) pt150.1 hd29.1 (by norm_num)) (imul_px (-16732197/10000000000) (16732197/10000000000) pt150.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (1366847323/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (795370859/5000000000) := sin_encl2 _ (3065/1024) (iadd (1366847323/10000000000) (795370859/5000000000) (imul_nn (1478747191/10000000000) (29576837/200000000) pt150.2 hd29.1 (by norm_num)) (imul_nx (-27974967/2500000000) (27974967/2500000000) pt150.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-2476694763/2500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9872681617/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (1366847323/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (795370859/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-1677824323/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-825098581/5000000000) := imul_px (-1677824323/10000000000) (-825098581/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (228465543/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (13470499/500000000) := imul_nn (228465543/10000000000) (13470499/500000000) hp29 hs29 (by norm_num)
  have hS29 : (-485110051/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (346871963/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (4249287943/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (1095870513/2000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (-327902403/10000000000) (114645149/5000000000) hM hS29 (by norm_num)
  have e2 := imul_nn (29632973829/5000000000) (76458104457/10000000000) hT hI29 (by norm_num)
  have e3 := icmul (-48656905367/10000000000) (-23927858849/5000000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (642571243/625000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (28831677057/10000000000) := iadd (642571243/625000000) (28831677057/10000000000) (iadd (11787609051/2000000000) (15337478951/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3384578243/5000000000) (9680403831/10000000000) hT hS29 (by norm_num)
  have f2 := imul_py (-647462559/2500000000) (-1991853723/10000000000) hM hI29 (by norm_num)
  have f3 := icmul (6625500747/10000000000) (390644471/500000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (-12590192183/10000000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (141118833/250000000) := isub (-12590192183/10000000000) (141118833/250000000) (isub (-4777302763/10000000000) (12270254067/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (135/256) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (7/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (773529919/10000000000) (793034153/10000000000) hM hr29 (by norm_num)
  have u2 := imul_nn (1593234807/5000000000) (3759308449/10000000000) hT hi29 (by norm_num)
  have hY := iadd (3959999533/10000000000) (2276171301/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-23412121383/10000000000) (-2876967269/1250000000) hT hr29 (by norm_num)
  have v2 := imul_py (-127338311/10000000000) (-107093223/10000000000) hM hi29 (by norm_num)
  have hYI := isub (-72828213/31250000) (-22888399841/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2510986329/10000000000) (-617980957/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-194961235583/1000000000) (-1947734107971/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (953426361/1250000000) (8721160889/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (32141452973/1000000000) (319444046/9765625) hw hr29 (by norm_num)
  have g2 := imul_nn (174260057/10000000000) (234956779/10000000000) hwi hi29 (by norm_num)
  have hZ := iadd (321588789787/10000000000) (327345659883/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1463257587/10000000000) (-62933659/500000000) hwi hr29 (by norm_num)
  have g4 := imul_py (-2626225129/500000000) (-44499013059/10000000000) hw hi29 (by norm_num)
  have hZI := isub (2689734717/625000000) (256329147/50000000) g3 g4 (by norm_num)
  have hPR2 : (69758393/78125000) ≤ PRe2 29 σ t ∧ PRe2 29 σ t ≤ (27792325739/10000000000) := PRe2_encl 29 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-1022326299/10000000000) ≤ PIm2 29 σ t ∧ PIm2 29 σ t ≤ (8722291501/5000000000) := PIm2_encl 29 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (69758393/78125000)^2 ≤ PRe2 29 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 29 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 29 σ t (135/256) (17/32) (57155/4096) (1420705/8388608) (69758393/78125000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (135/256)) (h3 : (57155/4096) ≤ t) (h4 : t ≤ (114337/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57155/4096) ≤ t ∧ t ≤ (114337/8192) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-121/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp70 rp71 h1 h2
  have hx2r : (3961682710485044517/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39626184591892038529/4096000000000000000) := imul_nn (3961682710485044517/409600000000000000) (39626184591892038529/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3553509/1048576) (3556123/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6943/2048) (1307/1048576) (by norm_num) hx2
  have hc2r : (-4847891087/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9689642271/10000000000) := cos_encl2 _ (6943/2048) (isub (-4847891087/5000000000) (-9689642271/10000000000) (imul_py (-2423178997/2500000000) (-9692708457/10000000000) pt209.1 hd2.1 (by norm_num)) (imul_nx (-1533093/5000000000) (1533093/5000000000) pt209.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2472011751/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2447846821/10000000000) := sin_encl2 _ (6943/2048) (iadd (-2472011751/10000000000) (-2447846821/10000000000) (imul_py (-1229965121/5000000000) (-245992833/1000000000) pt209.2 hd2.1 (by norm_num)) (imul_nx (-12081509/10000000000) (12081509/10000000000) pt209.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4847891087/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9689642271/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2472011751/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2447846821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1686368797/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6722972711/10000000000) := imul_px (-1686368797/2500000000) (-6722972711/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1719809051/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-849195817/5000000000) := imul_px (-1719809051/10000000000) (-849195817/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (813631203/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3277027289/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1719809051/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-849195817/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp73 rp74 h1 h2
  have hx3r : (6279118535877255859/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125612033249547338663/8192000000000000000) := imul_nn (6279118535877255859/409600000000000000) (125612033249547338663/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2897363/1048576) (2901549/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5663/2048) (2093/1048576) (by norm_num) hx3
  have hc3r : (-2326767913/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9292377161/10000000000) := cos_encl2 _ (5663/2048) (isub (-2326767913/2500000000) (-9292377161/10000000000) (imul_py (-929973367/1000000000) (-9299715143/10000000000) pt210.1 hd3.1 (by norm_num)) (imul_px (-3668991/5000000000) (3668991/5000000000) pt210.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (182884951/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3694831633/10000000000) := sin_encl2 _ (5663/2048) (iadd (182884951/500000000) (3694831633/10000000000) (imul_nn (114883177/312500000) (3676268989/10000000000) pt210.2 hd3.1 (by norm_num)) (imul_nx (-4640661/2500000000) (4640661/2500000000) pt210.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2326767913/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9292377161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (182884951/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3694831633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5236848769/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-130154691/250000000) := imul_px (-5236848769/10000000000) (-130154691/250000000) hp3 hc3 (by norm_num)
  have hi3 : (51231959/250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (32484161/156250000) := imul_nn (51231959/250000000) (32484161/156250000) hp3 hs3 (by norm_num)
  have hS3 : (-1982323957/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1929160351/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (329469309/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (38059467/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp76 rp77 h1 h2
  have hx4r : (7923365420975404449/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7925236918373331143/409600000000000000) := imul_nn (7923365420975404449/409600000000000000) (7925236918373331143/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (518621/1048576) (523811/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (509/1024) (2595/1048576) (by norm_num) hx4
  have hc4r : (8778005617/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8801634681/10000000000) := cos_encl2 _ (509/1024) (isub (8778005617/10000000000) (8801634681/10000000000) (imul_nn (878980669/1000000000) (1098729201/1250000000) pt211.1 hd4.1 (by norm_num)) (imul_px (-11801073/10000000000) (11801073/10000000000) pt211.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (474675687/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (479027737/1000000000) := sin_encl2 _ (509/1024) (iadd (474675687/1000000000) (479027737/1000000000) (imul_nn (2384254909/5000000000) (2384262211/5000000000) pt211.2 hd4.1 (by norm_num)) (imul_px (-5438237/2500000000) (5438237/2500000000) pt211.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8778005617/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8801634681/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (474675687/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (479027737/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (528217941/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4260128351/10000000000) := imul_nn (528217941/1250000000) (4260128351/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2285095043/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2318568899/10000000000) := imul_nn (2285095043/10000000000) (2318568899/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2243419571/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (291371/1250000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (5106571/19531250) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2699163569/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp79 rp80 h1 h2
  have hx5r : (18397484777023531977/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18401830259407945163/819200000000000000) := imul_nn (18397484777023531977/819200000000000000) (18401830259407945163/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3783325/1048576) (3789155/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7395/2048) (2915/1048576) (by norm_num) hx5
  have hc5r : (-8931661127/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8906483863/10000000000) := cos_encl2 _ (7395/2048) (isub (-8931661127/10000000000) (-8906483863/10000000000) (imul_py (-139360777/156250000) (-4459527631/5000000000) pt212.1 hd5.1 (by norm_num)) (imul_nx (-12571399/10000000000) (12571399/10000000000) pt212.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4546944477/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1124334391/2500000000) := sin_encl2 _ (7395/2048) (iadd (-4546944477/10000000000) (-1124334391/2500000000) (imul_py (-2261074879/5000000000) (-4522132283/10000000000) pt212.2 hd5.1 (by norm_num)) (imul_nx (-24794719/10000000000) (24794719/10000000000) pt212.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8931661127/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8906483863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4546944477/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1124334391/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-961623989/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3811611741/10000000000) := imul_px (-961623989/2500000000) (-3811611741/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-244772547/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-962338501/5000000000) := imul_px (-244772547/1250000000) (-962338501/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-320615277/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1480643741/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (82047997/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (774486567/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp82 rp83 h1 h2
  have hx6r : (20481602492735220151/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (40972880486645976893/1638400000000000000) := imul_nn (20481602492735220151/819200000000000000) (40972880486645976893/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (403193/65536) (403591/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (6303/1024) (199/65536) (by norm_num) hx6
  have hc6r : (9914385061/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2480544427/2500000000) := cos_encl2 _ (6303/1024) (isub (9914385061/10000000000) (2480544427/2500000000) (imul_nn (9918258521/10000000000) (1239788031/1250000000) pt213.1 hd6.1 (by norm_num)) (imul_nx (-193673/500000000) (193673/500000000) pt213.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1305750433/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1245510707/10000000000) := sin_encl2 _ (6303/1024) (iadd (-1305750433/10000000000) (-1245510707/10000000000) (imul_py (-1275633511/10000000000) (-1275627629/10000000000) pt213.2 hd6.1 (by norm_num)) (imul_px (-15058461/5000000000) (15058461/5000000000) pt213.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9914385061/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2480544427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1305750433/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1245510707/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3854006391/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (971032151/2500000000) := imul_nn (3854006391/10000000000) (971032151/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-511148133/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-96833161/2000000000) := imul_px (-511148133/10000000000) (-96833161/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (1125465003/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2403484863/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (145235843/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (145160381/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp85 rp86 h1 h2
  have hx7r : (22243698913840606349/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55622382178159799187/2048000000000000000) := imul_nn (22243698913840606349/819200000000000000) (55622382178159799187/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1059171/524288) (1062557/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (259/128) (1693/524288) (by norm_num) hx7
  have hc7r : (-4402462021/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1086090049/2500000000) := cos_encl2 _ (259/128) (isub (-4402462021/10000000000) (-1086090049/2500000000) (imul_py (-437342251/1000000000) (-4373399707/10000000000) pt214.1 hd7.1 (by norm_num)) (imul_px (-29039511/10000000000) (29039511/10000000000) pt214.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8978782151/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9007073837/10000000000) := sin_encl2 _ (259/128) (iadd (8978782151/10000000000) (9007073837/10000000000) (imul_nn (179858091/200000000) (4496475719/5000000000) pt214.2 hd7.1 (by norm_num)) (imul_nx (-14122399/10000000000) (14122399/10000000000) pt214.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4402462021/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1086090049/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8978782151/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9007073837/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-794894997/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1556927749/10000000000) := imul_px (-794894997/5000000000) (-1556927749/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3217807561/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1626289539/5000000000) := imul_nn (3217807561/10000000000) (1626289539/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (165285003/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (423278557/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (840760851/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5535781/15625000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp88 rp89 h1 h2
  have hx8r : (23770096262931517331/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (237757107551149282999/8192000000000000000) := imul_nn (23770096262931517331/819200000000000000) (237757107551149282999/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2035857/524288) (2039663/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (995/256) (1903/524288) (by norm_num) hx8
  have hc8r : (-737463567/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-457835253/625000000) := cos_encl2 _ (995/256) (isub (-737463567/1000000000) (-457835253/625000000) (imul_py (-1837506017/2500000000) (-146999513/200000000) pt215.1 hd8.1 (by norm_num)) (imul_nx (-12305801/5000000000) (12305801/5000000000) pt215.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-170183081/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3376961017/5000000000) := sin_encl2 _ (995/256) (iadd (-170183081/250000000) (-3376961017/5000000000) (imul_py (-6780644971/10000000000) (-6780600303/10000000000) pt215.2 hd8.1 (by norm_num)) (imul_nx (-26678269/10000000000) (26678269/10000000000) pt215.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-737463567/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-457835253/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-170183081/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3376961017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2483302413/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1223376589/5000000000) := imul_px (-2483302413/10000000000) (-1223376589/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1146134059/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2255885181/10000000000) := imul_px (-1146134059/5000000000) (-2255885181/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1822162401/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-50006127/312500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (535387643/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1287014659/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp91 rp92 h1 h2
  have hx9r : (6279118535879907851/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251224066498993260407/8192000000000000000) := imul_nn (6279118535879907851/204800000000000000) (251224066498993260407/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2897747/524288) (2901677/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11327/2048) (1965/524288) (by norm_num) hx9
  have hc9r : (3637341011/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3662980449/5000000000) := cos_encl2 _ (11327/2048) (isub (3637341011/5000000000) (3662980449/5000000000) (imul_nn (3650147911/5000000000) (3650173549/5000000000) pt216.1 hd9.1 (by norm_num)) (imul_nx (-128069/50000000) (128069/50000000) pt216.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1372292391/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3403345713/5000000000) := sin_encl2 _ (11327/2048) (iadd (-1372292391/2000000000) (-3403345713/5000000000) (imul_py (-6834100691/10000000000) (-683405269/1000000000) pt216.2 hd9.1 (by norm_num)) (imul_px (-1710079/625000000) (1710079/625000000) pt216.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3637341011/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3662980449/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1372292391/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3403345713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2283494457/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1159707561/5000000000) := imul_nn (2283494457/10000000000) (1159707561/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-543088437/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-85463761/400000000) := imul_px (-543088437/2500000000) (-85463761/400000000) hp9 hs9 (by norm_num)
  have hS9 : (57666507/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (359609529/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-550789231/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-424789683/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp94 rp95 h1 h2
  have hx10r : (2632085019800424041/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131635335888881113053/4096000000000000000) := imul_nn (2632085019800424041/81920000000000000) (131635335888881113053/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (748613/1048576) (756667/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (735/1024) (4027/1048576) (by norm_num) hx10
  have hc10r : (3753702869/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3778989611/5000000000) := cos_encl2 _ (735/1024) (isub (3753702869/5000000000) (3778989611/5000000000) (imul_nn (58848943/78125000) (58849377/78125000) pt217.1 hd10.1 (by norm_num)) (imul_px (-12629483/5000000000) (12629483/5000000000) pt217.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1637028363/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3303009987/5000000000) := sin_encl2 _ (735/1024) (iadd (1637028363/2500000000) (3303009987/5000000000) (imul_nn (6577042461/10000000000) (1315418193/2000000000) pt217.2 hd10.1 (by norm_num)) (imul_px (-28929009/10000000000) (28929009/10000000000) pt217.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3753702869/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3778989611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1637028363/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3303009987/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2229183943/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2264479633/10000000000) := imul_nn (2229183943/10000000000) (2264479633/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (486085003/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (989629453/5000000000) := imul_nn (486085003/2500000000) (989629453/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2690515999/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2983698691/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16855231/200000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (56483977/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp97 rp98 h1 h2
  have hx11r : (13705170431673734027/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274168151806049333631/8192000000000000000) := imul_nn (13705170431673734027/409600000000000000) (274168151806049333631/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (267889/131072) (268943/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (2097/1024) (527/131072) (by norm_num) hx11
  have hc11r : (-4627369707/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4555896901/10000000000) := cos_encl2 _ (2097/1024) (isub (-4627369707/10000000000) (-4555896901/10000000000) (imul_py (-2295825931/5000000000) (-2295807373/5000000000) pt218.1 hd11.1 (by norm_num)) (imul_px (-7143569/2000000000) (7143569/2000000000) pt218.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4432487819/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8901970671/10000000000) := sin_encl2 _ (2097/1024) (iadd (4432487819/5000000000) (8901970671/10000000000) (imul_nn (8883437251/10000000000) (4441754529/5000000000) pt218.2 hd11.1 (by norm_num)) (imul_nx (-18461613/10000000000) (18461613/10000000000) pt218.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4627369707/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4555896901/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4432487819/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8901970671/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1318956323/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-51459047/400000000) := imul_px (-1318956323/10000000000) (-51459047/400000000) hp11 hc11 (by norm_num)
  have hi11 : (625814203/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (9911569/39062500) := imul_nn (625814203/2500000000) (9911569/39062500) hp11 hs11 (by norm_num)
  have hS11 : (342889919/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (424305629/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1673009181/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (916760301/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp100 rp101 h1 h2
  have hx12r : (28404967913715917153/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284116771616912658941/8192000000000000000) := imul_nn (28404967913715917153/819200000000000000) (284116771616912658941/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (213523/65536) (214061/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (6681/2048) (269/65536) (by norm_num) hx12
  have hc12r : (-124153597/125000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9922326611/10000000000) := cos_encl2 _ (6681/2048) (isub (-124153597/125000000) (-9922326611/10000000000) (imul_py (-9927349/10000000) (-9927265371/10000000000) pt219.1 hd12.1 (by norm_num)) (imul_nx (-123469/250000000) (123469/250000000) pt219.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1243969381/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-581231683/5000000000) := sin_encl2 _ (6681/2048) (iadd (-1243969381/10000000000) (-581231683/5000000000) (imul_py (-601610721/5000000000) (-240642261/2000000000) pt219.2 hd12.1 (by norm_num)) (imul_nx (-40747939/10000000000) (40747939/10000000000) pt219.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-124153597/125000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9922326611/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1243969381/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-581231683/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1352494719/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2676170861/10000000000) := imul_px (-1352494719/5000000000) (-2676170861/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-338786403/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-62706071/2000000000) := imul_px (-338786403/10000000000) (-62706071/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-666714881/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-195789669/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3007231959/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3353510849/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp103 rp104 h1 h2
  have hx13r : (29319936105132107169/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29326861468418185891/819200000000000000) := imul_nn (29319936105132107169/819200000000000000) (29326861468418185891/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4587527/1048576) (4596729/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8969/2048) (4601/1048576) (by norm_num) hx13
  have hc13r : (-82755317/250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3227244793/10000000000) := cos_encl2 _ (8969/2048) (isub (-82755317/250000000) (-3227244793/10000000000) (imul_py (-3268744471/10000000000) (-1634356501/5000000000) pt220.1 hd13.1 (by norm_num)) (imul_nx (-41468209/10000000000) (41468209/10000000000) pt220.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9465020511/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9436243973/10000000000) := sin_encl2 _ (8969/2048) (iadd (-9465020511/10000000000) (-9436243973/10000000000) (imul_py (-2362669433/2500000000) (-73832709/78125000) pt220.2 hd13.1 (by norm_num)) (imul_nx (-14342779/10000000000) (14342779/10000000000) pt220.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-82755317/250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3227244793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9465020511/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9436243973/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-43226141/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-834450461/10000000000) := imul_px (-43226141/500000000) (-834450461/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2471963891/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2439876317/10000000000) := imul_px (-2471963891/10000000000) (-2439876317/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1098976291/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-906699403/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (133817017/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (228408633/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2085865/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp106 rp107 h1 h2
  have hx14r : (377088304185266149/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37717737237040246403/1024000000000000000) := imul_nn (377088304185266149/10240000000000000) (37717737237040246403/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1417963/262144) (1420309/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11087/2048) (1173/262144) (by norm_num) hx14
  have hc14r : (6416983219/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6485427293/10000000000) := cos_encl2 _ (11087/2048) (isub (6416983219/10000000000) (6485427293/10000000000) (imul_nn (6451172963/10000000000) (6451237549/10000000000) pt221.1 hd14.1 (by norm_num)) (imul_nx (-2136859/625000000) (2136859/625000000) pt221.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7669647953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-951479691/1250000000) := sin_encl2 _ (11087/2048) (iadd (-7669647953/10000000000) (-951479691/1250000000) (imul_py (-1910195247/2500000000) (-7640704493/10000000000) pt221.2 hd14.1 (by norm_num)) (imul_px (-5773393/2000000000) (5773393/2000000000) pt221.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6416983219/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6485427293/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7669647953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-951479691/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (319122331/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (4073357/25000000) := imul_nn (319122331/2000000000) (4073357/25000000) hp14 hc14 (by norm_num)
  have hi14 : (-1926856181/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-946358769/5000000000) := imul_px (-1926856181/10000000000) (-946358769/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-602340927/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-92028003/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1391588113/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-489541503/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2011339/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp109 rp110 h1 h2
  have hx15r : (30955721848788628801/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1209493499388771883/32000000000000000) := imul_nn (30955721848788628801/819200000000000000) (1209493499388771883/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (92935/1048576) (102649/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (191/2048) (4857/1048576) (by norm_num) hx15
  have hc15r : (497606117/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1245107049/1250000000) := cos_encl2 _ (191/2048) (isub (497606117/500000000) (1245107049/1250000000) (imul_nn (248910899/250000000) (2489135693/2500000000) pt222.1 hd15.1 (by norm_num)) (imul_px (-215681/500000000) (215681/500000000) pt222.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (885137171/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (977384499/10000000000) := sin_encl2 _ (191/2048) (iadd (885137171/10000000000) (977384499/10000000000) (imul_nn (931255839/10000000000) (931265831/10000000000) pt222.2 hd15.1 (by norm_num)) (imul_px (-11529667/2500000000) (11529667/2500000000) pt222.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (497606117/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1245107049/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (885137171/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (977384499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2386223291/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2413718889/10000000000) := imul_nn (2386223291/10000000000) (2413718889/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (212229599/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (236840221/10000000000) := imul_nn (212229599/10000000000) (236840221/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (445970591/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2229662883/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-589679257/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-148448557/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1944037/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp112 rp113 h1 h2
  have hx16r : (15846730841956101451/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79252369183708042953/2048000000000000000) := imul_nn (15846730841956101451/409600000000000000) (79252369183708042953/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (518501/524288) (523419/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2035/2048) (2459/524288) (by norm_num) hx16
  have hc16r : (1354240687/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5495632307/10000000000) := cos_encl2 _ (2035/2048) (isub (1354240687/2500000000) (5495632307/10000000000) (imul_nn (4262709/7812500) (1091265507/2000000000) pt223.1 hd16.1 (by norm_num)) (imul_px (-9826193/2500000000) (9826193/2500000000) pt223.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (417728037/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8405835127/10000000000) := sin_encl2 _ (2035/2048) (iadd (417728037/500000000) (8405835127/10000000000) (imul_nn (4190075923/5000000000) (8380244021/10000000000) pt223.2 hd16.1 (by norm_num)) (imul_px (-12795553/5000000000) (12795553/5000000000) pt223.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1354240687/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5495632307/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (417728037/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8405835127/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (627683163/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (321866969/2500000000) := imul_nn (627683163/5000000000) (321866969/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (24201833/125000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1969244319/10000000000) := imul_nn (24201833/125000000) (1969244319/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (303924869/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3517130759/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (378394063/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (613500767/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1882869/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp115 rp116 h1 h2
  have hx17r : (8096615433973964989/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (323941114119457900407/8192000000000000000) := imul_nn (8096615433973964989/204800000000000000) (323941114119457900407/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (962141/524288) (967075/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (471/256) (2467/524288) (by norm_num) hx17
  have hc17r : (-2703493993/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2612741581/10000000000) := cos_encl2 _ (471/256) (isub (-2703493993/10000000000) (-2612741581/10000000000) (imul_py (-2658132501/10000000000) (-2658103073/10000000000) pt224.1 hd17.1 (by norm_num)) (imul_px (-11340373/2500000000) (11340373/2500000000) pt224.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1925526207/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9652753067/10000000000) := sin_encl2 _ (471/256) (iadd (1925526207/2000000000) (9652753067/10000000000) (imul_nn (9640138689/10000000000) (9640245413/10000000000) pt224.2 hd17.1 (by norm_num)) (imul_nx (-6253827/5000000000) (6253827/5000000000) pt224.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2703493993/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2612741581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1925526207/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9652753067/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-153391941/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-293222077/5000000000) := imul_px (-153391941/2500000000) (-293222077/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (270121813/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2190727307/10000000000) := imul_nn (270121813/1250000000) (2190727307/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1212840463/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (586137321/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (291776263/1000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3417728841/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (913481/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp118 rp119 h1 h2
  have hx18r : (4129979945562538193/102400000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16523821784133807461/409600000000000000) := imul_nn (4129979945562538193/102400000000000000) (16523821784133807461/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1380303/524288) (1385521/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (2701/1024) (2609/524288) (by norm_num) hx18
  have hc18r : (-878110171/1000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-43664691/50000000) := cos_encl2 _ (2701/1024) (isub (-878110171/1000000000) (-43664691/50000000) (imul_py (-8757074169/10000000000) (-8756965741/10000000000) pt225.1 hd18.1 (by norm_num)) (imul_px (-24027541/10000000000) (24027541/10000000000) pt225.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4784783901/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (304499929/625000000) := sin_encl2 _ (2701/1024) (iadd (4784783901/10000000000) (304499929/625000000) (imul_nn (482836149/1000000000) (193136851/400000000) pt225.2 hd18.1 (by norm_num)) (imul_nx (-43577589/10000000000) (43577589/10000000000) pt225.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-878110171/1000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-43664691/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4784783901/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (304499929/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-967080371/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-475488491/2500000000) := imul_px (-967080371/5000000000) (-475488491/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (521041057/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (268281511/2500000000) := imul_nn (521041057/5000000000) (268281511/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (61440023/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1028732641/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (494980593/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (898170977/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1775607/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (898075/4194304) := rpow_mid 19 (by norm_num) rp121 rp122 h1 h2
  have hx19r : (33657881970840819069/819200000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42082289945131962029/1024000000000000000) := imul_nn (33657881970840819069/819200000000000000) (42082289945131962029/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (887925/262144) (890507/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6947/2048) (1291/262144) (by norm_num) hx19
  have hc19r : (-4850050381/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4837783829/5000000000) := cos_encl2 _ (6947/2048) (isub (-4850050381/5000000000) (-4837783829/5000000000) (imul_py (-1210986619/1250000000) (-2421943867/2500000000) pt0.1 hd19.1 (by norm_num)) (imul_nx (-1220781/1000000000) (1220781/1000000000) pt0.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2526567309/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2431115877/10000000000) := sin_encl2 _ (6947/2048) (iadd (-2526567309/10000000000) (-2431115877/10000000000) (imul_py (-154928539/625000000) (-1239413281/5000000000) pt0.2 hd19.1 (by norm_num)) (imul_nx (-9542137/2000000000) (9542137/2000000000) pt0.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4850050381/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4837783829/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2526567309/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2431115877/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-20769639/100000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2048016269/10000000000) := imul_px (-20769639/100000000) (-2048016269/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-540982947/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-514591499/10000000000) := imul_px (-540982947/10000000000) (-514591499/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-396360929/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-254820907/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3418861797/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1988131693/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (864111/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1748567/8388608) := rpow_mid 20 (by norm_num) rp124 rp125 h1 h2
  have hx20r : (34244215618984903119/819200000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (342523040961445114919/8192000000000000000) := imul_nn (34244215618984903119/819200000000000000) (342523040961445114919/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4302207/1048576) (4312705/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8413/2048) (5249/1048576) (by norm_num) hx20
  have hc20r : (-1431130313/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1128414831/2000000000) := cos_encl2 _ (8413/2048) (isub (-1431130313/2500000000) (-1128414831/2000000000) (imul_py (-1420833327/2500000000) (-5683262099/10000000000) pt226.1 hd20.1 (by norm_num)) (imul_nx (-5148493/1250000000) (5148493/1250000000) pt226.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-2064108487/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-409971559/500000000) := sin_encl2 _ (8413/2048) (iadd (-2064108487/2500000000) (-409971559/500000000) (imul_py (-822798411/1000000000) (-4113940509/5000000000) pt226.2 hd20.1 (by norm_num)) (imul_nx (-14224919/5000000000) (14224919/5000000000) pt226.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1431130313/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1128414831/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-2064108487/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-409971559/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1193250293/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-145297597/1250000000) := imul_px (-1193250293/10000000000) (-145297597/1250000000) hp20 hc20 (by norm_num)
  have hi20 : (-1721015923/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1689247769/10000000000) := imul_px (-1721015923/10000000000) (-1689247769/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2778694009/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-545416101/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (848922937/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2287015617/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3368647/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3408953/16777216) := rpow_mid 21 (by norm_num) rp127 rp128 h1 h2
  have hx21r : (34801935985605680311/819200000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2175634762263034849/51200000000000000) := imul_nn (34801935985605680311/819200000000000000) (2175634762263034849/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5015743/1048576) (5026625/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9807/2048) (5441/1048576) (by norm_num) hx21
  have hc21r : (88670807/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (406427257/5000000000) := cos_encl2 _ (9807/2048) (isub (88670807/1250000000) (406427257/5000000000) (imul_nn (761105361/10000000000) (761115609/10000000000) pt227.1 hd21.1 (by norm_num)) (imul_nx (-10347781/2000000000) (10347781/2000000000) pt227.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9974942467/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-498345473/500000000) := sin_encl2 _ (9807/2048) (iadd (-9974942467/10000000000) (-498345473/500000000) (imul_py (-4985496541/5000000000) (-1994171769/2000000000) pt227.2 hd21.1 (by norm_num)) (imul_px (-789877/2000000000) (789877/2000000000) pt227.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (88670807/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (406427257/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9974942467/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-498345473/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (8901973/625000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (20645431/1250000000) := imul_nn (8901973/625000000) (20645431/1250000000) hp21 hc21 (by norm_num)
  have hi21 : (-2026802901/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2001225927/10000000000) := imul_px (-2026802901/10000000000) (-2001225927/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2636262441/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-504125239/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-328957027/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (28578969/1000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (821753/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3326947/16777216) := rpow_mid 22 (by norm_num) rp130 rp131 h1 h2
  have hx22r : (35333706284328130763/819200000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353420520989732336781/8192000000000000000) := imul_nn (35333706284328130763/819200000000000000) (353420520989732336781/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5696755/1048576) (5707533/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11137/2048) (5389/1048576) (by norm_num) hx22
  have hc22r : (3298651891/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6674286581/10000000000) := cos_encl2 _ (11137/2048) (isub (3298651891/5000000000) (6674286581/10000000000) (imul_nn (6635751363/10000000000) (6635839/10000000) pt228.1 hd22.1 (by norm_num)) (imul_nx (-38447581/10000000000) (38447581/10000000000) pt228.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3757561303/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1489363199/2000000000) := sin_encl2 _ (11137/2048) (iadd (-3757561303/5000000000) (-1489363199/2000000000) (imul_py (-74810187/100000000) (-7480919901/10000000000) pt228.2 hd22.1 (by norm_num)) (imul_px (-17051953/5000000000) (17051953/5000000000) pt228.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3298651891/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6674286581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3757561303/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1489363199/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1292551559/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (661760501/5000000000) := imul_nn (1292551559/10000000000) (661760501/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-745130021/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-364747249/2500000000) := imul_px (-745130021/5000000000) (-364747249/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-671855441/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-346489977/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1819217069/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-586599653/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (401357/2097152) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1625215/8388608) := rpow_mid 23 (by norm_num) rp133 rp134 h1 h2
  have hx23r : (17920917191137661393/409600000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (358503002166793783839/8192000000000000000) := imul_nn (17920917191137661393/409600000000000000) (358503002166793783839/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6346759/1048576) (6358009/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12407/2048) (5625/1048576) (by norm_num) hx23
  have hc23r : (4867825063/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9759735449/10000000000) := cos_encl2 _ (12407/2048) (isub (4867825063/5000000000) (9759735449/10000000000) (imul_nn (9747622659/10000000000) (2436940729/2500000000) pt229.1 hd23.1 (by norm_num)) (imul_nx (-11972533/10000000000) (11972533/10000000000) pt229.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2284132951/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-435903737/2000000000) := sin_encl2 _ (12407/2048) (iadd (-2284132951/10000000000) (-435903737/2000000000) (imul_py (-3570947/16000000) (-2231809761/10000000000) pt229.2 hd23.1 (by norm_num)) (imul_px (-13072769/2500000000) (13072769/2500000000) pt229.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4867825063/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9759735449/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2284132951/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-435903737/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1863227523/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1890858227/10000000000) := imul_nn (1863227523/10000000000) (1890858227/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-55316197/1250000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-83424099/2000000000) := imul_px (-55316197/1250000000) (-83424099/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (519516641/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1197878273/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-452349329/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1590319801/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-114172773/2000000000) (-245552787/10000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-3945943087/1250000000) (-11095547879/5000000000) hT hI23 (by norm_num)
  have e3 := icmul (42854233029/10000000000) (43489739221/10000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (2678956117/2500000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (5263272669/2500000000) := iadd (2678956117/2500000000) (5263272669/2500000000) (iadd (-32138408561/10000000000) (-4487329709/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (453078821/625000000) (4179742679/2500000000) hT hS23 (by norm_num)
  have f2 := imul_nx (751674593/10000000000) (269465909/2500000000) hM hI23 (by norm_num)
  have f3 := icmul (-1272272531/1250000000) (-1918754277/2000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (3153033777/2000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (26145476371/10000000000) := isub (3153033777/2000000000) (26145476371/10000000000) (isub (2468559/4000000) (15967296123/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (67/128) ≤ σ ∧ σ ≤ (135/256) := ⟨h1, h2⟩
  have h2s : (3/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-225278031/2500000000) (-880666133/10000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-3088226571/5000000000) (-2910219957/5000000000) hT hi23 (by norm_num)
  have hY := iadd (-3538782633/5000000000) (-6701106047/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (16249507/6250000) (13195499091/5000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (12322163/625000000) (105446501/5000000000) hM hi23 (by norm_num)
  have hYI := isub (12894159099/5000000000) (13096921787/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2513122559/10000000000) (-1237030029/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1950534410627/10000000000) (-974787714779/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3270435333/5000000000) (7632818223/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-368818403739/10000000000) (-363250259851/10000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-168887391/5000000000) (-1705207/62500000) hwi hi23 (by norm_num)
  have hZ := iadd (-369156178521/10000000000) (-363523092971/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (19042391/156250000) (721628857/5000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (81320786821/10000000000) (86316916571/10000000000) hw hi23 (by norm_num)
  have hZI := isub (-85098203547/10000000000) (-79877529107/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2545771021/2000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (11637380327/5000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2359920273/10000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (2592381187/2000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2545771021/2000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2359920273/10000000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (67/128) (135/256) (114337/8192) (1625215/8388608) (2545771021/2000000000) (2359920273/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (135/256)) (h3 : (114337/8192) ≤ t) (h4 : t ≤ (28591/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114337/8192) ≤ t ∧ t ≤ (28591/2048) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-121/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp70 rp71 h1 h2
  have hx2r : (39626184591787991859/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9908885519707402447/1024000000000000000) := imul_nn (39626184591787991859/4096000000000000000) (9908885519707402447/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3555425/1048576) (3558303/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6947/2048) (1439/1048576) (by norm_num) hx2
  have hc2r : (-484564739/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4842241/5000000) := cos_encl2 _ (6947/2048) (isub (-484564739/500000000) (-4842241/5000000) (imul_py (-1210986619/1250000000) (-2421970957/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-850457/2500000000) (850457/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1246075841/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-246555923/1000000000) := sin_encl2 _ (6947/2048) (iadd (-1246075841/5000000000) (-246555923/1000000000) (imul_py (-154928539/625000000) (-154928393/625000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-6647529/5000000000) (6647529/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-484564739/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4842241/5000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1246075841/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-246555923/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6742353253/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1343878471/2000000000) := imul_px (-6742353253/10000000000) (-1343878471/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1733820649/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-34213621/200000000) := imul_px (-1733820649/10000000000) (-34213621/200000000) hp2 hs2 (by norm_num)
  have hS2 : (3257646747/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (656121529/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1733820649/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-34213621/200000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp73 rp74 h1 h2
  have hx3r : (62806016624669565493/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31410423945335350409/2048000000000000000) := imul_nn (62806016624669565493/4096000000000000000) (31410423945335350409/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (362693/131072) (363195/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5671/2048) (251/131072) (by norm_num) hx3
  have hc3r : (-1165124183/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9307035673/10000000000) := cos_encl2 _ (5671/2048) (isub (-1165124183/1250000000) (-9307035673/10000000000) (imul_py (-2328505777/2500000000) (-9314006029/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-1742589/2500000000) (1742589/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3622071123/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3657750099/10000000000) := sin_encl2 _ (5671/2048) (iadd (3622071123/10000000000) (3657750099/10000000000) (imul_nn (3639907273/10000000000) (3639913949/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-356723/200000000) (356723/200000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1165124183/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9307035673/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3622071123/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3657750099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5244682213/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2607200141/5000000000) := imul_px (-5244682213/10000000000) (-2607200141/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2029317319/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1029060741/5000000000) := imul_nn (2029317319/10000000000) (1029060741/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-993517733/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1933792637/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (29549667/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (21715027/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp76 rp77 h1 h2
  have hx4r : (79252369183629150423/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1981777103940211049/102400000000000000) := imul_nn (79252369183629150423/4096000000000000000) (1981777103940211049/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (130853/262144) (132059/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (1027/2048) (603/262144) (by norm_num) hx4
  have hc4r : (4378856283/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (274370343/312500000) := cos_encl2 _ (1027/2048) (isub (4378856283/5000000000) (274370343/312500000) (imul_nn (8768770171/10000000000) (8768793371/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-2211521/2000000000) (2211521/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2393461103/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4827275979/10000000000) := sin_encl2 _ (1027/2048) (iadd (2393461103/5000000000) (4827275979/10000000000) (imul_nn (4807092733/10000000000) (1201776363/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-20170527/10000000000) (20170527/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4378856283/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (274370343/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2393461103/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4827275979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2107987213/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2124792349/5000000000) := imul_nn (2107987213/5000000000) (2124792349/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2304430689/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2336476803/10000000000) := imul_nn (2304430689/10000000000) (2336476803/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (27861737/125000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2315792061/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2599927359/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (536783447/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp79 rp80 h1 h2
  have hx5r : (184018302593871015279/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4601543935442879909/204800000000000000) := imul_nn (184018302593871015279/8192000000000000000) (4601543935442879909/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1894513/524288) (1897359/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3703/1024) (1423/524288) (by norm_num) hx5
  have hc5r : (-8907075973/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-888223587/1000000000) := cos_encl2 _ (3703/1024) (isub (-8907075973/10000000000) (-888223587/1000000000) (imul_py (-8894672303/10000000000) (-444731977/500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-1240367/1000000000) (1240367/1000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-918826221/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4545831193/10000000000) := sin_encl2 _ (3703/1024) (iadd (-918826221/2000000000) (-4545831193/10000000000) (imul_py (-2284994783/5000000000) (-1142493183/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-24141539/10000000000) (24141539/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8907075973/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-888223587/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-918826221/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4545831193/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-76718163/200000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-380123459/1000000000) := imul_px (-76718163/200000000) (-380123459/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-19785017/100000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1945430297/10000000000) := imul_px (-19785017/100000000) (-1945430297/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-160696919/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1485442529/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (621425659/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (369243469/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp82 rp83 h1 h2
  have hx6r : (204864402433021333777/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10245638996944953299/409600000000000000) := imul_nn (204864402433021333777/8192000000000000000) (10245638996944953299/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (201787/32768) (201989/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (6309/1024) (101/32768) (by norm_num) hx6
  have hc6r : (9921808551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9929361023/10000000000) := cos_encl2 _ (6309/1024) (isub (9921808551/10000000000) (9929361023/10000000000) (imul_nn (2481390303/2500000000) (4962804181/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-3752661/10000000000) (3752661/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1248090341/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-593448819/5000000000) := sin_encl2 _ (6309/1024) (iadd (-1248090341/10000000000) (-593448819/5000000000) (imul_py (-608748441/5000000000) (-1217491097/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-30593459/10000000000) (30593459/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9921808551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9929361023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1248090341/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-593448819/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (771378423/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3886940579/10000000000) := imul_nn (771378423/2000000000) (3886940579/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-97715311/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-23069061/500000000) := imul_px (-97715311/2000000000) (-23069061/500000000) hp6 hs6 (by norm_num)
  have hS6 : (89996917/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (48029961/200000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (8303069/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (138552859/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp85 rp86 h1 h2
  have hx7r : (222489528712430531723/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13908879267916482141/512000000000000000) := imul_nn (222489528712430531723/8192000000000000000) (13908879267916482141/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2124967/1048576) (2131801/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4157/2048) (3417/1048576) (by norm_num) hx7
  have hc7r : (-2229816253/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-880236067/2000000000) := cos_encl2 _ (4157/2048) (isub (-2229816253/5000000000) (-880236067/2000000000) (imul_py (-4430418183/10000000000) (-2215197329/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29214323/10000000000) (29214323/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4475262219/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4489723447/5000000000) := sin_encl2 _ (4157/2048) (iadd (4475262219/5000000000) (4489723447/5000000000) (imul_nn (1792992373/2000000000) (8965009467/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-14437427/10000000000) (14437427/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2229816253/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-880236067/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4475262219/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4489723447/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-201304381/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1577290897/10000000000) := imul_px (-201304381/1250000000) (-1577290897/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (801920147/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1621301303/5000000000) := imul_nn (801920147/2500000000) (1621301303/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (639487877/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (824207153/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (835132423/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (879927081/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp88 rp89 h1 h2
  have hx8r : (237757107550940503637/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59453313118193665657/2048000000000000000) := imul_nn (237757107550940503637/8192000000000000000) (59453313118193665657/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4078863/1048576) (4086513/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3987/1024) (3825/1048576) (by norm_num) hx8
  have hc8r : (-7328417799/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-727853487/1000000000) := cos_encl2 _ (3987/1024) (isub (-7328417799/10000000000) (-727853487/1000000000) (imul_py (-7303500631/10000000000) (-3651726019/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-1557323/625000000) (1557323/625000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1714343049/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3402021633/5000000000) := sin_encl2 _ (3987/1024) (iadd (-1714343049/2500000000) (-3402021633/5000000000) (imul_py (-1366146091/2000000000) (-6830685007/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-26641741/10000000000) (26641741/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7328417799/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-727853487/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1714343049/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3402021633/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-246773921/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2431111711/10000000000) := imul_px (-246773921/1000000000) (-2431111711/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-288640173/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-227262623/1000000000) := imul_px (-288640173/1250000000) (-227262623/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1828251333/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-803452279/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (257852077/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (623541047/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp91 rp92 h1 h2
  have hx9r : (62806016624696091677/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62820847890645340601/2048000000000000000) := imul_nn (62806016624696091677/2048000000000000000) (62820847890645340601/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (362693/65536) (363195/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (5671/1024) (251/65536) (by norm_num) hx9
  have hc9r : (45776141/62500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (737617411/1000000000) := cos_encl2 _ (5671/1024) (isub (45776141/62500000) (737617411/1000000000) (imul_nn (367507569/500000000) (735020529/1000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-1298441/500000000) (1298441/500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-680859949/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6752247831/10000000000) := sin_encl2 _ (5671/1024) (iadd (-680859949/1000000000) (-6752247831/10000000000) (imul_py (-3390224263/5000000000) (-1356079759/2000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-7037741/2500000000) (7037741/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (45776141/62500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (737617411/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-680859949/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6752247831/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (574758121/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2335312733/10000000000) := imul_nn (574758121/2500000000) (2335312733/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2155617377/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-264938049/1250000000) := imul_px (-2155617377/10000000000) (-264938049/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (470781151/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (29136327/400000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1124209069/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-436211149/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp94 rp95 h1 h2
  have hx10r : (26327067177755321807/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32916605196909136179/1024000000000000000) := imul_nn (26327067177755321807/819200000000000000) (32916605196909136179/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (756655/1048576) (765009/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (743/1024) (4177/1048576) (by norm_num) hx10
  have hc10r : (7454614567/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7507540827/10000000000) := cos_encl2 _ (743/1024) (isub (7454614567/10000000000) (7507540827/10000000000) (imul_nn (3740524009/5000000000) (467569211/625000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-26433451/10000000000) (26433451/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6605885403/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6665540001/10000000000) := sin_encl2 _ (743/1024) (iadd (6605885403/10000000000) (6665540001/10000000000) (imul_nn (6635686377/10000000000) (6635739027/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-14900487/5000000000) (14900487/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7454614567/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7507540827/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6605885403/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6665540001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2213508591/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1124683781/5000000000) := imul_nn (2213508591/10000000000) (1124683781/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (980747157/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (399418393/2000000000) := imul_nn (980747157/5000000000) (399418393/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (1342144871/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2977775737/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (167457049/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1124669667/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp97 rp98 h1 h2
  have hx11r : (137084075902920105629/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68558223744603728433/2048000000000000000) := imul_nn (137084075902920105629/4096000000000000000) (68558223744603728433/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2151209/1048576) (2159831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2105/1024) (4311/1048576) (by norm_num) hx11
  have hc11r : (-4697287533/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1156124991/2500000000) := cos_encl2 _ (2105/1024) (isub (-4697287533/10000000000) (-1156124991/2500000000) (imul_py (-932182689/2000000000) (-1165218513/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-4546761/1250000000) (4546761/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (88281289/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1108316051/1250000000) := sin_encl2 _ (2105/1024) (iadd (88281289/100000000) (1108316051/1250000000) (imul_nn (8847291267/10000000000) (8847366041/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-19162367/10000000000) (19162367/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4697287533/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1156124991/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (88281289/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1108316051/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1338885259/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1305848037/10000000000) := imul_px (-1338885259/10000000000) (-1305848037/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (155803261/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (78976857/312500000) := imul_nn (155803261/625000000) (78976857/312500000) hp11 hs11 (by norm_num)
  have hS11 : (1345404483/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (16719277/100000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3330137421/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3651929091/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp100 rp101 h1 h2
  have hx12r : (284116771616703422231/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (71045966024114239763/2048000000000000000) := imul_nn (284116771616703422231/8192000000000000000) (71045966024114239763/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (856239/262144) (858449/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (3349/1024) (1105/262144) (by norm_num) hx12
  have hc12r : (-1240304809/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2477878069/2500000000) := cos_encl2 _ (3349/1024) (isub (-1240304809/1250000000) (-2477878069/2500000000) (imul_py (-9917019427/10000000000) (-9916931321/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-1083809/2000000000) (1083809/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1327386417/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4975079/40000000) := sin_encl2 _ (3349/1024) (iadd (-1327386417/10000000000) (-4975079/40000000) (imul_py (-257116759/2000000000) (-321393093/2500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-20901311/5000000000) (20901311/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1240304809/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2477878069/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1327386417/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4975079/40000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2702307053/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-534650821/2000000000) := imul_px (-2702307053/10000000000) (-534650821/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-90376113/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-67091933/2000000000) := imul_px (-90376113/2500000000) (-67091933/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-135690257/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-200265281/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2968632969/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1658234713/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp103 rp104 h1 h2
  have hx13r : (293268614683972507863/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7333446707920833613/204800000000000000) := imul_nn (293268614683972507863/8192000000000000000) (7333446707920833613/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (574549/131072) (575659/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (4493/1024) (555/131072) (by norm_num) hx13
  have hc13r : (-1615157699/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3150025503/10000000000) := cos_encl2 _ (4493/1024) (isub (-1615157699/5000000000) (-3150025503/10000000000) (imul_py (-3190184751/10000000000) (-63803123/200000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-40130647/10000000000) (40130647/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9490993209/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9463891757/10000000000) := sin_encl2 _ (4493/1024) (iadd (-9490993209/10000000000) (-9463891757/10000000000) (imul_py (-1895496993/2000000000) (-9477400001/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-3377061/2500000000) (3377061/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1615157699/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3150025503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9490993209/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9463891757/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-421828089/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-407242153/5000000000) := imul_px (-421828089/5000000000) (-407242153/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1239373569/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-305878131/1250000000) := imul_px (-1239373569/5000000000) (-305878131/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-550139687/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1815810711/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (489885831/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (434722189/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2085865/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp106 rp107 h1 h2
  have hx14r : (3771773723701406323/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9431661013881925229/256000000000000000) := imul_nn (3771773723701406323/102400000000000000) (9431661013881925229/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1420243/262144) (1422637/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11105/2048) (1197/262144) (by norm_num) hx14
  have hc14r : (6483445833/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1310554369/2000000000) := cos_encl2 _ (11105/2048) (isub (6483445833/10000000000) (1310554369/2000000000) (imul_nn (3259037431/5000000000) (203691963/312500000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-34629029/10000000000) (34629029/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-761354937/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1510788823/2000000000) := sin_encl2 _ (11105/2048) (iadd (-761354937/1000000000) (-1510788823/2000000000) (imul_py (-3791893137/5000000000) (-7583707211/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-3720387/1250000000) (3720387/1250000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6483445833/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1310554369/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-761354937/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1510788823/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1612137883/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (205782733/1250000000) := imul_nn (1612137883/10000000000) (205782733/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-1912762457/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1878322081/10000000000) := imul_px (-1912762457/10000000000) (-1878322081/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-117684173/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-169548847/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-711438313/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1008877703/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2011339/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp109 rp110 h1 h2
  have hx15r : (309630335843316022327/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (302444778514604869/8000000000000000) := imul_nn (309630335843316022327/8192000000000000000) (302444778514604869/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (51147/524288) (55861/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (209/2048) (2357/524288) (by norm_num) hx15
  have hc15r : (9943292979/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1244069153/1250000000) := cos_encl2 _ (209/2048) (isub (9943292979/10000000000) (1244069153/1250000000) (imul_nn (9947872837/10000000000) (4973986683/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-2289929/5000000000) (2289929/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (608753/6250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (66466233/625000000) := sin_encl2 _ (209/2048) (iadd (608753/6250000) (66466233/625000000) (imul_nn (254681779/2500000000) (254684353/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-11180579/2500000000) (11180579/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9943292979/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1244069153/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (608753/6250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (66466233/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2384106273/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2411706861/10000000000) := imul_nn (2384106273/10000000000) (2411706861/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (29192177/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (257698007/10000000000) := imul_nn (29192177/1250000000) (257698007/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (56115169/312500000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1121079007/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-118933921/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-46948731/625000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1944037/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp112 rp113 h1 h2
  have hx16r : (158504738367311238877/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19817771039395791879/512000000000000000) := imul_nn (158504738367311238877/4096000000000000000) (19817771039395791879/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (130853/131072) (132059/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1027/1024) (603/131072) (by norm_num) hx16
  have hc16r : (5339505781/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (338570761/625000000) := cos_encl2 _ (1027/1024) (isub (5339505781/10000000000) (338570761/625000000) (imul_nn (134457263/250000000) (5378347437/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-38784739/10000000000) (38784739/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2101417611/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1691049221/2000000000) := sin_encl2 _ (1027/1024) (iadd (2101417611/2500000000) (1691049221/2000000000) (imul_nn (4215206833/5000000000) (8430502883/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-12371611/5000000000) (12371611/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5339505781/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (338570761/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2101417611/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1691049221/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (247483177/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (317269391/2500000000) := imul_nn (247483177/2000000000) (317269391/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (973995587/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1980819883/10000000000) := imul_nn (973995587/5000000000) (1980819883/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (3033101293/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1755617789/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (189662991/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1229640187/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1882869/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp115 rp116 h1 h2
  have hx17r : (80985278529812023003/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (81004402719936860601/2048000000000000000) := imul_nn (80985278529812023003/2048000000000000000) (81004402719936860601/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1934009/1048576) (1943879/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3787/2048) (4935/1048576) (by norm_num) hx17
  have hc17r : (-2792705371/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-540433919/2000000000) := cos_encl2 _ (3787/2048) (isub (-2792705371/10000000000) (-540433919/2000000000) (imul_py (-1373726349/5000000000) (-686855567/2500000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-45252673/10000000000) (45252673/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9602133443/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9628101061/10000000000) := sin_encl2 _ (3787/2048) (iadd (9602133443/10000000000) (9628101061/10000000000) (imul_nn (9615064007/10000000000) (9615170497/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-3232641/2500000000) (3232641/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2792705371/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-540433919/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9602133443/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9628101061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-63381461/1000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-303258381/5000000000) := imul_px (-63381461/1000000000) (-303258381/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (215525143/1000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (437026489/2000000000) := imul_nn (215525143/1000000000) (437026489/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (2399286683/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (90772463/312500000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1456951697/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (426846579/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (913481/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp118 rp119 h1 h2
  have hx18r : (41309554460308278311/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4131930946501742123/102400000000000000) := imul_nn (41309554460308278311/1024000000000000000) (4131930946501742123/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1385253/524288) (1390299/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5421/2048) (2523/524288) (by norm_num) hx18
  have hc18r : (-8824335169/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8778546111/10000000000) := cos_encl2 _ (5421/2048) (isub (-8824335169/10000000000) (-8778546111/10000000000) (imul_py (-2200372899/2500000000) (-2200347421/2500000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-22843573/10000000000) (22843573/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1176140601/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2394663581/5000000000) := sin_encl2 _ (5421/2048) (iadd (1176140601/2500000000) (2394663581/5000000000) (imul_nn (47469173/100000000) (2373486133/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-2647181/625000000) (2647181/625000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8824335169/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8778546111/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1176140601/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2394663581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1943683517/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1911886949/10000000000) := imul_px (-1943683517/10000000000) (-1911886949/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1024610607/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1054916443/10000000000) := imul_nn (1024610607/10000000000) (1054916443/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (227801583/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (992831867/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3938514001/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (178787563/400000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1775607/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (898075/4194304) := rpow_mid 19 (by norm_num) rp121 rp122 h1 h2
  have hx19r : (336658319560845659163/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10523056856671662947/256000000000000000) := imul_nn (336658319560845659163/8192000000000000000) (10523056856671662947/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (890469/262144) (893083/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6967/2048) (1307/262144) (by norm_num) hx19
  have hc19r : (-967605401/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1930054697/2000000000) := cos_encl2 _ (6967/2048) (isub (-967605401/1000000000) (-1930054697/2000000000) (imul_py (-9663223801/10000000000) (-4831551847/5000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-12830209/10000000000) (12830209/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1310762121/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-39455223/156250000) := sin_encl2 _ (6967/2048) (iadd (-1310762121/5000000000) (-39455223/156250000) (imul_py (-10293381/40000000) (-160832079/625000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-3011187/625000000) (3011187/625000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-967605401/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1930054697/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1310762121/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-39455223/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2071815063/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2042662281/10000000000) := imul_px (-2071815063/10000000000) (-2042662281/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-561314913/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-66811533/1250000000) := imul_px (-561314913/10000000000) (-66811533/1250000000) hp19 hs19 (by norm_num)
  have hS19 : (-1616211897/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-524915207/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (211074943/625000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3935196811/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (864111/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1748567/8388608) := rpow_mid 20 (by norm_num) rp124 rp125 h1 h2
  have hx20r : (342523040961234963513/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85650981433207774217/2048000000000000000) := imul_nn (342523040961234963513/8192000000000000000) (85650981433207774217/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4312465/1048576) (4322927/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8433/2048) (5231/1048576) (by norm_num) hx20
  have hc20r : (-1128806759/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5561320843/10000000000) := cos_encl2 _ (8433/2048) (isub (-1128806759/2000000000) (-5561320843/10000000000) (imul_py (-2801356089/5000000000) (-280132123/500000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-41321617/10000000000) (41321617/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8311042277/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2063759759/2500000000) := sin_encl2 _ (8433/2048) (iadd (-8311042277/10000000000) (-2063759759/2500000000) (imul_py (-258846631/312500000) (-8282989121/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-5590017/2000000000) (5590017/2000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1128806759/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5561320843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8311042277/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2063759759/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1176473051/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1145743969/10000000000) := imul_px (-1176473051/10000000000) (-1145743969/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-86619939/500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-850352053/5000000000) := imul_px (-86619939/500000000) (-850352053/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-698171237/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2195574383/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (411200077/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (446898541/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3368647/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3408953/16777216) := rpow_mid 21 (by norm_num) rp127 rp128 h1 h2
  have hx21r : (348101561961875310097/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (544037131356100207/12800000000000000) := imul_nn (348101561961875310097/8192000000000000000) (544037131356100207/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5026611/1048576) (5037261/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (2457/512) (5325/1048576) (by norm_num) hx21
  have hc21r : (406355371/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (91390899/1000000000) := cos_encl2 _ (2457/512) (isub (406355371/5000000000) (91390899/1000000000) (imul_nn (863304299/10000000000) (863315433/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-50593557/10000000000) (50593557/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-622940551/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9958151971/10000000000) := sin_encl2 _ (2457/512) (iadd (-622940551/625000000) (-9958151971/10000000000) (imul_py (-9962664627/10000000000) (-62265851/62500000) pt57.2 hd21.1 (by norm_num)) (imul_px (-4384189/10000000000) (4384189/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (406355371/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (91390899/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-622940551/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9958151971/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (81590879/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (3713933/200000000) := imul_nn (81590879/5000000000) (3713933/200000000) hp21 hc21 (by norm_num)
  have hi21 : (-1012599497/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1999467537/10000000000) := imul_px (-1012599497/5000000000) (-1999467537/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-262950319/1000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2009877733/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-190199343/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (14689073/625000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (821753/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3326947/16777216) := rpow_mid 22 (by norm_num) rp130 rp131 h1 h2
  have hx22r : (353420520989521956701/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (88375994783993258883/2048000000000000000) := imul_nn (353420520989521956701/8192000000000000000) (88375994783993258883/2048000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2853719/524288) (2859177/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5579/1024) (2729/524288) (by norm_num) hx22
  have hc22r : (6673523897/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6750782109/10000000000) := cos_encl2 _ (5579/1024) (isub (6673523897/10000000000) (6750782109/10000000000) (imul_nn (3356053769/5000000000) (1678049617/2500000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-38583641/10000000000) (38583641/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-930940171/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-737754489/1000000000) := sin_encl2 _ (5579/1024) (iadd (-930940171/1250000000) (-737754489/1000000000) (imul_py (-3706291669/5000000000) (-185312073/250000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-3493803/1000000000) (3493803/1000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6673523897/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6750782109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-930940171/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-737754489/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (653742347/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1338690179/10000000000) := imul_nn (653742347/5000000000) (1338690179/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-295370923/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1445417319/10000000000) := imul_px (-295370923/2000000000) (-1445417319/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-20656539/156250000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-335593777/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1857253301/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1210392151/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (401357/2097152) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1625215/8388608) := rpow_mid 23 (by norm_num) rp133 rp134 h1 h2
  have hx23r : (179251501083291644711/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (89646915127655973777/2048000000000000000) := imul_nn (179251501083291644711/4096000000000000000) (89646915127655973777/2048000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1589499/262144) (1592325/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12429/2048) (1413/262144) (by norm_num) hx23
  have hc23r : (1219946007/1250000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1956527961/2000000000) := cos_encl2 _ (12429/2048) (isub (1219946007/1250000000) (1956527961/2000000000) (imul_nn (9771032957/10000000000) (1221396863/1250000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-11464901/10000000000) (11464901/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2179671089/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-414860731/2000000000) := sin_encl2 _ (12429/2048) (iadd (-2179671089/10000000000) (-414860731/2000000000) (imul_py (-1063501411/5000000000) (-1063485961/5000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-52668267/10000000000) (52668267/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (1219946007/1250000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (1956527961/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2179671089/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-414860731/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1867804983/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (947647867/5000000000) := imul_nn (1867804983/10000000000) (947647867/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-422291059/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-396984239/10000000000) := imul_px (-422291059/10000000000) (-396984239/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (545786487/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (61205409/500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-56988609/250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-160737639/1000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (784899/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (794705/4194304) := rpow_mid 24 (by norm_num) rp136 rp137 h1 h2
  have hx24r : (363369140800385053337/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (90863737063503770213/2048000000000000000) := imul_nn (363369140800385053337/8192000000000000000) (90863737063503770213/2048000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (196093/524288) (201731/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (777/2048) (2819/524288) (by norm_num) hx24
  have hc24r : (9268842713/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (290900123/312500000) := cos_encl2 _ (777/2048) (isub (9268842713/10000000000) (290900123/312500000) (imul_nn (2322189047/2500000000) (9288890461/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-796539/400000000) (796539/400000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (3653583051/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1876762947/5000000000) := sin_encl2 _ (777/2048) (iadd (3653583051/10000000000) (1876762947/5000000000) (imul_nn (462940963/1250000000) (3703581241/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-49944653/10000000000) (49944653/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9268842713/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (290900123/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (3653583051/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1876762947/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (867260143/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1763761767/10000000000) := imul_nn (867260143/5000000000) (1763761767/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (683711453/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (711189699/10000000000) := imul_nn (683711453/10000000000) (711189699/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2280306773/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (2987869947/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1595832907/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-896186691/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-355976693/2500000000) (-33681289/312500000) hM hS24 (by norm_num)
  have e2 := imul_px (-1113927213/500000000) (-12508215049/10000000000) hT hI24 (by norm_num)
  have e3 := icmul (2601780429/625000000) (5291285301/1250000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (2240754479/1250000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (28744266111/10000000000) := iadd (2240754479/1250000000) (28744266111/10000000000) (iadd (-2962806379/1250000000) (-13586016297/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1989161953/625000000) (10428001667/2500000000) hT hS24 (by norm_num)
  have f2 := imul_nx (5294853/125000000) (19012853/250000000) hM hI24 (by norm_num)
  have f3 := icmul (2051134359/1250000000) (2133569097/1250000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (109355659/78125000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (6219835889/2500000000) := isub (109355659/78125000) (6219835889/2500000000) (isub (3883259641/1250000000) (10322104607/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (67/128) ≤ σ ∧ σ ≤ (135/256) := ⟨h1, h2⟩
  have h2s : (3/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-420271359/5000000000) (-819831853/10000000000) hM hr24 (by norm_num)
  have u2 := imul_nn (1192833197/1250000000) (4964263839/5000000000) hT hi24 (by norm_num)
  have hY := iadd (4351061429/5000000000) (364347833/400000000) u1 u2 (by norm_num)
  have v1 := imul_nn (378265087/156250000) (24622906583/10000000000) hT hr24 (by norm_num)
  have v2 := imul_py (-338926341/10000000000) (-323160491/10000000000) hM hi24 (by norm_num)
  have hYI := isub (24532126059/10000000000) (6240458231/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-2513122559/10000000000) (-1237030029/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-487863636613/2500000000) (-3120792557/16000000) hm hsq (by norm_num)
  have hwi := imul_nn (3271207809/5000000000) (7634620667/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-86047522977/2500000000) (-338317374907/10000000000) hw hr24 (by norm_num)
  have g2 := imul_nn (6989257/156250000) (271483179/5000000000) hwi hi24 (by norm_num)
  have hZ := iadd (-17187138973/500000000) (-337774408549/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (56739763/500000000) (336641301/2500000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-138785437151/10000000000) (-133357600853/10000000000) hw hi24 (by norm_num)
  have hZI := isub (134492396113/10000000000) (28026400471/2000000000) g3 g4 (by norm_num)
  have hPR2 : (12178136601/10000000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (37152603/16000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (123974711/625000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (654992499/500000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (12178136601/10000000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (123974711/625000000)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 24 σ t (67/128) (135/256) (28591/2048) (794705/4194304) (12178136601/10000000000) (123974711/625000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (135/256) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (57155/4096) ≤ t) (h4 : t ≤ (28591/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57155/4096) ≤ t ∧ t ≤ (28591/2048) := ⟨h3, h4⟩
  have hM : (-121/256) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11640555/16777216) := rpow_mid 2 (by norm_num) rp153 rp154 h1 h2
  have hx2r : (3961682710485044517/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9908885519707402447/1024000000000000000) := imul_nn (3961682710485044517/409600000000000000) (9908885519707402447/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3553377/1048576) (3558303/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6945/2048) (2463/1048576) (by norm_num) hx2
  have hc2r : (-9696109451/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1936896399/2000000000) := cos_encl2 _ (6945/2048) (isub (-9696109451/10000000000) (-1936896399/2000000000) (imul_py (-969030909/1000000000) (-2422570589/2500000000) pt230.1 hd2.1 (by norm_num)) (imul_nx (-5800361/10000000000) (5800361/10000000000) pt230.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2492156177/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2446626231/10000000000) := sin_encl2 _ (6945/2048) (iadd (-2492156177/10000000000) (-2446626231/10000000000) (imul_py (-2469394611/10000000000) (-2469387797/10000000000) pt230.2 hd2.1 (by norm_num)) (imul_nx (-11380783/5000000000) (11380783/5000000000) pt230.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9696109451/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1936896399/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2492156177/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2446626231/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-672746273/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-167530593/250000000) := imul_px (-672746273/1000000000) (-167530593/250000000) hp2 hc2 (by norm_num)
  have hi2 : (-216141947/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1692954743/10000000000) := imul_px (-216141947/1250000000) (-1692954743/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (327253727/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (82469407/250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-216141947/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1692954743/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9399681/16777216) := rpow_mid 3 (by norm_num) rp155 rp156 h1 h2
  have hx3r : (6279118535877255859/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31410423945335350409/2048000000000000000) := imul_nn (6279118535877255859/409600000000000000) (31410423945335350409/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1448831/524288) (1452673/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5667/2048) (1921/524288) (by norm_num) hx3
  have hc3r : (-4660149737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2323357583/2500000000) := cos_encl2 _ (5667/2048) (isub (-4660149737/5000000000) (-2323357583/2500000000) (imul_py (-465344807/500000000) (-4653416833/5000000000) pt231.1 hd3.1 (by norm_num)) (imul_px (-6701667/5000000000) (6701667/5000000000) pt231.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1811986633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3692199071/10000000000) := sin_encl2 _ (5667/2048) (iadd (1811986633/5000000000) (3692199071/10000000000) (imul_nn (365807389/1000000000) (3658098447/10000000000) pt231.2 hd3.1 (by norm_num)) (imul_nx (-2131289/625000000) (2131289/625000000) pt231.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4660149737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2323357583/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1811986633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3692199071/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1044366859/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5184480839/10000000000) := imul_px (-1044366859/2000000000) (-5184480839/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2021688363/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (206860861/1000000000) := imul_nn (2021688363/10000000000) (206860861/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-77971881/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1885704559/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (292552787/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (375653867/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8076579/16777216) := rpow_mid 4 (by norm_num) rp157 rp158 h1 h2
  have hx4r : (7923365420975404449/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1981777103940211049/102400000000000000) := imul_nn (7923365420975404449/409600000000000000) (1981777103940211049/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (259159/524288) (264105/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (511/1024) (2473/524288) (by norm_num) hx4
  have hc4r : (1094729023/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (550192299/625000000) := cos_encl2 _ (511/1024) (isub (1094729023/1250000000) (550192299/625000000) (imul_nn (2195101411/2500000000) (2195125831/2500000000) pt232.1 hd4.1 (by norm_num)) (imul_px (-1128673/500000000) (1128673/500000000) pt232.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4744213199/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4827099481/10000000000) := sin_encl2 _ (511/1024) (iadd (4744213199/10000000000) (4827099481/10000000000) (imul_nn (119640743/250000000) (59821037/125000000) pt232.2 hd4.1 (by norm_num)) (imul_px (-41416521/10000000000) (41416521/10000000000) pt232.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1094729023/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (550192299/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4744213199/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4827099481/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4193263089/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2118907723/5000000000) := imul_nn (4193263089/10000000000) (2118907723/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2271536343/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1161886761/5000000000) := imul_nn (2271536343/10000000000) (1161886761/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (140247879/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2352110887/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (256408913/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2699427389/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7179969/16777216) := rpow_mid 5 (by norm_num) rp159 rp160 h1 h2
  have hx5r : (18397484777023531977/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4601543935442879909/204800000000000000) := imul_nn (18397484777023531977/819200000000000000) (4601543935442879909/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1891793/524288) (1897519/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7401/2048) (2863/524288) (by norm_num) hx5
  have hc5r : (-8930639849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1776166667/2000000000) := cos_encl2 _ (7401/2048) (isub (-8930639849/10000000000) (-1776166667/2000000000) (imul_py (-1781160597/2000000000) (-8905670199/10000000000) pt233.1 hd5.1 (by norm_num)) (imul_nx (-97019/39062500) (97019/39062500) pt233.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2298446363/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4499560377/10000000000) := sin_encl2 _ (7401/2048) (iadd (-2298446363/5000000000) (-4499560377/10000000000) (imul_py (-4548260459/10000000000) (-1137048161/2500000000) pt233.2 hd5.1 (by norm_num)) (imul_nx (-48632267/10000000000) (48632267/10000000000) pt233.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8930639849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1776166667/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2298446363/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4499560377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3821952181/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3776815169/10000000000) := imul_px (-3821952181/10000000000) (-3776815169/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1967283921/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1913560051/10000000000) := imul_px (-1967283921/10000000000) (-1913560051/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1577986117/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-712352141/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (596805209/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (392933669/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6521791/16777216) := rpow_mid 6 (by norm_num) rp161 rp162 h1 h2
  have hx6r : (20481602492735220151/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10245638996944953299/409600000000000000) := imul_nn (20481602492735220151/819200000000000000) (10245638996944953299/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (201595/32768) (201989/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (3153/512) (197/32768) (by norm_num) hx6
  have hc6r : (247858131/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4964746611/5000000000) := cos_encl2 _ (3153/512) (isub (247858131/250000000) (4964746611/5000000000) (imul_nn (1240227447/1250000000) (4960999443/5000000000) pt234.1 hd6.1 (by norm_num)) (imul_nx (-117099/156250000) (117099/156250000) pt234.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-326555309/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1186897327/10000000000) := sin_encl2 _ (3153/512) (iadd (-326555309/2500000000) (-1186897327/10000000000) (imul_py (-623285273/5000000000) (-1246548017/10000000000) pt234.2 hd6.1 (by norm_num)) (imul_px (-5965069/1000000000) (5965069/1000000000) pt234.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (247858131/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4964746611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-326555309/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1186897327/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (239193941/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3859882327/10000000000) := imul_nn (239193941/625000000) (3859882327/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-253883061/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-22908157/500000000) := imul_px (-253883061/5000000000) (-22908157/500000000) hp6 hs6 (by norm_num)
  have hS6 : (2249116939/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (487035609/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (89039087/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (163852099/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (93947/262144) := rpow_mid 7 (by norm_num) rp163 rp164 h1 h2
  have hx7r : (22243698913840606349/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13908879267916482141/512000000000000000) := imul_nn (22243698913840606349/819200000000000000) (13908879267916482141/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1059171/524288) (1066141/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4151/2048) (3485/524288) (by norm_num) hx7
  have hc7r : (-4463811957/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4344359807/10000000000) := cos_encl2 _ (4151/2048) (isub (-4463811957/10000000000) (-4344359807/10000000000) (imul_py (-4404134531/10000000000) (-4404037233/10000000000) pt235.1 hd7.1 (by norm_num)) (imul_px (-29838713/5000000000) (29838713/5000000000) pt235.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1789695521/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4503612741/5000000000) := sin_encl2 _ (4151/2048) (iadd (1789695521/2000000000) (4503612741/5000000000) (imul_nn (2244438093/2500000000) (1795590143/2000000000) pt235.2 hd7.1 (by norm_num)) (imul_nx (-29274767/10000000000) (29274767/10000000000) pt235.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4463811957/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4344359807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1789695521/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4503612741/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1599738091/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-48285559/312500000) := imul_px (-1599738091/10000000000) (-48285559/312500000) hp7 hc7 (by norm_num)
  have hi7 : (198916417/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (161400187/500000000) := imul_nn (198916417/625000000) (161400187/500000000) hp7 hs7 (by norm_num)
  have hS7 : (20293089/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (890040157/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3271701759/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1777853969/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2801891/8388608) := rpow_mid 8 (by norm_num) rp165 rp166 h1 h2
  have hx8r : (23770096262931517331/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59453313118193665657/2048000000000000000) := imul_nn (23770096262931517331/819200000000000000) (59453313118193665657/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4071695/1048576) (4086513/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7967/2048) (7409/1048576) (by norm_num) hx8
  have hc8r : (-7374892873/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1819633631/2500000000) := cos_encl2 _ (7967/2048) (isub (-7374892873/10000000000) (-1819633631/2500000000) (imul_py (-7326805147/10000000000) (-29306489/40000000) pt236.1 hd8.1 (by norm_num)) (imul_nx (-24043863/5000000000) (24043863/5000000000) pt236.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-685749701/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3376894017/5000000000) := sin_encl2 _ (7967/2048) (iadd (-685749701/1000000000) (-3376894017/5000000000) (imul_py (-6805727467/10000000000) (-6805557577/10000000000) pt236.2 hd8.1 (by norm_num)) (imul_nx (-51769543/10000000000) (51769543/10000000000) pt236.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7374892873/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1819633631/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-685749701/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3376894017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-615824639/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2411444143/10000000000) := imul_px (-615824639/2500000000) (-2411444143/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2290482421/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1118795449/5000000000) := imul_px (-2290482421/10000000000) (-1118795449/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-453479927/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-760701993/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (490609669/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (16476463/125000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1316577/4194304) := rpow_mid 9 (by norm_num) rp167 rp168 h1 h2
  have hx9r : (6279118535879907851/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62820847890645340601/2048000000000000000) := imul_nn (6279118535879907851/204800000000000000) (62820847890645340601/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5795325/1048576) (5810691/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5667/1024) (7683/1048576) (by norm_num) hx9
  have hc9r : (5682481/7812500) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7373554033/10000000000) := cos_encl2 _ (5667/1024) (isub (5682481/7812500) (7373554033/10000000000) (imul_nn (7323466561/10000000000) (457728947/625000000) pt237.1 hd9.1 (by norm_num)) (imul_nx (-49890881/10000000000) (49890881/10000000000) pt237.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6862769527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3377632309/5000000000) := sin_encl2 _ (5667/1024) (iadd (-6862769527/10000000000) (-3377632309/5000000000) (imul_py (-3404554231/5000000000) (-6808925683/10000000000) pt237.2 hd9.1 (by norm_num)) (imul_px (-10732213/2000000000) (10732213/2000000000) pt237.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5682481/7812500) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7373554033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6862769527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3377632309/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (141477181/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2314532197/10000000000) := imul_nn (141477181/625000000) (2314532197/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-215419877/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-4204659/20000000) := imul_px (-215419877/1000000000) (-4204659/20000000) hp9 hs9 (by norm_num)
  have hS9 : (112428797/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (793128211/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-146622429/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-39210623/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2490843/8388608) := rpow_mid 10 (by norm_num) rp169 rp170 h1 h2
  have hx10r : (2632085019800424041/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32916605196909136179/1024000000000000000) := imul_nn (2632085019800424041/81920000000000000) (32916605196909136179/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (374349/524288) (382387/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (739/1024) (4019/524288) (by norm_num) hx10
  have hc10r : (7456107779/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7557613837/10000000000) := cos_encl2 _ (739/1024) (isub (7456107779/10000000000) (7557613837/10000000000) (imul_nn (3753375263/5000000000) (750697109/1000000000) pt238.1 hd10.1 (by norm_num)) (imul_px (-50642747/10000000000) (50642747/10000000000) pt238.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6548725599/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6664011093/10000000000) := sin_encl2 _ (739/1024) (iadd (6548725599/10000000000) (6664011093/10000000000) (imul_nn (6606271293/10000000000) (6606465399/10000000000) pt238.2 hd10.1 (by norm_num)) (imul_px (-28772847/5000000000) (28772847/5000000000) pt238.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7456107779/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7557613837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6548725599/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6664011093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2194127789/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1122047277/5000000000) := imul_nn (2194127789/10000000000) (1122047277/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (120444383/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1978755639/10000000000) := imul_nn (120444383/625000000) (1978755639/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2643842977/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (607444553/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (94266337/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1194543179/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4737489/16777216) := rpow_mid 11 (by norm_num) rp171 rp172 h1 h2
  have hx11r : (13705170431673734027/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68558223744603728433/2048000000000000000) := imul_nn (13705170431673734027/409600000000000000) (68558223744603728433/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2143017/1048576) (2159831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2101/1024) (8407/1048576) (by norm_num) hx11
  have hc11r : (-4697397493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4555089713/10000000000) := cos_encl2 _ (2101/1024) (isub (-4697397493/10000000000) (-4555089713/10000000000) (imul_py (-92526359/200000000) (-578271157/1250000000) pt239.1 hd11.1 (by norm_num)) (imul_px (-71079543/10000000000) (71079543/10000000000) pt239.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1765625711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4451298439/5000000000) := sin_encl2 _ (2101/1024) (iadd (1765625711/2000000000) (4451298439/5000000000) (imul_nn (1773044049/2000000000) (2216376297/2500000000) pt239.2 hd11.1 (by norm_num)) (imul_nx (-3709169/1000000000) (3709169/1000000000) pt239.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4697397493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4555089713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1765625711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4451298439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-663216977/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1274256433/10000000000) := imul_px (-663216977/5000000000) (-1274256433/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (617402747/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2513882803/10000000000) := imul_nn (617402747/2500000000) (2513882803/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1317409023/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (440741583/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (805935421/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1854212991/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2262511/8388608) := rpow_mid 12 (by norm_num) rp173 rp174 h1 h2
  have hx12r : (28404967913715917153/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (71045966024114239763/2048000000000000000) := imul_nn (28404967913715917153/819200000000000000) (71045966024114239763/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3415981/1048576) (3433555/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6689/2048) (8787/1048576) (by norm_num) hx12
  have hc12r : (-4966490497/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1238977123/1250000000) := cos_encl2 _ (6689/2048) (isub (-4966490497/5000000000) (-1238977123/1250000000) (imul_py (-9922573189/10000000000) (-9922224789/10000000000) pt240.1 hd12.1 (by norm_num)) (imul_nx (-2081561/2000000000) (2081561/2000000000) pt240.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1325141401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1158796729/10000000000) := sin_encl2 _ (6689/2048) (iadd (-1325141401/10000000000) (-1158796729/10000000000) (imul_py (-124199087/1000000000) (-62097363/500000000) pt240.2 hd12.1 (by norm_num)) (imul_nx (-83150531/10000000000) (83150531/10000000000) pt240.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4966490497/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1238977123/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1325141401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1158796729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2679047437/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-661878063/2500000000) := imul_px (-2679047437/10000000000) (-661878063/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-178703487/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-154761157/5000000000) := imul_px (-178703487/5000000000) (-154761157/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-680819207/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1382103/15625000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (286633471/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (849725917/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4337995/16777216) := rpow_mid 13 (by norm_num) rp175 rp176 h1 h2
  have hx13r : (29319936105132107169/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7333446707920833613/204800000000000000) := imul_nn (29319936105132107169/819200000000000000) (7333446707920833613/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1146795/262144) (1151317/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8977/2048) (2261/262144) (by norm_num) hx13
  have hc13r : (-3313424807/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-630012163/2000000000) := cos_encl2 _ (8977/2048) (isub (-3313424807/10000000000) (-630012163/2000000000) (imul_py (-807950729/2500000000) (-1615841353/5000000000) pt241.1 hd13.1 (by norm_num)) (imul_nx (-81621891/10000000000) (81621891/10000000000) pt241.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9491248529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4717573867/5000000000) := sin_encl2 _ (8977/2048) (iadd (-9491248529/10000000000) (-4717573867/5000000000) (imul_py (-946337413/1000000000) (-9463022133/10000000000) pt241.2 hd13.1 (by norm_num)) (imul_nx (-27874399/10000000000) (27874399/10000000000) pt241.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3313424807/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-630012163/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9491248529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4717573867/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-856734529/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-403186821/5000000000) := imul_px (-856734529/10000000000) (-403186821/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-613525341/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2415272243/10000000000) := imul_px (-613525341/2500000000) (-2415272243/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2218372943/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-845459781/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (206116673/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (39345257/400000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4171735/16777216) := rpow_mid 14 (by norm_num) rp177 rp178 h1 h2
  have hx14r : (377088304185266149/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9431661013881925229/256000000000000000) := imul_nn (377088304185266149/10240000000000000) (9431661013881925229/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1417963/262144) (1422613/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (1387/256) (2325/262144) (by norm_num) hx14
  have hc14r : (3208491223/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3276134049/5000000000) := cos_encl2 _ (1387/256) (isub (3208491223/5000000000) (3276134049/5000000000) (imul_nn (1296899549/2000000000) (6484752799/10000000000) pt242.1 hd14.1 (by norm_num)) (imul_nx (-67515299/10000000000) (67515299/10000000000) pt242.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3834935759/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1888635837/2500000000) := sin_encl2 _ (1387/256) (iadd (-3834935759/5000000000) (-1888635837/2500000000) (imul_py (-1522471427/2000000000) (-7612057731/10000000000) pt242.2 hd14.1 (by norm_num)) (imul_px (-57514383/10000000000) (57514383/10000000000) pt242.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3208491223/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3276134049/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3834935759/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1888635837/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1579246973/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1629252801/10000000000) := imul_nn (1579246973/10000000000) (1629252801/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1907150237/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-929602801/5000000000) := imul_px (-1907150237/10000000000) (-929602801/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-63912597/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-61666761/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1494916891/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-875574177/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4022683/16777216) := rpow_mid 15 (by norm_num) rp179 rp180 h1 h2
  have hx15r : (30955721848788628801/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (302444778514604869/8000000000000000) := imul_nn (30955721848788628801/819200000000000000) (302444778514604869/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (92935/1048576) (111865/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (25/256) (9465/1048576) (by norm_num) hx15
  have hc15r : (9943147753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2490288783/2500000000) := cos_encl2 _ (25/256) (isub (9943147753/10000000000) (2490288783/2500000000) (imul_nn (9951948717/10000000000) (1244044271/1250000000) pt243.1 hd15.1 (by norm_num)) (imul_px (-2200241/2500000000) (2200241/2500000000) pt243.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (177027223/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (532423117/5000000000) := sin_encl2 _ (25/256) (iadd (177027223/2000000000) (532423117/5000000000) (imul_nn (974971313/10000000000) (243752759/2500000000) pt243.2 hd15.1 (by norm_num)) (imul_px (-44917599/5000000000) (44917599/5000000000) pt243.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9943147753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2490288783/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (177027223/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (532423117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (58974621/250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (298549007/1250000000) := imul_nn (58974621/250000000) (298549007/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (104998071/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (63829703/2500000000) := imul_nn (104998071/5000000000) (63829703/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (171985887/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (465345059/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1284920749/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-124051073/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3888079/16777216) := rpow_mid 16 (by norm_num) rp181 rp182 h1 h2
  have hx16r : (15846730841956101451/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19817771039395791879/512000000000000000) := imul_nn (15846730841956101451/409600000000000000) (19817771039395791879/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (518621/524288) (528419/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2045/2048) (4899/524288) (by norm_num) hx16
  have hc16r : (5336553219/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5493897353/10000000000) := cos_encl2 _ (2045/2048) (isub (5336553219/10000000000) (5493897353/10000000000) (imul_nn (5415107079/10000000000) (5415343493/10000000000) pt244.1 hd16.1 (by norm_num)) (imul_px (-3927693/500000000) (3927693/500000000) pt244.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8355817713/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2114346939/2500000000) := sin_encl2 _ (2045/2048) (iadd (8355817713/10000000000) (2114346939/2500000000) (imul_nn (840641923/1000000000) (8406786239/10000000000) pt244.2 hd16.1 (by norm_num)) (imul_px (-50601517/10000000000) (50601517/10000000000) pt244.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5336553219/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5493897353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8355817713/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2114346939/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (152926169/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1273197349/10000000000) := imul_nn (152926169/1250000000) (1273197349/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (957789149/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (979989521/5000000000) := imul_nn (957789149/5000000000) (979989521/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (1471634111/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (899980661/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (630657549/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1339723677/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3765743/16777216) := rpow_mid 17 (by norm_num) rp183 rp184 h1 h2
  have hx17r : (8096615433973964989/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (81004402719936860601/2048000000000000000) := imul_nn (8096615433973964989/204800000000000000) (81004402719936860601/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (962141/524288) (972195/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1889/1024) (5027/524288) (by norm_num) hx17
  have hc17r : (-2797479591/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-653185083/2500000000) := cos_encl2 _ (1889/1024) (isub (-2797479591/10000000000) (-653185083/2500000000) (imul_py (-2705172137/10000000000) (-1352523893/5000000000) pt245.1 hd17.1 (by norm_num)) (imul_px (-46153727/5000000000) (46153727/5000000000) pt245.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4800385501/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (386123569/400000000) := sin_encl2 _ (1889/1024) (iadd (4800385501/5000000000) (386123569/400000000) (imul_nn (4813354423/5000000000) (9627151381/10000000000) pt245.2 hd17.1 (by norm_num)) (imul_nx (-6484461/2500000000) (6484461/2500000000) pt245.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2797479591/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-653185083/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4800385501/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (386123569/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-627910447/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-72498659/1250000000) := imul_px (-627910447/10000000000) (-72498659/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (426245511/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (541672903/2500000000) := imul_nn (426245511/2000000000) (541672903/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (92614311/400000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (754983343/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (172617819/625000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3506415289/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3653929/16777216) := rpow_mid 18 (by norm_num) rp185 rp186 h1 h2
  have hx18r : (4129979945562538193/102400000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4131930946501742123/102400000000000000) := imul_nn (4129979945562538193/102400000000000000) (4131930946501742123/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1380133/524288) (1390299/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5411/2048) (5083/524288) (by norm_num) hx18
  have hc18r : (-2206161611/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8731357387/10000000000) := cos_encl2 _ (5411/2048) (isub (-2206161611/2500000000) (-8731357387/10000000000) (imul_py (-8778208191/10000000000) (-219444891/250000000) pt246.1 hd18.1 (by norm_num)) (imul_px (-46438253/10000000000) (46438253/10000000000) pt246.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4704561233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (974999347/2000000000) := sin_encl2 _ (5411/2048) (iadd (4704561233/10000000000) (974999347/2000000000) (imul_nn (1197416607/2500000000) (239494577/500000000) pt246.2 hd18.1 (by norm_num)) (imul_nx (-17021039/2000000000) (17021039/2000000000) pt246.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2206161611/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8731357387/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4704561233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (974999347/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-192192981/1000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-18802601/100000000) := imul_px (-192192981/1000000000) (-18802601/100000000) hp18 hc18 (by norm_num)
  have hi18 : (1013106941/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1061731097/10000000000) := imul_nn (1013106941/10000000000) (1061731097/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (78685593/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (142459159/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (754998409/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2284073193/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3551219/16777216) := rpow_mid 19 (by norm_num) rp187 rp188 h1 h2
  have hx19r : (33657881970840819069/819200000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10523056856671662947/256000000000000000) := imul_nn (33657881970840819069/819200000000000000) (10523056856671662947/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (887925/262144) (893067/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6957/2048) (2571/262144) (by norm_num) hx19
  have hc19r : (-9700448969/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4825216561/5000000000) := cos_encl2 _ (6957/2048) (isub (-9700448969/10000000000) (-4825216561/5000000000) (imul_py (-9675673719/10000000000) (-2418802093/2500000000) pt247.1 hd19.1 (by norm_num)) (imul_nx (-99101/40000000) (99101/40000000) pt247.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-131051303/500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-607778637/2500000000) := sin_encl2 _ (6957/2048) (iadd (-131051303/500000000) (-607778637/2500000000) (imul_py (-2526131051/10000000000) (-2526009557/10000000000) pt247.2 hd19.1 (by norm_num)) (imul_nx (-94895009/10000000000) (94895009/10000000000) pt247.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9700448969/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4825216561/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-131051303/500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-607778637/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2053285759/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2019336191/10000000000) := imul_px (-2053285759/10000000000) (-2019336191/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-554790351/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-508706451/10000000000) := imul_px (-554790351/10000000000) (-508706451/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-829928897/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-879662919/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1610100847/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (811887987/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (427029/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3456449/16777216) := rpow_mid 20 (by norm_num) rp189 rp190 h1 h2
  have hx20r : (34244215618984903119/819200000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85650981433207774217/2048000000000000000) := imul_nn (34244215618984903119/819200000000000000) (85650981433207774217/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4302207/1048576) (4322945/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8423/2048) (10369/1048576) (by norm_num) hx20
  have hc20r : (-5724727107/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2780588507/5000000000) := cos_encl2 _ (8423/2048) (isub (-5724727107/10000000000) (-2780588507/5000000000) (imul_py (-2821545007/5000000000) (-5642814107/10000000000) pt248.1 hd20.1 (by norm_num)) (imul_nx (-81637093/10000000000) (81637093/10000000000) pt248.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8311439103/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8199430387/10000000000) := sin_encl2 _ (8423/2048) (iadd (-8311439103/10000000000) (-8199430387/10000000000) (imul_py (-4127818283/5000000000) (-2063808231/2500000000) pt248.2 hd20.1 (by norm_num)) (imul_nx (-55802537/10000000000) (55802537/10000000000) pt248.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5724727107/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2780588507/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8311439103/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8199430387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-589705327/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-566192593/5000000000) := imul_px (-589705327/5000000000) (-566192593/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-428081533/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1669595031/10000000000) := imul_px (-428081533/2500000000) (-1669595031/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-88727139/312500000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-402409621/2000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (753937781/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (298730613/1250000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1664411/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (842163/4194304) := rpow_mid 21 (by norm_num) rp191 rp192 h1 h2
  have hx21r : (34801935985605680311/819200000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (544037131356100207/12800000000000000) := imul_nn (34801935985605680311/819200000000000000) (544037131356100207/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5016089/1048576) (5037543/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4909/1024) (10727/1048576) (by norm_num) hx21
  have hc21r : (712656271/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (916620121/10000000000) := cos_encl2 _ (4909/1024) (isub (712656271/10000000000) (916620121/10000000000) (imul_nn (814616881/10000000000) (814659511/10000000000) pt249.1 hd21.1 (by norm_num)) (imul_nx (-10196061/1000000000) (10196061/1000000000) pt249.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4987547637/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9957905701/10000000000) := sin_encl2 _ (4909/1024) (iadd (-4987547637/5000000000) (-9957905701/10000000000) (imul_py (-4983380627/5000000000) (-9966239721/10000000000) pt249.2 hd21.1 (by norm_num)) (imul_px (-416701/500000000) (416701/500000000) pt249.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (712656271/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (916620121/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4987547637/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9957905701/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (1104691/78125000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (36809137/2000000000) := imul_nn (1104691/78125000) (36809137/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1001436253/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1975780461/10000000000) := imul_px (-1001436253/5000000000) (-1975780461/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-674467/2500000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-91400121/500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-30937309/625000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (414064443/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1623781/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3287017/16777216) := rpow_mid 22 (by norm_num) rp193 rp194 h1 h2
  have hx22r : (35333706284328130763/819200000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (88375994783993258883/2048000000000000000) := imul_nn (35333706284328130763/819200000000000000) (88375994783993258883/2048000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2848197/524288) (2859067/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11147/2048) (5435/524288) (by norm_num) hx22
  have hc22r : (412169683/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (42184393/62500000) := cos_encl2 _ (11147/2048) (isub (412169683/625000000) (42184393/62500000) (imul_nn (6671929647/10000000000) (6672288161/10000000000) pt250.1 hd22.1 (by norm_num)) (imul_nx (-77214719/10000000000) (77214719/10000000000) pt250.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1879423991/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3689479997/5000000000) := sin_encl2 _ (11147/2048) (iadd (-1879423991/2500000000) (-3689479997/5000000000) (imul_py (-744852809/1000000000) (-1862031967/2500000000) pt250.2 hd22.1 (by norm_num)) (imul_px (-34583937/5000000000) (34583937/5000000000) pt250.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (412169683/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (42184393/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1879423991/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3689479997/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1276537513/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (661186299/5000000000) := imul_nn (1276537513/10000000000) (661186299/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-471321/3200000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-714171829/5000000000) := imul_px (-471321/3200000) (-714171829/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1421330487/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-252814911/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1967875069/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-202855843/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1585885/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3210861/16777216) := rpow_mid 23 (by norm_num) rp195 rp196 h1 h2
  have hx23r : (17920917191137661393/409600000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (89646915127655973777/2048000000000000000) := imul_nn (17920917191137661393/409600000000000000) (89646915127655973777/2048000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6347159/1048576) (6368873/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (6209/1024) (10857/1048576) (by norm_num) hx23
  have hc23r : (9736520381/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4891087921/5000000000) := cos_encl2 _ (6209/1024) (isub (9736520381/10000000000) (4891087921/5000000000) (imul_nn (4879543269/5000000000) (1951921937/2000000000) pt251.1 hd23.1 (by norm_num)) (imul_nx (-22566157/10000000000) (22566157/10000000000) pt251.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-570126299/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2078285549/10000000000) := sin_encl2 _ (6209/1024) (iadd (-570126299/2500000000) (-2078285549/10000000000) (imul_py (-1089726893/5000000000) (-2179336959/10000000000) pt251.2 hd23.1 (by norm_num)) (imul_px (-10105141/1000000000) (10105141/1000000000) pt251.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9736520381/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4891087921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-570126299/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2078285549/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1840710833/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1872134621/10000000000) := imul_nn (1840710833/10000000000) (1872134621/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-436448169/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-78580901/2000000000) := imul_px (-436448169/10000000000) (-78580901/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (209690173/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1366504799/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1202161619/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-35179593/250000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3100861/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3139601/16777216) := rpow_mid 24 (by norm_num) rp197 rp198 h1 h2
  have hx24r : (36328333334696568431/819200000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (90863737063503770213/2048000000000000000) := imul_nn (36328333334696568431/819200000000000000) (90863737063503770213/2048000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (47685/131072) (50491/131072) hx24r (by norm_num)
  have hd24 := dtrig _ (767/2048) (1403/131072) (by norm_num) hx24
  have hc24r : (9267173053/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1168252609/1250000000) := cos_encl2 _ (767/2048) (isub (9267173053/10000000000) (1168252609/1250000000) (imul_nn (74450643/80000000) (186137271/200000000) pt252.1 hd24.1 (by norm_num)) (imul_px (-19578661/5000000000) (19578661/5000000000) pt252.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (444793843/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1878901203/5000000000) := sin_encl2 _ (767/2048) (iadd (444793843/1250000000) (1878901203/5000000000) (imul_nn (3657971789/10000000000) (3658181361/10000000000) pt252.2 hd24.1 (by norm_num)) (imul_px (-19924209/2000000000) (19924209/2000000000) pt252.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9267173053/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1168252609/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (444793843/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1878901203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1712811917/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1748965769/10000000000) := imul_nn (1712811917/10000000000) (1748965769/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (164418683/2500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (703215611/10000000000) := imul_nn (164418683/2500000000) (703215611/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2132192263/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (389433821/1250000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-873324253/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-703968109/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1517169/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3072737/16777216) := rpow_mid 25 (by norm_num) rp199 rp200 h1 h2
  have hx25r : (4599371194257200417/102400000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (92030878708832409509/2048000000000000000) := imul_nn (4599371194257200417/102400000000000000) (92030878708832409509/2048000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (978353/1048576) (1001039/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (1933/2048) (11343/1048576) (by norm_num) hx25
  have hc25r : (577881869/1000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5954367267/10000000000) := cos_encl2 _ (1933/2048) (isub (577881869/1000000000) (5954367267/10000000000) (imul_nn (5866421347/10000000000) (586676461/1000000000) pt253.1 hd25.1 (by norm_num)) (imul_px (-87602657/10000000000) (87602657/10000000000) pt253.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8034276473/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8161678077/10000000000) := sin_encl2 _ (1933/2048) (iadd (8034276473/10000000000) (8161678077/10000000000) (imul_nn (8097740363/10000000000) (8098214187/10000000000) pt253.2 hd25.1 (by norm_num)) (imul_px (-6346389/1000000000) (6346389/1000000000) pt253.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (577881869/1000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5954367267/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8034276473/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8161678077/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (522580419/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (1090538777/10000000000) := imul_nn (522580419/5000000000) (1090538777/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (1453084373/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (747403211/5000000000) := imul_nn (1453084373/10000000000) (747403211/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (3177353101/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (841201869/2000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-293564133/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (790838313/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (371471/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3009837/16777216) := rpow_mid 26 (by norm_num) rp201 rp202 h1 h2
  have hx26r : (37243301526112758447/819200000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (93152238118597895171/2048000000000000000) := imul_nn (37243301526112758447/819200000000000000) (93152238118597895171/2048000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1552639/1048576) (1575681/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3055/2048) (11521/1048576) (by norm_num) hx26
  have hc26r : (340284791/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (899675869/10000000000) := cos_encl2 _ (3055/2048) (isub (340284791/5000000000) (899675869/10000000000) (imul_nn (395049439/5000000000) (790146573/10000000000) pt254.1 hd26.1 (by norm_num)) (imul_px (-6845581/625000000) (6845581/625000000) pt254.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (77808213/78125000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2494354027/2500000000) := sin_encl2 _ (3055/2048) (iadd (77808213/78125000) (2494354027/2500000000) (imul_nn (2492033207/2500000000) (623045909/625000000) pt254.2 hd26.1 (by norm_num)) (imul_px (-2170391/2500000000) (2170391/2500000000) pt254.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (340284791/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (899675869/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (77808213/78125000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (2494354027/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (12055009/1000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (16140209/1000000000) := imul_nn (12055009/1000000000) (16140209/1000000000) hp26 hc26 (by norm_num)
  have hi26 : (882064657/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (223743887/1250000000) := imul_nn (882064657/5000000000) (223743887/1250000000) hp26 hs26 (by norm_num)
  have hS26 : (3297903191/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (873482287/2000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1470565181/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2580789409/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2912779/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (2950527/16777216) := rpow_mid 27 (by norm_num) rp203 rp204 h1 h2
  have hx27r : (4709338901910585313/102400000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (94231271835955502339/2048000000000000000) := imul_nn (4709338901910585313/102400000000000000) (94231271835955502339/2048000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (263069/131072) (265955/131072) hx27r (by norm_num)
  have hd27 := dtrig _ (4133/2048) (1443/131072) (by norm_num) hx27
  have hc27r : (-22121601/50000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2112766521/5000000000) := cos_encl2 _ (4133/2048) (isub (-22121601/50000000) (-2112766521/5000000000) (imul_py (-2162528837/5000000000) (-270299723/625000000) pt255.1 hd27.1 (by norm_num)) (imul_px (-49631263/5000000000) (49631263/5000000000) pt255.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8968149771/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4531963583/5000000000) := sin_encl2 _ (4133/2048) (iadd (8968149771/10000000000) (4531963583/5000000000) (imul_nn (9015765267/10000000000) (901631167/1000000000) pt255.2 hd27.1 (by norm_num)) (imul_nx (-5951937/1250000000) (5951937/1250000000) pt255.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-22121601/50000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-2112766521/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8968149771/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (4531963583/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-97260447/1250000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-146723317/2000000000) := imul_px (-97260447/1250000000) (-146723317/2000000000) hp27 hc27 (by norm_num)
  have hi27 : (311401347/2000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (797014291/5000000000) := imul_nn (311401347/2000000000) (797014291/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (503963923/2000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (72675897/200000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (756892979/2500000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4174817991/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2857043/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (180905/1048576) := rpow_mid 28 (by norm_num) rp205 rp206 h1 h2
  have hx28r : (19045214877900971599/409600000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (11908882393805623683/256000000000000000) := imul_nn (19045214877900971599/409600000000000000) (11908882393805623683/256000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (2636963/1048576) (2660189/1048576) hx28r (by norm_num)
  have hd28 := dtrig _ (5173/2048) (11613/1048576) (by norm_num) hx28
  have hc28r : (-4113788591/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2024787721/2500000000) := cos_encl2 _ (5173/2048) (isub (-4113788591/5000000000) (-2024787721/2500000000) (imul_py (-8163614363/10000000000) (-8163113703/10000000000) pt256.1 hd28.1 (by norm_num)) (imul_px (-63962819/10000000000) (63962819/10000000000) pt256.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (710580883/1250000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1466456411/2500000000) := sin_encl2 _ (5173/2048) (iadd (710580883/1250000000) (1466456411/2500000000) (imul_nn (721882407/1250000000) (1443853363/2500000000) pt256.2 hd28.1 (by norm_num)) (imul_nx (-2825381/312500000) (2825381/312500000) pt256.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-4113788591/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2024787721/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (710580883/1250000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (1466456411/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-1419458247/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1379228969/10000000000) := imul_px (-1419458247/10000000000) (-1379228969/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (96805579/1000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (252999589/2500000000) := imul_nn (96805579/1000000000) (252999589/2500000000) hp28 hs28 (by norm_num)
  have hS28 : (137545171/1250000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (2254565881/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (1997813853/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (5186816347/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2804275/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1420705/8388608) := rpow_mid 29 (by norm_num) rp207 rp208 h1 h2
  have hx29r : (4811444829070571321/102400000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (770194840601352309/16384000000000000) := imul_nn (4811444829070571321/102400000000000000) (770194840601352309/16384000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (393801/131072) (396727/131072) hx29r (by norm_num)
  have hd29 := dtrig _ (193/64) (1463/131072) (by norm_num) hx29
  have hc29r : (-2483697179/2500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1981224901/2000000000) := cos_encl2 _ (193/64) (isub (-2483697179/2500000000) (-1981224901/2000000000) (imul_py (-1240095701/1250000000) (-9920147613/10000000000) pt257.1 hd29.1 (by norm_num)) (imul_px (-3505777/2500000000) (3505777/2500000000) pt257.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (1145535879/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (136708143/1000000000) := sin_encl2 _ (193/64) (iadd (1145535879/10000000000) (136708143/1000000000) (imul_nn (1256269523/10000000000) (628173893/5000000000) pt257.2 hd29.1 (by norm_num)) (imul_nx (-27683411/2500000000) (27683411/2500000000) pt257.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-2483697179/2500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-1981224901/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (1145535879/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (136708143/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-841284037/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-413946767/2500000000) := imul_px (-841284037/5000000000) (-413946767/2500000000) hp29 hc29 (by norm_num)
  have hi29 : (191473819/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (115765299/5000000000) := imul_nn (191473819/10000000000) (115765299/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-291103353/5000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (598778813/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (167484061/400000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (1083669389/2000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2754221/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2791063/16777216) := rpow_mid 30 (by norm_num) rp259 rp260 h1 h2
  have hx30r : (38879087269769280079/819200000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (97243634339128462687/2048000000000000000) := imul_nn (38879087269769280079/819200000000000000) (97243634339128462687/2048000000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (3646445/1048576) (3670035/1048576) hx30r (by norm_num)
  have hd30 := dtrig _ (7145/2048) (11795/1048576) (by norm_num) hx30
  have hc30r : (-9441642809/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-292640703/312500000) := cos_encl2 _ (7145/2048) (isub (-9441642809/10000000000) (-292640703/312500000) (imul_py (-9403370107/10000000000) (-4701387599/5000000000) pt258.1 hd30.1 (by norm_num)) (imul_nx (-19136351/5000000000) (19136351/5000000000) pt258.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-3508219447/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-659290981/2000000000) := sin_encl2 _ (7145/2048) (iadd (-3508219447/10000000000) (-659290981/2000000000) (imul_py (-680488961/2000000000) (-3402229547/10000000000) pt258.2 hd30.1 (by norm_num)) (imul_nx (-52887321/5000000000) (52887321/5000000000) pt258.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-9441642809/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-292640703/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-3508219447/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-659290981/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-1570714707/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1537317599/10000000000) := imul_px (-1570714707/10000000000) (-1537317599/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-291814253/5000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-67645053/1250000000) := imul_px (-291814253/5000000000) (-67645053/1250000000) hp30 hs30 (by norm_num)
  have hS30 : (-2152921413/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-469269393/5000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (3603473019/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (4877186521/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2706659/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (171451/1048576) := rpow_mid 31 (by norm_num) rp262 rp263 h1 h2
  have hx31r : (39253907734458878769/819200000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (3068160255108143699/64000000000000000) := imul_nn (39253907734458878769/819200000000000000) (3068160255108143699/64000000000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (2063001/524288) (2074983/524288) hx31r (by norm_num)
  have hd31 := dtrig _ (4041/1024) (5991/524288) (by norm_num) hx31
  have hc31r : (-7015645143/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6850503017/10000000000) := cos_encl2 _ (4041/1024) (isub (-7015645143/10000000000) (-6850503017/10000000000) (imul_py (-6933300409/10000000000) (-6932847751/10000000000) pt261.1 hd31.1 (by norm_num)) (imul_nx (-41172367/5000000000) (41172367/5000000000) pt261.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-7285428183/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-712650509/1000000000) := sin_encl2 _ (4041/1024) (iadd (-7285428183/10000000000) (-712650509/1000000000) (imul_py (-3603100937/5000000000) (-7205731399/10000000000) pt261.2 hd31.1 (by norm_num)) (imul_nx (-79226309/10000000000) (79226309/10000000000) pt261.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-7015645143/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-6850503017/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-7285428183/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-712650509/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-57355851/500000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-1105187871/10000000000) := imul_px (-57355851/500000000) (-1105187871/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-1191228817/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1149715133/10000000000) := imul_px (-1191228817/10000000000) (-1149715133/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-3300038433/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-2043726657/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (1206122101/5000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (931867847/2500000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (1330695/8388608) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1348835/8388608) := rpow_mid 32 (by norm_num) rp265 rp266 h1 h2
  have hx32r : (39616827104892842749/819200000000000000) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (99088855196972783739/2048000000000000000) := imul_nn (39616827104892842749/819200000000000000) (99088855196972783739/2048000000000000000) hT hL32 (by norm_num)
  have hx32 := ared 7 (143461/32768) (144219/32768) hx32r (by norm_num)
  have hd32 := dtrig _ (4495/1024) (379/32768) (by norm_num) hx32
  have hc32r : (-3281357951/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3061765831/10000000000) := cos_encl2 _ (4495/1024) (isub (-3281357951/10000000000) (-3061765831/10000000000) (imul_py (-634333593/2000000000) (-3171455817/10000000000) pt264.1 hd32.1 (by norm_num)) (imul_nx (-54844993/5000000000) (54844993/5000000000) pt264.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32r : (-476019087/500000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-472318967/500000000) := sin_encl2 _ (4495/1024) (iadd (-476019087/500000000) (-472318967/500000000) (imul_py (-4741848857/5000000000) (-4741531683/5000000000) pt264.2 hd32.1 (by norm_num)) (imul_nx (-18342013/5000000000) (18342013/5000000000) pt264.1 hd32.2 (by norm_num)) (by norm_num))
  have hc32 : (-3281357951/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-3061765831/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc32r; exact hc32r
  have hs32 : (-476019087/500000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-472318967/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs32r; exact hs32r
  have hr32 : (-263810781/5000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-121422901/2500000000) := imul_px (-263810781/5000000000) (-121422901/2500000000) hp32 hc32 (by norm_num)
  have hi32 : (-306163409/2000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-749245271/5000000000) := imul_px (-306163409/2000000000) (-749245271/5000000000) hp32 hs32 (by norm_num)
  have hS32 : (-765531999/2000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-2529418261/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (881427157/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (1114490423/5000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2618237/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (331781/2097152) := rpow_mid 33 (by norm_num) rp268 rp269 h1 h2
  have hx33r : (9992144483778124073/204800000000000000) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (99968647689913947353/2048000000000000000) := imul_nn (9992144483778124073/204800000000000000) (99968647689913947353/2048000000000000000) hT hL33 (by norm_num)
  have hx33 := ared 7 (630085/131072) (633147/131072) hx33r (by norm_num)
  have hd33 := dtrig _ (9869/2048) (1531/131072) (by norm_num) hx33
  have hc33r : (189271951/2000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (58936087/500000000) := cos_encl2 _ (9869/2048) (isub (189271951/2000000000) (58936087/500000000) (imul_nn (1062504503/10000000000) (33205531/312500000) pt267.1 hd33.1 (by norm_num)) (imul_nx (-29036187/2500000000) (29036187/2500000000) pt267.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33r : (-9955797793/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9930296389/10000000000) := sin_encl2 _ (9869/2048) (iadd (-9955797793/10000000000) (-9930296389/10000000000) (imul_py (-2485846563/2500000000) (-994270793/1000000000) pt267.2 hd33.1 (by norm_num)) (imul_px (-12411541/10000000000) (12411541/10000000000) pt267.1 hd33.2 (by norm_num)) (by norm_num))
  have hc33 : (189271951/2000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (58936087/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc33r; exact hc33r
  have hs33 : (-9955797793/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-9930296389/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs33r; exact hs33r
  have hr33 : (73844019/5000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (93240137/5000000000) := imul_nn (73844019/5000000000) (93240137/5000000000) hp33 hc33 (by norm_num)
  have hi33 : (-78753103/500000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1549712981/10000000000) := imul_px (-78753103/500000000) (-1549712981/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-3679971957/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-2342937987/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (-693634903/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (135853573/2000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (2577041/16777216) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (1306395/8388608) := rpow_mid 34 (by norm_num) rp271 rp272 h1 h2
  have hx34r : (40309827156876499803/819200000000000000) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (20164434751865301083/409600000000000000) := imul_nn (40309827156876499803/819200000000000000) (20164434751865301083/409600000000000000) hT hL34 (by norm_num)
  have hx34 := ared 7 (171181/32768) (171955/32768) hx34r (by norm_num)
  have hd34 := dtrig _ (10723/2048) (387/32768) (by norm_num) hx34
  have hc34r : (1224020353/2500000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (637625993/1250000000) := cos_encl2 _ (10723/2048) (isub (1224020353/2500000000) (637625993/1250000000) (imul_nn (78099537/156250000) (1249679747/2500000000) pt270.1 hd34.1 (by norm_num)) (imul_nx (-25572239/2500000000) (25572239/2500000000) pt270.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34r : (-872002989/1000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8601353087/10000000000) := sin_encl2 _ (10723/2048) (iadd (-872002989/1000000000) (-8601353087/10000000000) (imul_py (-1732198701/2000000000) (-270637171/312500000) pt270.2 hd34.1 (by norm_num)) (imul_px (-11807277/2000000000) (11807277/2000000000) pt270.1 hd34.2 (by norm_num)) (by norm_num))
  have hc34 : (1224020353/2500000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (637625993/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc34r; exact hc34r
  have hs34 : (-872002989/1000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-8601353087/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs34r; exact hs34r
  have hr34 : (188013949/2500000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (794402513/10000000000) := imul_nn (188013949/2500000000) (794402513/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-339502199/2500000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-660599457/5000000000) := imul_px (-339502199/2500000000) (-660599457/5000000000) hp34 hs34 (by norm_num)
  have hS34 : (-2927916161/10000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-774267737/5000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (-2051643699/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (-641931049/10000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (2537659/16777216) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (2573153/16777216) := rpow_mid 35 (by norm_num) rp274 rp275 h1 h2
  have hx35r : (8128236738174928683/163840000000000000) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (50825478213034840969/1024000000000000000) := imul_nn (8128236738174928683/163840000000000000) (50825478213034840969/1024000000000000000) hT hL35 (by norm_num)
  have hx35 := ared 7 (5901705/1048576) (5926519/1048576) hx35r (by norm_num)
  have hd35 := dtrig _ (11551/2048) (12407/1048576) (by norm_num) hx35
  have hc35r : (3965601761/5000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1614732977/2000000000) := cos_encl2 _ (11551/2048) (isub (3965601761/5000000000) (1614732977/2000000000) (imul_nn (1000269263/1250000000) (8002714303/10000000000) pt273.1 hd35.1 (by norm_num)) (imul_nx (-35475291/5000000000) (35475291/5000000000) pt273.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35r : (-3045534619/5000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2950634727/5000000000) := sin_encl2 _ (11551/2048) (iadd (-3045534619/5000000000) (-2950634727/5000000000) (imul_py (-5996379223/10000000000) (-5995959469/10000000000) pt273.2 hd35.1 (by norm_num)) (imul_px (-18938003/2000000000) (18938003/2000000000) pt273.1 hd35.2 (by norm_num)) (by norm_num))
  have hc35 : (3965601761/5000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (1614732977/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc35r; exact hc35r
  have hs35 : (-3045534619/5000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-2950634727/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs35r; exact hs35r
  have hr35 : (1199644207/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (619136543/5000000000) := imul_nn (1199644207/10000000000) (619136543/5000000000) hp35 hc35 (by norm_num)
  have hi35 : (-934198683/10000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-446301983/5000000000) := imul_px (-934198683/10000000000) (-446301983/5000000000) hp35 hs35 (by norm_num)
  have hS35 : (-864135977/5000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-77565597/2500000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (-1492921191/5000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (-306907003/2000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (624991/4194304) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (1267605/8388608) := rpow_mid 36 (by norm_num) rp277 rp278 h1 h2
  have hx36r : (40963204985480945391/819200000000000000) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (20491277993884903173/409600000000000000) := imul_nn (40963204985480945391/819200000000000000) (20491277993884903173/409600000000000000) hT hL36 (by norm_num)
  have hx36 := ared 7 (6313643/1048576) (6338901/1048576) hx36r (by norm_num)
  have hd36 := dtrig _ (3089/512) (12629/1048576) (by norm_num) hx36
  have hc36r : (9658670419/10000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2429740859/2500000000) := cos_encl2 _ (3089/512) (isub (9658670419/10000000000) (2429740859/2500000000) (imul_nn (9688465557/10000000000) (4844584149/5000000000) pt276.1 hd36.1 (by norm_num)) (imul_nx (-14897569/5000000000) (14897569/5000000000) pt276.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36r : (-1295281421/5000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2356991639/10000000000) := sin_encl2 _ (3089/512) (iadd (-1295281421/5000000000) (-2356991639/10000000000) (imul_py (-1236933477/5000000000) (-2473687527/10000000000) pt276.2 hd36.1 (by norm_num)) (imul_px (-7293493/625000000) (7293493/625000000) pt276.1 hd36.2 (by norm_num)) (by norm_num))
  have hc36 : (9658670419/10000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (2429740859/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc36r; exact hc36r
  have hs36 : (-1295281421/5000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-2356991639/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs36r; exact hs36r
  have hr36 : (1439233323/10000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (734317699/5000000000) := imul_nn (1439233323/10000000000) (734317699/5000000000) hp36 hc36 (by norm_num)
  have hi36 : (-391460707/10000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-70242813/2000000000) := imul_px (-391460707/10000000000) (-70242813/2000000000) hp36 hs36 (by norm_num)
  have hS36 : (-289038631/10000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (115837301/1000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (-3377303089/10000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (-47143727/250000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (2463839/16777216) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (2498843/16777216) := rpow_mid 37 (by norm_num) rp280 rp281 h1 h2
  have hx37r : (1651056106377011061/32768000000000000) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (10323975404043691183/204800000000000000) := imul_nn (1651056106377011061/32768000000000000) (10323975404043691183/204800000000000000) hT hL37 (by norm_num)
  have hx37 := ared 8 (126611/1048576) (151917/1048576) hx37r (by norm_num)
  have hd37 := dtrig _ (17/128) (12653/1048576) (by norm_num) hx37
  have hc37r : (2473808233/2500000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1985582593/2000000000) := cos_encl2 _ (17/128) (isub (2473808233/2500000000) (1985582593/2000000000) (imul_nn (2477803033/2500000000) (1982386753/2000000000) pt279.1 hd37.1 (by norm_num)) (imul_px (-9987/6250000) (9987/6250000) pt279.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37r : (6022609/50000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1443829671/10000000000) := sin_encl2 _ (17/128) (iadd (6022609/50000000) (1443829671/10000000000) (imul_nn (132412753/1000000000) (1324223941/10000000000) pt279.2 hd37.1 (by norm_num)) (imul_px (-11960573/1000000000) (11960573/1000000000) pt279.1 hd37.2 (by norm_num)) (by norm_num))
  have hc37 : (2473808233/2500000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (1985582593/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc37r; exact hc37r
  have hs37 : (6022609/50000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (1443829671/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs37r; exact hs37r
  have hr37 : (290635357/2000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (73934483/500000000) := imul_nn (290635357/2000000000) (73934483/500000000) hp37 hc37 (by norm_num)
  have hi37 : (5527861/312500000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (215047817/10000000000) := imul_nn (5527861/312500000) (215047817/10000000000) hp37 hs37 (by norm_num)
  have hS37 : (582069077/5000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (263706267/1000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (-3200411537/10000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (-1670701263/10000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have e1 := imul_py (-1246424153/10000000000) (-545689759/10000000000) hM hS37 (by norm_num)
  have e2 := imul_px (-22339591371/5000000000) (-11656363609/5000000000) hT hI37 (by norm_num)
  have e3 := icmul (10753508209/2000000000) (2735575871/500000000) (((37:ℕ)):ℝ) (by positivity) hr37 (by norm_num)
  have hPR : (156838683/200000000) ≤ PRe 37 σ t ∧ PRe 37 σ t ≤ (30853100443/10000000000) := iadd (156838683/200000000) (30853100443/10000000000) (iadd (-9185121379/2000000000) (-23858416977/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (812210891/500000000) (9203644873/2500000000) hT hS37 (by norm_num)
  have f2 := imul_nx (783141217/10000000000) (378173629/2500000000) hM hI37 (by norm_num)
  have f3 := icmul (204530857/312500000) (7956769229/10000000000) (((37:ℕ)):ℝ) (by positivity) hi37 (by norm_num)
  have hPI : (270990163/400000000) ≤ PIm 37 σ t ∧ PIm 37 σ t ≤ (29486450851/10000000000) := isub (270990163/400000000) (29486450851/10000000000) (isub (1841440413/1250000000) (1441257531/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (135/256) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (7/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-69891191/1000000000) (-681176617/10000000000) hM hr37 (by norm_num)
  have u2 := imul_nn (493663899/2000000000) (3002164129/10000000000) hT hi37 (by norm_num)
  have hY := iadd (353881517/2000000000) (290123439/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (10138710833/5000000000) (20643171909/10000000000) hT hr37 (by norm_num)
  have v2 := imul_py (-20328739/2000000000) (-16583583/2000000000) hM hi37 (by norm_num)
  have hYI := isub (20360339581/10000000000) (5186203901/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-2510986329/10000000000) (-617980957/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-975726205111/5000000000) (-121848330833/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (7631015777/10000000000) (4362640381/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-144279625049/5000000000) (-70826866263/2500000000) hw hr37 (by norm_num)
  have g2 := imul_nn (67493111/5000000000) (187635259/10000000000) hwi hi37 (by norm_num)
  have hZ := iadd (-72106065969/2500000000) (-283119829793/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1108921497/10000000000) (258039649/2000000000) hwi hr37 (by norm_num)
  have g4 := imul_py (-131142369/31250000) (-34486304559/10000000000) hw hi37 (by norm_num)
  have hZI := isub (4449403257/1250000000) (1730230253/400000000) g3 g4 (by norm_num)
  have hPR2 : (1507959049/2500000000) ≤ PRe2 37 σ t ∧ PRe2 37 σ t ≤ (29330739377/10000000000) := PRe2_encl 37 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-3517484299/10000000000) ≤ PIm2 37 σ t ∧ PIm2 37 σ t ≤ (151591437/78125000) := PIm2_encl 37 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1507959049/2500000000)^2 ≤ PRe2 37 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 37 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 37 σ t (135/256) (17/32) (28591/2048) (2498843/16777216) (1507959049/2500000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp37.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (28591/2048) ≤ t) (h4 : t ≤ (114391/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28591/2048) ≤ t ∧ t ≤ (114391/8192) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp283 rp284 h1 h2
  have hx2r : (9908885519681384637/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39644899565767181047/4096000000000000000) := imul_nn (9908885519681384637/1024000000000000000) (39644899565767181047/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3558149/1048576) (3560699/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (869/256) (1275/1048576) (by norm_num) hx2
  have hc2r : (-9684855069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1209845269/1250000000) := cos_encl2 _ (869/256) (isub (-9684855069/10000000000) (-1209845269/1250000000) (imul_py (-968181219/1000000000) (-9681805031/10000000000) pt282.1 hd2.1 (by norm_num)) (imul_nx (-3042879/10000000000) (3042879/10000000000) pt282.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-628568437/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2490726993/10000000000) := sin_encl2 _ (869/256) (iadd (-628568437/2500000000) (-2490726993/10000000000) (imul_py (-156406331/625000000) (-500499889/2000000000) pt282.2 hd2.1 (by norm_num)) (imul_nx (-2943113/2500000000) (2943113/2500000000) pt282.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9684855069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1209845269/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-628568437/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2490726993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6774459377/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1350377563/2000000000) := imul_px (-6774459377/10000000000) (-1350377563/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1758709371/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-868763431/5000000000) := imul_px (-1758709371/10000000000) (-868763431/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3225540623/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (649622437/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1758709371/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-868763431/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp286 rp287 h1 h2
  have hx3r : (15705211972641643099/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125671358313135464609/8192000000000000000) := imul_nn (15705211972641643099/1024000000000000000) (125671358313135464609/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1452565/524288) (1454571/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2839/1024) (1003/524288) (by norm_num) hx3
  have hc3r : (-466665613/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2329872563/2500000000) := cos_encl2 _ (2839/1024) (isub (-466665613/500000000) (-2329872563/2500000000) (imul_py (-932640979/1000000000) (-4663196361/5000000000) pt285.1 hd3.1 (by norm_num)) (imul_px (-690247/1000000000) (690247/1000000000) pt285.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7012127/19531250) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (226618737/625000000) := sin_encl2 _ (2839/1024) (iadd (7012127/19531250) (226618737/625000000) (imul_nn (1804025553/5000000000) (360805771/1000000000) pt285.2 hd3.1 (by norm_num)) (imul_nx (-8921041/5000000000) (8921041/5000000000) pt285.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-466665613/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2329872563/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7012127/19531250) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (226618737/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2648440819/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-658298149/1250000000) := imul_px (-2648440819/5000000000) (-658298149/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (2028804487/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (514446573/2500000000) := imul_nn (2028804487/10000000000) (514446573/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-414268203/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-2018273007/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (67523779/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (32025943/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp289 rp290 h1 h2
  have hx4r : (19817771039376064089/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7928979913148357249/409600000000000000) := imul_nn (19817771039376064089/1024000000000000000) (7928979913148357249/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (527863/1048576) (533001/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (259/512) (2569/1048576) (by norm_num) hx4
  have hc4r : (1747137177/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4379727723/5000000000) := cos_encl2 _ (259/512) (isub (1747137177/2000000000) (4379727723/5000000000) (imul_nn (4373778769/5000000000) (8747583793/10000000000) pt288.1 hd4.1 (by norm_num)) (imul_px (-11871653/10000000000) (11871653/10000000000) pt288.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (150754613/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2433512567/5000000000) := sin_encl2 _ (259/512) (iadd (150754613/312500000) (2433512567/5000000000) (imul_nn (4845579103/10000000000) (4845593647/10000000000) pt288.2 hd4.1 (by norm_num)) (imul_px (-21431487/10000000000) (21431487/10000000000) pt288.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1747137177/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4379727723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (150754613/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2433512567/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4251164173/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1071470133/2500000000) := imul_nn (4251164173/10000000000) (1071470133/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (2347639759/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2381368157/10000000000) := imul_nn (2347639759/10000000000) (2381368157/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1089911579/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (90704301/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (20941879/80000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2701627587/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp292 rp293 h1 h2
  have hx5r : (46015439354376677697/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18410521224135094109/819200000000000000) := imul_nn (46015439354376677697/2048000000000000000) (18410521224135094109/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1897355/524288) (1900149/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7417/2048) (1397/524288) (by norm_num) hx5
  have hc5r : (-8882302441/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8857662629/10000000000) := cos_encl2 _ (7417/2048) (isub (-8882302441/10000000000) (-8857662629/10000000000) (imul_py (-221749957/250000000) (-886996679/1000000000) pt291.1 hd5.1 (by norm_num)) (imul_nx (-12304161/10000000000) (12304161/10000000000) pt291.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4641332233/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-918809289/2000000000) := sin_encl2 _ (7417/2048) (iadd (-4641332233/10000000000) (-918809289/2000000000) (imul_py (-18037881/39062500) (-2308840571/5000000000) pt291.2 hd5.1 (by norm_num)) (imul_nx (-23634697/10000000000) (23634697/10000000000) pt291.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8882302441/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8857662629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4641332233/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-918809289/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-774728089/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1919341343/5000000000) := imul_px (-774728089/2000000000) (-1919341343/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2024120703/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-995470661/5000000000) := imul_px (-2024120703/10000000000) (-995470661/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1693817287/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1571075161/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (148403543/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (142137253/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp295 rp296 h1 h2
  have hx6r : (51228194984672616511/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (40992231488913649499/1638400000000000000) := imul_nn (51228194984672616511/2048000000000000000) (40992231488913649499/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6463279/1048576) (6469841/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6315/1024) (3281/1048576) (by norm_num) hx6
  have hc6r : (9928895569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4968099611/5000000000) := cos_encl2 _ (6315/1024) (isub (9928895569/10000000000) (4968099611/5000000000) (imul_nn (9932523083/10000000000) (2483142927/2500000000) pt294.1 hd6.1 (by norm_num)) (imul_nx (-1813757/5000000000) (1813757/5000000000) pt294.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-47615901/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-564116853/5000000000) := sin_encl2 _ (6315/1024) (iadd (-47615901/400000000) (-564116853/5000000000) (imul_py (-579659227/5000000000) (-1159312777/10000000000) pt294.2 hd6.1 (by norm_num)) (imul_px (-31079071/10000000000) (31079071/10000000000) pt294.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9928895569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4968099611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-47615901/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-564116853/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1957027469/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3944447963/10000000000) := imul_nn (1957027469/5000000000) (3944447963/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-236280543/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-222379653/5000000000) := imul_px (-236280543/5000000000) (-222379653/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2220237651/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1186686401/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (60526543/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (265926959/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp297 rp298 h1 h2
  have hx7r : (55635517071613749989/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55648651965172057941/2048000000000000000) := imul_nn (55635517071613749989/2048000000000000000) (55648651965172057941/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2131553/1048576) (2138527/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2085/1024) (3487/1048576) (by norm_num) hx7
  have hc7r : (-564619253/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4457491849/10000000000) := cos_encl2 _ (2085/1024) (isub (-564619253/1250000000) (-4457491849/10000000000) (imul_py (-4487235343/10000000000) (-448721053/1000000000) pt96.1 hd7.1 (by norm_num)) (imul_px (-29718681/10000000000) (29718681/10000000000) pt96.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8921734723/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1790325681/2000000000) := sin_encl2 _ (2085/1024) (iadd (8921734723/10000000000) (1790325681/2000000000) (imul_nn (1117082107/1250000000) (279272071/312500000) pt96.2 hd7.1 (by norm_num)) (imul_nx (-14922133/10000000000) (14922133/10000000000) pt96.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-564619253/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4457491849/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8921734723/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1790325681/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1656121473/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-810971443/5000000000) := imul_px (-1656121473/10000000000) (-810971443/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3246342261/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1641037737/5000000000) := imul_nn (3246342261/10000000000) (1641037737/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (282058089/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (187857479/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3367395347/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3548002433/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp300 rp301 h1 h2
  have hx8r : (59453313118141458491/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (237869397394400042257/8192000000000000000) := imul_nn (59453313118141458491/2048000000000000000) (237869397394400042257/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1021503/262144) (1023425/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (1997/512) (961/262144) (by norm_num) hx8
  have hc8r : (-7281859281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7231363761/10000000000) := cos_encl2 _ (1997/512) (isub (-7281859281/10000000000) (-7231363761/10000000000) (imul_py (-3628317951/5000000000) (-362829357/500000000) pt299.1 hd8.1 (by norm_num)) (imul_nx (-25223379/10000000000) (25223379/10000000000) pt299.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3453549509/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6853848229/10000000000) := sin_encl2 _ (1997/512) (iadd (-3453549509/5000000000) (-6853848229/10000000000) (imul_py (-6880496741/10000000000) (-3440225253/5000000000) pt299.2 hd8.1 (by norm_num)) (imul_nx (-26602277/10000000000) (26602277/10000000000) pt299.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7281859281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7231363761/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3453549509/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6853848229/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-498444381/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1227457657/5000000000) := imul_px (-498444381/2000000000) (-1227457657/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2363959919/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2326755717/10000000000) := imul_px (-2363959919/10000000000) (-2326755717/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1928105727/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-851742699/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (250858857/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (305311679/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp303 rp304 h1 h2
  have hx9r : (15705211972648276211/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251342716626169464401/8192000000000000000) := imul_nn (15705211972648276211/512000000000000000) (251342716626169464401/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1452565/262144) (1454571/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (2839/512) (1003/262144) (by norm_num) hx9
  have hc9r : (7370579669/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3711067009/5000000000) := cos_encl2 _ (2839/512) (isub (7370579669/10000000000) (3711067009/5000000000) (imul_nn (7396329773/10000000000) (3698191957/5000000000) pt302.1 hd9.1 (by norm_num)) (imul_nx (-3218763/1250000000) (3218763/1250000000) pt302.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-84479307/125000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-268067843/400000000) := sin_encl2 _ (2839/512) (iadd (-84479307/125000000) (-268067843/400000000) (imul_py (-6730044949/10000000000) (-3364997843/5000000000) pt302.2 hd9.1 (by norm_num)) (imul_px (-28299611/10000000000) (28299611/10000000000) pt302.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7370579669/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3711067009/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-84479307/125000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-268067843/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (470730813/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1195274679/5000000000) := imul_nn (470730813/2000000000) (1195274679/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1088376753/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-535014711/2500000000) := imul_px (-1088376753/5000000000) (-535014711/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (212774169/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (17176599/250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-586659039/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-28712879/312500000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp306 rp307 h1 h2
  have hx10r : (6583321039376600801/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131697505686391976379/4096000000000000000) := imul_nn (6583321039376600801/204800000000000000) (131697505686391976379/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (382221/524288) (386291/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1501/2048) (2035/524288) (by norm_num) hx10
  have hc10r : (7406281257/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7458273853/10000000000) := cos_encl2 _ (1501/2048) (isub (7406281257/10000000000) (7458273853/10000000000) (imul_nn (7432249561/10000000000) (7432305549/10000000000) pt305.1 hd10.1 (by norm_num)) (imul_px (-1623019/625000000) (1623019/625000000) pt305.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3330727633/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6719201977/10000000000) := sin_encl2 _ (1501/2048) (iadd (3330727633/5000000000) (6719201977/10000000000) (imul_nn (3345151711/5000000000) (6690353821/10000000000) pt305.2 hd10.1 (by norm_num)) (imul_px (-7212039/2500000000) (7212039/2500000000) pt305.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7406281257/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7458273853/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3330727633/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6719201977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2239075363/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2275168337/10000000000) := imul_nn (2239075363/10000000000) (2275168337/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (2013898723/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (512428073/2500000000) := imul_nn (2013898723/10000000000) (512428073/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2664623701/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2962232297/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (168116129/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (282725041/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp309 rp310 h1 h2
  have hx11r : (34279111872275717747/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274297638150780493833/8192000000000000000) := imul_nn (34279111872275717747/1024000000000000000) (274297638150780493833/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (539955/262144) (542157/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4227/2048) (1101/262144) (by norm_num) hx11
  have hc11r : (-4771187081/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1174288829/2500000000) := cos_encl2 _ (4227/2048) (isub (-4771187081/10000000000) (-1174288829/2500000000) (imul_py (-4734192077/10000000000) (-59176879/125000000) pt308.1 hd11.1 (by norm_num)) (imul_px (-9248751/2500000000) (9248751/2500000000) pt308.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (549275703/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8828255981/10000000000) := sin_encl2 _ (4227/2048) (iadd (549275703/625000000) (8828255981/10000000000) (imul_nn (8808294769/10000000000) (440418623/500000000) pt308.2 hd11.1 (by norm_num)) (imul_nx (-19883521/10000000000) (19883521/10000000000) pt308.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4771187081/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1174288829/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (549275703/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8828255981/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1385666049/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-337861441/2500000000) := imul_px (-1385666049/10000000000) (-337861441/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (632141177/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (160245951/625000000) := imul_nn (632141177/2500000000) (160245951/625000000) hp11 hs11 (by norm_num)
  have hS11 : (319739413/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1610786533/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3369145353/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (184741769/500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp312 rp313 h1 h2
  have hx12r : (71045966024061918233/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284250956576001259163/8192000000000000000) := imul_nn (71045966024061918233/2048000000000000000) (284250956576001259163/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (429193/131072) (430327/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (6715/2048) (567/131072) (by norm_num) hx12
  have hc12r : (-2477980929/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-618749793/625000000) := cos_encl2 _ (6715/2048) (isub (-2477980929/2500000000) (-618749793/625000000) (imul_py (-4953003273/5000000000) (-4952956929/5000000000) pt311.1 hd12.1 (by norm_num)) (imul_nx (-591717/1000000000) (591717/1000000000) pt311.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1410709633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-264998541/2000000000) := sin_encl2 _ (6715/2048) (iadd (-1410709633/10000000000) (-264998541/2000000000) (imul_py (-1367857569/10000000000) (-1367844769/10000000000) pt311.2 hd12.1 (by norm_num)) (imul_nx (-1339127/312500000) (1339127/312500000) pt311.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2477980929/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-618749793/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1410709633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-264998541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1376180251/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2722490591/10000000000) := imul_px (-1376180251/5000000000) (-2722490591/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-78345669/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-22773241/625000000) := imul_px (-78345669/2000000000) (-22773241/625000000) hp12 hs12 (by norm_num)
  have hS12 : (-29468057/200000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-555852029/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (186088563/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (832615881/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp315 rp316 h1 h2
  have hx13r : (73334467079155986009/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29340712194948483013/819200000000000000) := imul_nn (73334467079155986009/2048000000000000000) (29340712194948483013/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1151235/262144) (1153533/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (9003/2048) (1149/262144) (by norm_num) hx13
  have hc13r : (-1576530249/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3069720051/10000000000) := cos_encl2 _ (9003/2048) (isub (-1576530249/5000000000) (-3069720051/10000000000) (imul_py (-3111405219/10000000000) (-311137533/1000000000) pt314.1 hd13.1 (by norm_num)) (imul_nx (-41655279/10000000000) (41655279/10000000000) pt314.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-148707449/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9489910323/10000000000) := sin_encl2 _ (9003/2048) (iadd (-148707449/156250000) (-9489910323/10000000000) (imul_py (-380145567/400000000) (-2375886971/2500000000) pt314.2 hd13.1 (by norm_num)) (imul_nx (-13637561/10000000000) (13637561/10000000000) pt314.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1576530249/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3069720051/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-148707449/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9489910323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-840147403/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-404892911/5000000000) := imul_px (-840147403/10000000000) (-404892911/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-79247561/312500000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1251709391/5000000000) := imul_px (-79247561/312500000) (-1251709391/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2313550253/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-48037247/250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (27593441/625000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (413522371/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp318 rp319 h1 h2
  have hx14r : (943166101387537789/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37735550874015155429/1024000000000000000) := imul_nn (943166101387537789/25600000000000000) (37735550874015155429/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5689703/1048576) (5699225/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5561/1024) (4761/1048576) (by norm_num) hx14
  have hc14r : (51145423/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (413440987/625000000) := cos_encl2 _ (5561/1024) (isub (51145423/78125000) (413440987/625000000) (imul_nn (131616021/200000000) (3290434443/5000000000) pt317.1 hd14.1 (by norm_num)) (imul_nx (-17093453/5000000000) (17093453/5000000000) pt317.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7559300009/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-749946227/1000000000) := sin_encl2 _ (5561/1024) (iadd (-7559300009/10000000000) (-749946227/1000000000) (imul_py (-3764709973/5000000000) (-7529342333/10000000000) pt317.2 hd14.1 (by norm_num)) (imul_px (-29880063/10000000000) (29880063/10000000000) pt317.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (51145423/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (413440987/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7559300009/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-749946227/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (332351131/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (212066251/1250000000) := imul_nn (332351131/2000000000) (212066251/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-1938695561/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-237952657/1250000000) := imul_px (-1938695561/10000000000) (-237952657/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-325897299/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1757499/78125000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-299440101/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-538288257/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp321 rp322 h1 h2
  have hx15r : (77425863299686439161/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1210064728728067069/32000000000000000) := imul_nn (77425863299686439161/2048000000000000000) (1210064728728067069/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (55711/524288) (60513/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (227/2048) (2401/524288) (by norm_num) hx15
  have hc15r : (9933465717/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4971850541/5000000000) := cos_encl2 _ (227/2048) (isub (9933465717/10000000000) (4971850541/5000000000) (imul_nn (993853129/1000000000) (9938635509/10000000000) pt320.1 hd15.1 (by norm_num)) (imul_px (-5065573/10000000000) (5065573/10000000000) pt320.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (530302139/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1151644719/10000000000) := sin_encl2 _ (227/2048) (iadd (530302139/5000000000) (1151644719/10000000000) (imul_nn (553059349/5000000000) (1106130299/10000000000) pt320.2 hd15.1 (by norm_num)) (imul_px (-2275721/500000000) (2275721/500000000) pt320.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9933465717/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4971850541/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (530302139/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1151644719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (152042289/625000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (246108323/1000000000) := imul_nn (152042289/625000000) (246108323/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (259738877/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (142517031/5000000000) := imul_nn (259738877/10000000000) (142517031/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (890441013/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1118061679/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-309365407/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-197885613/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp324 rp325 h1 h2
  have hx16r : (39635542078765365811/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79289799131458292079/2048000000000000000) := imul_nn (39635542078765365811/1024000000000000000) (79289799131458292079/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (528203/524288) (533173/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2073/2048) (2485/524288) (by norm_num) hx16
  have hc16r : (5259651551/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5340097781/10000000000) := cos_encl2 _ (2073/2048) (isub (5259651551/10000000000) (5340097781/10000000000) (imul_nn (5299844899/10000000000) (5299904433/10000000000) pt323.1 hd16.1 (by norm_num)) (imul_px (-10048337/2500000000) (10048337/2500000000) pt323.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8454820607/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2126289107/2500000000) := sin_encl2 _ (2073/2048) (iadd (8454820607/10000000000) (2126289107/2500000000) (imul_nn (847994089/1000000000) (1696007229/2000000000) pt323.2 hd16.1 (by norm_num)) (imul_px (-25120283/10000000000) (25120283/10000000000) pt323.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5259651551/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5340097781/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8454820607/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2126289107/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (622800153/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (639212329/5000000000) := imul_nn (622800153/5000000000) (639212329/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (200228609/1000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2036142809/10000000000) := imul_nn (200228609/1000000000) (2036142809/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (756620583/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (219659251/625000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (382412231/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1244600357/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp327 rp328 h1 h2
  have hx17r : (20251100679971099029/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324094107640036984401/8192000000000000000) := imul_nn (20251100679971099029/512000000000000000) (324094107640036984401/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1943673/1048576) (1953671/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1903/1024) (4999/1048576) (by norm_num) hx17
  have hc17r : (-1441126237/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-139539407/500000000) := cos_encl2 _ (1903/1024) (isub (-1441126237/5000000000) (-139539407/500000000) (imul_py (-113461457/400000000) (-2836504189/10000000000) pt326.1 hd17.1 (by norm_num)) (imul_px (-45716049/10000000000) (45716049/10000000000) pt326.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1196954511/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9602790973/10000000000) := sin_encl2 _ (1903/1024) (iadd (1196954511/1250000000) (9602790973/10000000000) (imul_nn (9589159043/10000000000) (4794634009/5000000000) pt326.2 hd17.1 (by norm_num)) (imul_nx (-2704591/2000000000) (2704591/2000000000) pt326.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1441126237/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-139539407/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1196954511/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9602790973/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-334389037/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-640427479/10000000000) := imul_px (-334389037/5000000000) (-640427479/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2197408107/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (27852071/125000000) := imul_nn (2197408107/10000000000) (27852071/125000000) hp17 hs17 (by norm_num)
  have hS17 : (1178852129/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2874120537/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2962232569/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3472766037/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp330 rp331 h1 h2
  have hx18r : (10329827366247793673/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16531625787880129523/409600000000000000) := imul_nn (10329827366247793673/256000000000000000) (16531625787880129523/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (347573/131072) (348875/131072) hx18r (by norm_num)
  have hd18 := dtrig _ (5441/2048) (651/131072) (by norm_num) hx18
  have hc18r : (-1774115453/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8824170259/10000000000) := cos_encl2 _ (5441/2048) (isub (-1774115453/2000000000) (-8824170259/10000000000) (imul_py (-4423714163/5000000000) (-4423659599/5000000000) pt329.1 hd18.1 (by norm_num)) (imul_px (-23148939/10000000000) (23148939/10000000000) pt329.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (923358977/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2352369027/5000000000) := sin_encl2 _ (5441/2048) (iadd (923358977/2000000000) (2352369027/5000000000) (imul_nn (186429509/400000000) (2330397607/5000000000) pt329.2 hd18.1 (by norm_num)) (imul_nx (-1098571/250000000) (1098571/250000000) pt329.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1774115453/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8824170259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (923358977/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2352369027/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-999245741/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1965713909/10000000000) := imul_px (-999245741/5000000000) (-1965713909/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (257114767/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (105995119/1000000000) := imul_nn (257114767/2500000000) (105995119/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (44901597/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (227101657/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3990691637/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4532717227/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp333 rp334 h1 h2
  have hx19r : (84184454853320781909/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42102164908241341547/1024000000000000000) := imul_nn (84184454853320781909/2048000000000000000) (42102164908241341547/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (893013/262144) (895659/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6987/2048) (1323/262144) (by norm_num) hx19
  have hc19r : (-4825548003/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-300751483/312500000) := cos_encl2 _ (6987/2048) (isub (-4825548003/5000000000) (-300751483/312500000) (imul_py (-9637633101/10000000000) (-9637510361/10000000000) pt332.1 hd19.1 (by norm_num)) (imul_nx (-2692581/2000000000) (2692581/2000000000) pt332.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-27162281/100000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1309457427/5000000000) := sin_encl2 _ (6987/2048) (iadd (-27162281/100000000) (-1309457427/5000000000) (imul_py (-166724279/625000000) (-266755449/1000000000) pt332.2 hd19.1 (by norm_num)) (imul_nx (-12159909/2500000000) (12159909/2500000000) pt332.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4825548003/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-300751483/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-27162281/100000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1309457427/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2114557997/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-416902953/2000000000) := imul_px (-2114557997/10000000000) (-416902953/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-595126383/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-283621143/5000000000) := imul_px (-595126383/10000000000) (-283621143/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1755345221/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1176108137/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1697782627/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3965474941/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp336 rp337 h1 h2
  have hx20r : (85650981433155223959/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (342684810504217078817/8192000000000000000) := imul_nn (85650981433155223959/2048000000000000000) (342684810504217078817/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4322591/1048576) (4333281/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8453/2048) (5345/1048576) (by norm_num) hx20
  have hc20r : (-5564055761/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5478985973/10000000000) := cos_encl2 _ (8453/2048) (isub (-5564055761/10000000000) (-5478985973/10000000000) (imul_py (-1104311347/2000000000) (-5521484999/10000000000) pt335.1 hd20.1 (by norm_num)) (imul_nx (-21249513/5000000000) (21249513/5000000000) pt335.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8365555867/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16618313/20000000) := sin_encl2 _ (8453/2048) (iadd (-8365555867/10000000000) (-16618313/20000000) (imul_py (-8337410343/10000000000) (-1042162753/1250000000) pt335.2 hd20.1 (by norm_num)) (imul_nx (-7036381/2500000000) (7036381/2500000000) pt335.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5564055761/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5478985973/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8365555867/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-16618313/20000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-593633197/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-288877751/2500000000) := imul_px (-593633197/5000000000) (-288877751/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-892527301/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-876195141/5000000000) := imul_px (-892527301/5000000000) (-876195141/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-588522323/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2331619141/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (402627663/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2213084659/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp339 rp340 h1 h2
  have hx21r : (87045941016923454271/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2176662288585766807/51200000000000000) := imul_nn (87045941016923454271/2048000000000000000) (2176662288585766807/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1259171/262144) (1261917/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (1231/256) (1373/262144) (by norm_num) hx21
  have hc21r : (227104397/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1012697969/10000000000) := cos_encl2 _ (1231/256) (isub (227104397/2500000000) (1012697969/10000000000) (imul_nn (96055119/1000000000) (960564367/10000000000) pt338.1 hd21.1 (by norm_num)) (imul_nx (-26066801/5000000000) (26066801/5000000000) pt338.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4979394963/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2487147833/2500000000) := sin_encl2 _ (1231/256) (iadd (-4979394963/5000000000) (-2487147833/2500000000) (imul_py (-9953758893/10000000000) (-1990724473/2000000000) pt338.2 hd21.1 (by norm_num)) (imul_px (-5031033/10000000000) (5031033/10000000000) pt338.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (227104397/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1012697969/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4979394963/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2487147833/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (18678887/1000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (210722489/10000000000) := imul_nn (18678887/1000000000) (210722489/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1036113957/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2045629851/10000000000) := imul_px (-1036113957/5000000000) (-2045629851/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-551164549/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-530224163/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-230858631/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (20931851/1250000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1704133/8388608) := rpow_mid 22 (by norm_num) rp342 rp343 h1 h2
  have hx22r : (88375994783940651443/2048000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353587437282213734283/8192000000000000000) := imul_nn (88375994783940651443/2048000000000000000) (353587437282213734283/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5718121/1048576) (5729175/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11179/2048) (5527/1048576) (by norm_num) hx22
  have hc22r : (3374525661/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6826558793/10000000000) := cos_encl2 _ (11179/2048) (isub (3374525661/5000000000) (6826558793/10000000000) (imul_nn (678775791/1000000000) (1357570441/2000000000) pt341.1 hd22.1 (by norm_num)) (imul_nx (-9676647/2500000000) (9676647/2500000000) pt341.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-461196693/625000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1826872027/2500000000) := sin_encl2 _ (11179/2048) (iadd (-461196693/625000000) (-1826872027/2500000000) (imul_py (-1835842151/2500000000) (-229477081/312500000) pt341.2 hd22.1 (by norm_num)) (imul_px (-8944621/2500000000) (8944621/2500000000) pt341.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3374525661/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6826558793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-461196693/625000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1826872027/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1354602483/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (86675317/625000000) := imul_nn (1354602483/10000000000) (86675317/625000000) hp22 hc22 (by norm_num)
  have hi22 : (-749531273/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1466686363/10000000000) := imul_px (-749531273/5000000000) (-1466686363/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-700610131/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-36704579/500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-61274369/312500000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-259846311/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (832759/4194304) := rpow_mid 23 (by norm_num) rp345 rp346 h1 h2
  have hx23r : (44823457563801668873/1024000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (358672318854454006377/8192000000000000000) := imul_nn (44823457563801668873/1024000000000000000) (358672318854454006377/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (99513/16384) (99687/16384) hx23r (by norm_num)
  have hd23 := dtrig _ (6225/1024) (87/16384) (by norm_num) hx23
  have hc23r : (391262839/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2450808207/2500000000) := cos_encl2 _ (6225/1024) (isub (391262839/400000000) (2450808207/2500000000) (imul_nn (1224041609/1250000000) (9792470931/10000000000) pt344.1 hd23.1 (by norm_num)) (imul_nx (-10761897/10000000000) (10761897/10000000000) pt344.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2078698643/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-987336439/5000000000) := sin_encl2 _ (6225/1024) (iadd (-2078698643/10000000000) (-987336439/5000000000) (imul_py (-126668753/625000000) (-2026671473/10000000000) pt344.2 hd23.1 (by norm_num)) (imul_px (-10399719/2000000000) (10399719/2000000000) pt344.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (391262839/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2450808207/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2078698643/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-987336439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (959219737/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (389276999/2000000000) := imul_nn (959219737/5000000000) (389276999/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-16508627/400000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-77457709/2000000000) := imul_px (-16508627/400000000) (-77457709/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (129304803/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (242458683/2000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2373495483/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-16865201/100000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (804631/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3258733/16777216) := rpow_mid 24 (by norm_num) rp348 rp349 h1 h2
  have hx24r : (90863737063451105591/2048000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (363540755707434499613/8192000000000000000) := imul_nn (90863737063451105591/2048000000000000000) (363540755707434499613/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (403447/1048576) (414729/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (799/2048) (5641/1048576) (by norm_num) hx24
  have hc24r : (461398859/500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1853806087/2000000000) := cos_encl2 _ (799/2048) (isub (461398859/500000000) (1853806087/2000000000) (imul_nn (9248436891/10000000000) (2312142681/2500000000) pt347.1 hd24.1 (by norm_num)) (imul_px (-20459711/10000000000) (20459711/10000000000) pt347.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (3753339283/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1926451481/5000000000) := sin_encl2 _ (799/2048) (iadd (3753339283/10000000000) (1926451481/5000000000) (imul_nn (760618721/2000000000) (23769679/62500000) pt347.2 hd24.1 (by norm_num)) (imul_px (-24877161/5000000000) (24877161/5000000000) pt347.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (461398859/500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1853806087/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (3753339283/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1926451481/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1770285727/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1800375901/10000000000) := imul_nn (1770285727/10000000000) (1800375901/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (360018389/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (748371007/10000000000) := imul_nn (360018389/5000000000) (748371007/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2287504939/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (753167329/2500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-330691741/2000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-938149093/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3150983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1595429/8388608) := rpow_mid 25 (by norm_num) rp351 rp352 h1 h2
  have hx25r : (11503859838597464537/256000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368210424482601103709/8192000000000000000) := imul_nn (11503859838597464537/256000000000000000) (368210424482601103709/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1001021/1048576) (1012163/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (983/1024) (5571/1048576) (by norm_num) hx25
  have hc25r : (355744819/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2889520827/5000000000) := cos_encl2 _ (983/1024) (isub (355744819/625000000) (2889520827/5000000000) (imul_nn (716929863/1250000000) (2867759927/5000000000) pt350.1 hd25.1 (by norm_num)) (imul_px (-217609/50000000) (217609/50000000) pt350.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (326444147/400000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4111082001/5000000000) := sin_encl2 _ (983/1024) (iadd (326444147/400000000) (4111082001/5000000000) (imul_nn (8191576031/10000000000) (4095845823/5000000000) pt350.2 hd25.1 (by norm_num)) (imul_px (-7618089/2500000000) (7618089/2500000000) pt350.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (355744819/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (2889520827/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (326444147/400000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (4111082001/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (267254323/2500000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (137389461/1250000000) := imul_nn (267254323/2500000000) (137389461/1250000000) hp25 hc25 (by norm_num)
  have hi25 : (1532763179/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (48867907/312500000) := imul_nn (1532763179/10000000000) (48867907/312500000) hp25 hs25 (by norm_num)
  have hS25 : (3356522231/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (1027946251/2500000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-60347763/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (625623931/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have e1 := imul_py (-995822931/5000000000) (-40317601/250000000) hM hS25 (by norm_num)
  have e2 := imul_px (-842680781/5000000000) (1092006639/1250000000) hT hI25 (by norm_num)
  have e3 := icmul (267254323/100000000) (137389461/50000000) (((25:ℕ)):ℝ) (by positivity) hr25 (by norm_num)
  have hPR : (5762106219/2500000000) ≤ PRe 25 σ t ∧ PRe 25 σ t ≤ (4325155159/1250000000) := iadd (5762106219/2500000000) (4325155159/1250000000) (iadd (-57453241/156250000) (445209317/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (46858558157/10000000000) (57415917773/10000000000) hT hS25 (by norm_num)
  have f2 := imul_nx (-18939787/625000000) (7307737/1250000000) hM hI25 (by norm_num)
  have f3 := icmul (1532763179/400000000) (48867907/12500000) (((25:ℕ)):ℝ) (by positivity) hi25 (by norm_num)
  have hPI : (7705770661/10000000000) ≤ PIm 25 σ t ∧ PIm 25 σ t ≤ (1939987489/1000000000) := isub (7705770661/10000000000) (1939987489/1000000000) (isub (46800096261/10000000000) (11543790873/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (133/256) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-266192081/5000000000) (-256814701/5000000000) hM hr25 (by norm_num)
  have u2 := imul_nn (5349515631/2500000000) (21836127929/10000000000) hT hi25 (by norm_num)
  have hY := iadd (10432839181/5000000000) (21322498527/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (7461980809/5000000000) (7673885661/5000000000) hT hr25 (by norm_num)
  have v2 := imul_py (-757452559/10000000000) (-92055601/1250000000) hM hi25 (by norm_num)
  have hYI := isub (7830203213/5000000000) (16105223881/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2516479493/10000000000) (-77419281/312500000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1952378256471/10000000000) (-487854710221/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (218132019/500000000) (5454587937/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-10729447853/500000000) (-208610048483/10000000000) hw hr25 (by norm_num)
  have g2 := imul_nn (668689453/10000000000) (213243437/2500000000) hwi hi25 (by norm_num)
  have hZ := iadd (-213920267607/10000000000) (-41551414947/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2331869/50000000) (299761159/5000000000) hwi hr25 (by norm_num)
  have g4 := imul_py (-76326911253/2500000000) (-299106294611/10000000000) hw hi25 (by norm_num)
  have hZI := isub (299572668411/10000000000) (30590716733/1000000000) g3 g4 (by norm_num)
  have hPR2 : (11674108053/10000000000) ≤ PRe2 25 σ t ∧ PRe2 25 σ t ≤ (23475878509/10000000000) := PRe2_encl 25 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (651734281/10000000000) ≤ PIm2 25 σ t ∧ PIm2 25 σ t ≤ (2517872447/2000000000) := PIm2_encl 25 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11674108053/10000000000)^2 ≤ PRe2 25 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (651734281/10000000000)^2 ≤ PIm2 25 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 25 σ t (33/64) (133/256) (114391/8192) (1595429/8388608) (11674108053/10000000000) (651734281/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp25.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (114391/8192) ≤ t) (h4 : t ≤ (57209/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114391/8192) ≤ t ∧ t ≤ (57209/4096) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp283 rp284 h1 h2
  have hx2r : (39644899565663085237/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19827128526352376153/2048000000000000000) := imul_nn (39644899565663085237/4096000000000000000) (19827128526352376153/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (445087/131072) (445409/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6957/2048) (161/131072) (by norm_num) hx2
  have hc2r : (-1209847081/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9672563489/10000000000) := cos_encl2 _ (6957/2048) (isub (-1209847081/1250000000) (-9672563489/10000000000) (imul_py (-9675673719/10000000000) (-4837833209/5000000000) pt247.1 hd2.1 (by norm_num)) (imul_nx (-3102929/10000000000) (3102929/10000000000) pt247.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-634503999/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2514244199/10000000000) := sin_encl2 _ (6957/2048) (iadd (-634503999/2500000000) (-2514244199/10000000000) (imul_py (-2526131051/10000000000) (-315766143/1250000000) pt247.2 hd2.1 (by norm_num)) (imul_nx (-2376989/2000000000) (2376989/2000000000) pt247.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1209847081/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9672563489/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-634503999/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2514244199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3385103791/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3373781819/5000000000) := imul_px (-3385103791/5000000000) (-3373781819/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1775316837/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-70157297/400000000) := imul_px (-1775316837/10000000000) (-70157297/400000000) hp2 hs2 (by norm_num)
  have hS2 : (1614896209/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1626218181/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1775316837/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-70157297/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp286 rp287 h1 h2
  have hx3r : (62835679156463579299/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62850510422464763791/4096000000000000000) := imul_nn (62835679156463579299/4096000000000000000) (62850510422464763791/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2909137/1048576) (2913327/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2843/1024) (2095/1048576) (by norm_num) hx3
  have hc3r : (-9347568443/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9333278063/10000000000) := cos_encl2 _ (2843/1024) (isub (-9347568443/10000000000) (-9333278063/10000000000) (imul_py (-373617303/400000000) (-9340413931/10000000000) pt353.1 hd3.1 (by norm_num)) (imul_px (-1783967/2500000000) (1783967/2500000000) pt353.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3552930161/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3590260683/10000000000) := sin_encl2 _ (2843/1024) (iadd (3552930161/10000000000) (3590260683/10000000000) (imul_nn (3571591857/10000000000) (3571598987/10000000000) pt353.2 hd3.1 (by norm_num)) (imul_nx (-291589/156250000) (291589/156250000) pt353.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9347568443/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9333278063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3552930161/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3590260683/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-331560773/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5274176597/10000000000) := imul_px (-331560773/625000000) (-5274176597/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (501934609/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2037560231/10000000000) := imul_nn (501934609/2500000000) (2037560231/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-41503599/200000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-404348047/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (232421599/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (141813903/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp289 rp290 h1 h2
  have hx4r : (79289799131379362289/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3965425705267935151/204800000000000000) := imul_nn (79289799131379362289/4096000000000000000) (3965425705267935151/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (266497/524288) (269055/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (523/1024) (1279/524288) (by norm_num) hx4
  have hc4r : (4355934323/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (218393609/250000000) := cos_encl2 _ (523/1024) (isub (4355934323/5000000000) (218393609/250000000) (imul_nn (8723793523/10000000000) (8723819483/10000000000) pt354.1 hd4.1 (by norm_num)) (imul_px (-11924877/10000000000) (11924877/10000000000) pt354.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4866952229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2454765137/5000000000) := sin_encl2 _ (523/1024) (iadd (4866952229/10000000000) (2454765137/5000000000) (imul_nn (2444116989/5000000000) (195529941/400000000) pt354.2 hd4.1 (by norm_num)) (imul_px (-21281749/10000000000) (21281749/10000000000) pt354.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4355934323/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (218393609/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4866952229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2454765137/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (423957367/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2137139513/5000000000) := imul_nn (423957367/1000000000) (2137139513/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2368470343/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (480433067/2000000000) := imul_nn (2368470343/10000000000) (480433067/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (54109843/250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2252538791/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1300445971/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2685793141/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp292 rp293 h1 h2
  have hx5r : (184105212241142406297/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9207433353249334291/409600000000000000) := imul_nn (184105212241142406297/8192000000000000000) (9207433353249334291/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3800273/1048576) (3805999/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1857/512) (2863/1048576) (by norm_num) hx5
  have hc5r : (-8857806287/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-220807437/250000000) := cos_encl2 _ (1857/512) (isub (-8857806287/10000000000) (-220807437/250000000) (imul_py (-8845068369/10000000000) (-4422517699/5000000000) pt355.1 hd5.1 (by norm_num)) (imul_nx (-6368959/5000000000) (6368959/5000000000) pt355.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2344711299/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-928220919/2000000000) := sin_encl2 _ (1857/512) (iadd (-2344711299/5000000000) (-928220919/2000000000) (imul_py (-1166318073/2500000000) (-4665254901/10000000000) pt355.2 hd5.1 (by norm_num)) (imul_nx (-12075153/5000000000) (12075153/5000000000) pt355.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8857806287/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-220807437/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2344711299/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-928220919/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-965739371/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-765538017/2000000000) := imul_px (-965739371/2500000000) (-765538017/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2045093281/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-251416889/1250000000) := imul_px (-2045093281/10000000000) (-251416889/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-424640941/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-787575647/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (555798661/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (674458029/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp295 rp296 h1 h2
  have hx6r : (204961157444359598311/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20500953495023742901/819200000000000000) := imul_nn (204961157444359598311/8192000000000000000) (20500953495023742901/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6469375/1048576) (6476033/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6321/1024) (3329/1048576) (by norm_num) hx6
  have hc6r : (9935648203/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (49713449/50000000) := cos_encl2 _ (6321/1024) (isub (9935648203/10000000000) (49713449/50000000) (imul_nn (2484785989/2500000000) (9939194047/10000000000) pt356.1 hd6.1 (by norm_num)) (imul_nx (-3495753/10000000000) (3495753/10000000000) pt356.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-283163749/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1069539899/10000000000) := sin_encl2 _ (6321/1024) (iadd (-283163749/2500000000) (-1069539899/10000000000) (imul_py (-1101100223/10000000000) (-68818417/625000000) pt356.2 hd6.1 (by norm_num)) (imul_px (-31554773/10000000000) (31554773/10000000000) pt356.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9935648203/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (49713449/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-283163749/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1069539899/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3916716883/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (61672259/156250000) := imul_nn (3916716883/10000000000) (61672259/156250000) hp6 hc6 (by norm_num)
  have hi6 : (-449638599/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-421621709/10000000000) := imul_px (-449638599/10000000000) (-421621709/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2218153119/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1185936641/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (53080031/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1580227/62500000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp297 rp298 h1 h2
  have hx7r : (222594607860479468189/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27830893429339093659/1024000000000000000) := imul_nn (222594607860479468189/8192000000000000000) (27830893429339093659/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (534535/262144) (536313/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4183/2048) (889/262144) (by norm_num) hx7
  have hc7r : (-4574081243/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4513636027/10000000000) := cos_encl2 _ (4183/2048) (isub (-4574081243/10000000000) (-4513636027/10000000000) (imul_py (-45438717/100000000) (-454384557/1000000000) pt357.1 hd7.1 (by norm_num)) (imul_px (-30209543/10000000000) (30209543/10000000000) pt357.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (889258229/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115431559/1250000000) := sin_encl2 _ (4183/2048) (iadd (889258229/1000000000) (1115431559/1250000000) (imul_nn (1113498971/1250000000) (4454021497/5000000000) pt357.2 hd7.1 (by norm_num)) (imul_nx (-7704739/5000000000) (7704739/5000000000) pt357.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4574081243/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4513636027/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (889258229/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1115431559/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1677066919/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1642372009/10000000000) := imul_px (-1677066919/10000000000) (-1642372009/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (808933649/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3271744891/10000000000) := imul_nn (808933649/2500000000) (3271744891/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2705431/50000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (729501273/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1670947329/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3524581211/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp300 rp301 h1 h2
  have hx8r : (237869397394191164291/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118962771158012710943/4096000000000000000) := imul_nn (237869397394191164291/8192000000000000000) (118962771158012710943/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2046845/524288) (2050691/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8003/2048) (1923/524288) (by norm_num) hx8
  have hc8r : (-3615739109/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7180568213/10000000000) := cos_encl2 _ (8003/2048) (isub (-3615739109/5000000000) (-7180568213/10000000000) (imul_py (-1801511863/2500000000) (-7205998979/10000000000) pt358.1 hd8.1 (by norm_num)) (imul_nx (-12715383/5000000000) (12715383/5000000000) pt358.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3479945737/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6906983699/10000000000) := sin_encl2 _ (8003/2048) (iadd (-3479945737/5000000000) (-6906983699/10000000000) (imul_py (-3466730453/5000000000) (-6933414267/10000000000) pt358.2 hd8.1 (by norm_num)) (imul_nx (-3303821/1250000000) (3303821/1250000000) pt358.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3615739109/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7180568213/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3479945737/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6906983699/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-618744737/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2437671157/10000000000) := imul_px (-618744737/2500000000) (-2437671157/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2382028177/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1172397117/5000000000) := imul_px (-2382028177/10000000000) (-1172397117/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-483473187/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-427042471/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (959866481/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1179786977/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp303 rp304 h1 h2
  have hx9r : (62835679156490118011/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125701020844878783199/4096000000000000000) := imul_nn (62835679156490118011/2048000000000000000) (125701020844878783199/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2909013/524288) (2912939/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11371/2048) (1963/524288) (by norm_num) hx9
  have hc9r : (7420430591/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3735236019/5000000000) := cos_encl2 _ (11371/2048) (isub (7420430591/10000000000) (3735236019/5000000000) (imul_nn (372271261/500000000) (7445477409/10000000000) pt359.1 hd9.1 (by norm_num)) (imul_nx (-24994629/10000000000) (24994629/10000000000) pt359.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6703568987/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-415485537/625000000) := sin_encl2 _ (11371/2048) (iadd (-6703568987/10000000000) (-415485537/625000000) (imul_py (-3337846093/5000000000) (-6675645393/10000000000) pt359.2 hd9.1 (by norm_num)) (imul_px (-27876801/10000000000) (27876801/10000000000) pt359.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7420430591/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3735236019/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6703568987/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-415485537/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1184786503/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2406118253/10000000000) := imul_nn (1184786503/5000000000) (2406118253/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-107955559/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2122838131/10000000000) := imul_px (-107955559/500000000) (-2122838131/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (217840129/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (697948369/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1199244699/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-471525577/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp306 rp307 h1 h2
  have hx10r : (26339501137257484601/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65864295292573704021/2048000000000000000) := imul_nn (26339501137257484601/819200000000000000) (65864295292573704021/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (772571/1048576) (780837/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1517/2048) (4133/1048576) (by norm_num) hx10
  have hc10r : (7353155221/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1851602301/2500000000) := cos_encl2 _ (1517/2048) (isub (7353155221/10000000000) (1851602301/2500000000) (imul_nn (7379753549/10000000000) (1844952719/2500000000) pt360.1 hd10.1 (by norm_num)) (imul_px (-3324791/1250000000) (3324791/1250000000) pt360.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3359536867/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1355460347/2000000000) := sin_encl2 _ (1517/2048) (iadd (3359536867/5000000000) (1355460347/2000000000) (imul_nn (1687040381/2500000000) (1349642789/2000000000) pt360.2 hd10.1 (by norm_num)) (imul_px (-2908779/1000000000) (2908779/1000000000) pt360.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7353155221/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1851602301/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3359536867/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1355460347/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2223014239/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1129673437/5000000000) := imul_nn (2223014239/10000000000) (1129673437/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (507829501/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2067435793/10000000000) := imul_nn (507829501/2500000000) (2067435793/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2658694497/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2957295243/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (166414661/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1124384639/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp309 rp310 h1 h2
  have hx11r : (137148819075285636347/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137181190661573036967/4096000000000000000) := imul_nn (137148819075285636347/4096000000000000000) (137181190661573036967/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2168107/1048576) (2176725/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4243/2048) (4309/1048576) (by norm_num) hx11
  have hc11r : (-4838906193/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1191694469/2500000000) := cos_encl2 _ (4243/2048) (isub (-4838906193/10000000000) (-1191694469/2500000000) (imul_py (-600357789/1250000000) (-4802821757/10000000000) pt361.1 hd11.1 (by norm_num)) (imul_px (-36043881/10000000000) (36043881/10000000000) pt361.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8751307291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (175817099/200000000) := sin_encl2 _ (4243/2048) (iadd (8751307291/10000000000) (175817099/200000000) (imul_nn (877104409/1000000000) (8771118151/10000000000) pt361.2 hd11.1 (by norm_num)) (imul_nx (-19736799/10000000000) (19736799/10000000000) pt361.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4838906193/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1191694469/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8751307291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (175817099/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1405333287/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-54859091/400000000) := imul_px (-1405333287/10000000000) (-54859091/400000000) hp11 hc11 (by norm_num)
  have hi11 : (1258944657/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (638268267/2500000000) := imul_nn (1258944657/5000000000) (638268267/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (125336121/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (99113623/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3349962619/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3677457707/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp312 rp313 h1 h2
  have hx12r : (284250956575791923633/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142159024527772779637/4096000000000000000) := imul_nn (284250956575791923633/8192000000000000000) (142159024527772779637/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3441813/1048576) (3450731/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6731/2048) (4459/1048576) (by norm_num) hx12
  have hc12r : (-9901163603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9888782851/10000000000) := cos_encl2 _ (6731/2048) (isub (-9901163603/10000000000) (-9888782851/10000000000) (imul_py (-9895017961/10000000000) (-9894928493/10000000000) pt362.1 hd12.1 (by norm_num)) (imul_nx (-3072821/5000000000) (3072821/5000000000) pt362.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1487283623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1403114737/10000000000) := sin_encl2 _ (6731/2048) (iadd (-1487283623/10000000000) (-1403114737/10000000000) (imul_py (-722602857/5000000000) (-722596323/5000000000) pt362.2 hd12.1 (by norm_num)) (imul_nx (-42077909/10000000000) (42077909/10000000000) pt362.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9901163603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9888782851/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1487283623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1403114737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1374686307/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-679851699/2500000000) := imul_px (-1374686307/5000000000) (-679851699/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-206495773/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-96463837/2500000000) := imul_px (-206495773/5000000000) (-96463837/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-374002851/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-283397207/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2936971073/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3291602359/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp315 rp316 h1 h2
  have hx13r : (293407121949275380209/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14673818779106815787/409600000000000000) := imul_nn (293407121949275380209/8192000000000000000) (14673818779106815787/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4614121/1048576) (4623383/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9021/2048) (4631/1048576) (by norm_num) hx13
  have hc13r : (-3069849691/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2985636863/10000000000) := cos_encl2 _ (9021/2048) (isub (-3069849691/10000000000) (-2985636863/10000000000) (imul_py (-1513879021/5000000000) (-23654129/78125000) pt363.1 hd13.1 (by norm_num)) (imul_nx (-42091649/10000000000) (42091649/10000000000) pt363.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2385997521/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4758576577/5000000000) := sin_encl2 _ (9021/2048) (iadd (-2385997521/2500000000) (-4758576577/5000000000) (imul_py (-4765309047/5000000000) (-1191315643/1250000000) pt363.2 hd13.1 (by norm_num)) (imul_nx (-1337199/1000000000) (1337199/1000000000) pt363.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3069849691/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2985636863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2385997521/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4758576577/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-817975503/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-15752097/200000000) := imul_px (-817975503/10000000000) (-15752097/200000000) hp13 hc13 (by norm_num)
  have hi13 : (-508607969/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-502121077/2000000000) := imul_px (-508607969/2000000000) (-502121077/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2313986907/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-960596839/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (98482807/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (390498487/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp318 rp319 h1 h2
  have hx14r : (3773555087398895989/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18872228846251304971/512000000000000000) := imul_nn (3773555087398895989/102400000000000000) (18872228846251304971/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5699015/1048576) (5708345/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2785/512) (4665/1048576) (by norm_num) hx14
  have hc14r : (3306742833/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3340014677/5000000000) := cos_encl2 _ (2785/512) (isub (3306742833/5000000000) (3340014677/5000000000) (imul_nn (332336231/500000000) (1038561/1562500) pt364.1 hd14.1 (by norm_num)) (imul_nx (-16619477/5000000000) (16619477/5000000000) pt364.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3750430527/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3720822713/5000000000) := sin_encl2 _ (2785/512) (iadd (-3750430527/5000000000) (-3720822713/5000000000) (imul_py (-747129021/1000000000) (-747121627/1000000000) pt364.2 hd14.1 (by norm_num)) (imul_px (-7392711/2500000000) (7392711/2500000000) pt364.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3306742833/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3340014677/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3750430527/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3720822713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (839364973/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1713193449/10000000000) := imul_nn (839364973/5000000000) (1713193449/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1923708017/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-944472677/5000000000) := imul_px (-1923708017/10000000000) (-944472677/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-635256961/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-208000229/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1529776789/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-55397419/500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp321 rp322 h1 h2
  have hx15r : (309776570554175490961/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605175171698857331/16000000000000000) := imul_nn (309776570554175490961/8192000000000000000) (605175171698857331/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (30253/262144) (32723/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (123/1024) (1235/262144) (by norm_num) hx15
  have hc15r : (9922190521/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2483397827/2500000000) := cos_encl2 _ (123/1024) (isub (9922190521/10000000000) (2483397827/2500000000) (imul_nn (4963917913/5000000000) (9927946003/10000000000) pt365.1 hd15.1 (by norm_num)) (imul_px (-1129061/2000000000) (1129061/2000000000) pt365.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1799219/15625000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1245057567/10000000000) := sin_encl2 _ (123/1024) (iadd (1799219/15625000) (1245057567/10000000000) (imul_nn (599136107/5000000000) (1198285513/10000000000) pt365.2 hd15.1 (by norm_num)) (imul_px (-23386027/5000000000) (23386027/5000000000) pt365.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9922190521/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2483397827/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1799219/15625000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1245057567/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1214957681/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2458581043/10000000000) := imul_nn (1214957681/5000000000) (2458581043/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (70499753/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (308153903/10000000000) := imul_nn (70499753/2500000000) (308153903/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1794658401/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1125290407/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1247777777/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-799794477/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp324 rp325 h1 h2
  have hx16r : (158579598262811687611/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39654257052666708321/1024000000000000000) := imul_nn (158579598262811687611/4096000000000000000) (39654257052666708321/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (8325/8192) (8403/8192) hx16r (by norm_num)
  have hd16 := dtrig _ (2091/2048) (39/8192) (by norm_num) hx16
  have hc16r : (5184518443/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1316440147/2500000000) := cos_encl2 _ (2091/2048) (isub (5184518443/10000000000) (1316440147/2500000000) (imul_nn (1306277477/2500000000) (5225169123/10000000000) pt366.1 hd16.1 (by norm_num)) (imul_px (-8118293/2000000000) (8118293/2000000000) pt366.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8501316899/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8551164891/10000000000) := sin_encl2 _ (2091/2048) (iadd (8501316899/10000000000) (8551164891/10000000000) (imul_nn (8526192583/10000000000) (8526289207/10000000000) pt366.2 hd16.1 (by norm_num)) (imul_px (-6218921/2500000000) (6218921/2500000000) pt366.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5184518443/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1316440147/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8501316899/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8551164891/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (613903573/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1260628261/10000000000) := imul_nn (613903573/5000000000) (1260628261/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (2013297427/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (12794733/62500000) := imul_nn (2013297427/10000000000) (12794733/62500000) hp16 hs16 (by norm_num)
  have hS16 : (3022465547/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (140448363/400000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (15310393/200000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1247362803/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp327 rp328 h1 h2
  have hx17r : (81023526909956769229/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162085302200163263199/4096000000000000000) := imul_nn (81023526909956769229/2048000000000000000) (162085302200163263199/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (976669/524288) (981731/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3825/2048) (2531/524288) (by norm_num) hx17
  have hc17r : (-118861567/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-287917877/1000000000) := cos_encl2 _ (3825/2048) (isub (-118861567/400000000) (-287917877/1000000000) (imul_py (-2925376017/10000000000) (-365667741/1250000000) pt367.1 hd17.1 (by norm_num)) (imul_px (-23081579/5000000000) (23081579/5000000000) pt367.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4774153263/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1197082807/1250000000) := sin_encl2 _ (3825/2048) (iadd (4774153263/5000000000) (1197082807/1250000000) (imul_nn (9562428777/10000000000) (1912508041/2000000000) pt367.2 hd17.1 (by norm_num)) (imul_nx (-14122251/10000000000) (14122251/10000000000) pt367.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-118861567/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-287917877/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4774153263/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1197082807/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-689495547/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-660711279/10000000000) := imul_px (-689495547/10000000000) (-660711279/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (68473017/312500000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2222102999/10000000000) := imul_nn (68473017/312500000) (2222102999/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (233297/1000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (712624449/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1478328097/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1734732901/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp330 rp331 h1 h2
  have hx18r : (41329064469674071073/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8267763894876645277/204800000000000000) := imul_nn (41329064469674071073/1024000000000000000) (8267763894876645277/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (43601/16384) (43759/16384) hx18r (by norm_num)
  have hd18 := dtrig _ (1365/512) (79/16384) (by norm_num) hx18
  have hc18r : (-557022709/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8868106833/10000000000) := cos_encl2 _ (1365/512) (isub (-557022709/625000000) (-8868106833/10000000000) (imul_py (-8890286763/10000000000) (-4445091707/5000000000) pt368.1 hd18.1 (by norm_num)) (imul_px (-22076581/10000000000) (22076581/10000000000) pt368.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (2267797487/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (577672771/1250000000) := sin_encl2 _ (1365/512) (iadd (2267797487/5000000000) (577672771/1250000000) (imul_nn (2289230979/5000000000) (286157199/625000000) pt368.2 hd18.1 (by norm_num)) (imul_nx (-5358373/1250000000) (5358373/1250000000) pt368.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-557022709/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8868106833/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (2267797487/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (577672771/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-501976413/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-493875357/2500000000) := imul_px (-501976413/2500000000) (-493875357/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (1010370591/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (41646863/400000000) := imul_nn (1010370591/10000000000) (41646863/400000000) hp18 hs18 (by norm_num)
  have hS18 : (81266087/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (54687273/625000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (793405357/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4510637377/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp333 rp334 h1 h2
  have hx19r : (336817319265720596109/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21056051194898015653/512000000000000000) := imul_nn (336817319265720596109/8192000000000000000) (21056051194898015653/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1790863/524288) (1796209/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3503/1024) (2673/524288) (by norm_num) hx19
  have hc19r : (-4813263057/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4799145051/5000000000) := cos_encl2 _ (3503/1024) (isub (-4813263057/5000000000) (-4799145051/5000000000) (imul_py (-9612470573/10000000000) (-9612345643/10000000000) pt369.1 hd19.1 (by norm_num)) (imul_nx (-14055541/10000000000) (14055541/10000000000) pt369.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2805891691/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-676960129/2500000000) := sin_encl2 _ (3503/1024) (iadd (-2805891691/10000000000) (-676960129/2500000000) (imul_py (-2756884019/10000000000) (-689212047/2500000000) pt369.2 hd19.1 (by norm_num)) (imul_nx (-6125959/1250000000) (6125959/1250000000) pt369.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4813263057/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4799145051/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2805891691/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-676960129/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1054587363/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1039467933/5000000000) := imul_px (-1054587363/5000000000) (-1039467933/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-307385851/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-293251543/5000000000) := imul_px (-307385851/5000000000) (-293251543/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-892055189/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-601969749/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3352255083/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3924134291/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp336 rp337 h1 h2
  have hx20r : (342684810504006828159/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171382847637801530383/4096000000000000000) := imul_nn (342684810504006828159/8192000000000000000) (171382847637801530383/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4333267/1048576) (4344109/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4237/1024) (5421/1048576) (by norm_num) hx20
  have hc20r : (-2739585343/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-337019409/625000000) := cos_encl2 _ (4237/1024) (isub (-2739585343/5000000000) (-337019409/625000000) (imul_py (-5435776937/10000000000) (-5435704293/10000000000) pt370.1 hd20.1 (by norm_num)) (imul_nx (-43393749/10000000000) (43393749/10000000000) pt370.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1052711353/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8365374149/10000000000) := sin_encl2 _ (4237/1024) (iadd (-1052711353/1250000000) (-8365374149/10000000000) (imul_py (-2098397143/2500000000) (-8393476401/10000000000) pt370.2 hd20.1 (by norm_num)) (imul_nx (-7025563/2500000000) (7025563/2500000000) pt370.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2739585343/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-337019409/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1052711353/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8365374149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-292288373/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1137231269/10000000000) := imul_px (-292288373/2500000000) (-1137231269/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-898516381/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1764246511/10000000000) := imul_px (-898516381/5000000000) (-1764246511/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-295326387/1000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2341170767/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1555222321/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (107994389/500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp339 rp340 h1 h2
  have hx21r : (348265966173512324071/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1088588025873566393/25600000000000000) := imul_nn (348265966173512324071/8192000000000000000) (1088588025873566393/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5047655/1048576) (5058201/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9869/2048) (5273/1048576) (by norm_num) hx21
  have hc21r : (1012561003/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (139072443/1250000000) := cos_encl2 _ (9869/2048) (isub (1012561003/10000000000) (139072443/1250000000) (imul_nn (212512711/2000000000) (33205531/312500000) pt267.1 hd21.1 (by norm_num)) (imul_nx (-6250319/1250000000) (6250319/1250000000) pt267.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-497436483/500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4968958559/5000000000) := sin_encl2 _ (9869/2048) (iadd (-497436483/500000000) (-4968958559/5000000000) (imul_py (-2485846563/2500000000) (-4971630263/5000000000) pt267.2 hd21.1 (by norm_num)) (imul_px (-333963/625000000) (333963/625000000) pt267.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1012561003/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (139072443/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-497436483/500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4968958559/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (52050711/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (231505877/10000000000) := imul_nn (52050711/2500000000) (231505877/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2070134571/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1021717509/5000000000) := imul_px (-2070134571/10000000000) (-1021717509/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1372530513/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-210966489/1000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-2059649/40000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (58226381/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1704133/8388608) := rpow_mid 22 (by norm_num) rp342 rp343 h1 h2
  have hx22r : (353587437282003254843/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176835447714227216517/4096000000000000000) := imul_nn (353587437282003254843/8192000000000000000) (176835447714227216517/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5728803/1048576) (5739997/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (175/32) (5597/1048576) (by norm_num) hx22
  have hc22r : (6823871249/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6901615497/10000000000) := cos_encl2 _ (175/32) (isub (6823871249/10000000000) (6901615497/10000000000) (imul_nn (686269449/1000000000) (107231129/156250000) pt371.1 hd22.1 (by norm_num)) (imul_nx (-38823241/10000000000) (38823241/10000000000) pt371.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-228437919/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7236646531/10000000000) := sin_encl2 _ (175/32) (iadd (-228437919/312500000) (-7236646531/10000000000) (imul_py (-7273381777/10000000000) (-3636639081/5000000000) pt371.2 hd22.1 (by norm_num)) (imul_px (-36631631/10000000000) (36631631/10000000000) pt371.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6823871249/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6901615497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-228437919/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7236646531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (273923919/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1402052727/10000000000) := imul_nn (273923919/2000000000) (1402052727/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-46406817/312500000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-726233873/5000000000) := imul_px (-46406817/312500000) (-726233873/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1375441431/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-707612163/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-999965197/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-167001873/1250000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (832759/4194304) := rpow_mid 23 (by norm_num) rp345 rp346 h1 h2
  have hx23r : (179336159427121706273/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179378488599142058823/4096000000000000000) := imul_nn (179336159427121706273/4096000000000000000) (179378488599142058823/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1594917/262144) (1597659/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12471/2048) (1371/262144) (by norm_num) hx23
  have hc23r : (9802529311/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9822811207/10000000000) := cos_encl2 _ (12471/2048) (isub (9802529311/10000000000) (9822811207/10000000000) (imul_nn (4906301579/5000000000) (122659217/125000000) pt372.1 hd23.1 (by norm_num)) (imul_nx (-10073847/10000000000) (10073847/10000000000) pt372.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1977504309/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1874837713/10000000000) := sin_encl2 _ (12471/2048) (iadd (-1977504309/10000000000) (-1874837713/10000000000) (imul_py (-1926184183/10000000000) (-1926157839/10000000000) pt372.2 hd23.1 (by norm_num)) (imul_px (-25660063/5000000000) (25660063/5000000000) pt372.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9802529311/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9822811207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1977504309/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1874837713/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1922549989/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (487568047/2500000000) := imul_nn (1922549989/10000000000) (487568047/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-49078003/1250000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-367708079/10000000000) := imul_px (-49078003/1250000000) (-367708079/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (273554279/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (49706401/400000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1196277209/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1703723063/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (804631/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3258733/16777216) := rpow_mid 24 (by norm_num) rp348 rp349 h1 h2
  have hx24r : (363540755707223791391/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181813281580426959187/4096000000000000000) := imul_nn (363540755707223791391/8192000000000000000) (181813281580426959187/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (414251/1048576) (425429/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (205/512) (5589/1048576) (by norm_num) hx24
  have hc24r : (2297045437/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (461493179/500000000) := cos_encl2 _ (205/512) (isub (2297045437/2500000000) (461493179/500000000) (imul_nn (1151119657/1250000000) (1151136009/1250000000) pt373.1 hd24.1 (by norm_num)) (imul_px (-5193877/2500000000) (5193877/2500000000) pt373.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1924320211/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3946866251/10000000000) := sin_encl2 _ (205/512) (iadd (1924320211/5000000000) (3946866251/10000000000) (imul_nn (974431413/2500000000) (3897781021/10000000000) pt373.2 hd24.1 (by norm_num)) (imul_px (-4908523/1000000000) (4908523/1000000000) pt373.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (2297045437/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (461493179/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1924320211/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (3946866251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (440662853/2500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (896384151/5000000000) := imul_nn (440662853/2500000000) (896384151/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (738319251/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (30664881/400000000) := imul_nn (738319251/10000000000) (30664881/400000000) hp24 hs24 (by norm_num)
  have hS24 : (230975997/1000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3035428327/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1654235167/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-468550519/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3150983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1595429/8388608) := rpow_mid 25 (by norm_num) rp351 rp352 h1 h2
  have hx25r : (46026303060298785137/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (184148667064936284691/4096000000000000000) := imul_nn (46026303060298785137/1024000000000000000) (184148667064936284691/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (253037/262144) (255891/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (497/512) (1427/262144) (by norm_num) hx25
  have hc25r : (700273173/1250000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (284605941/500000000) := cos_encl2 _ (497/512) (isub (700273173/1250000000) (284605941/500000000) (imul_nn (2823555133/5000000000) (2823596969/5000000000) pt374.1 hd25.1 (by norm_num)) (imul_px (-22462441/5000000000) (22462441/5000000000) pt374.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8221966667/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (828357077/1000000000) := sin_encl2 _ (497/512) (iadd (8221966667/10000000000) (828357077/1000000000) (imul_nn (412635379/500000000) (8252829857/10000000000) pt374.2 hd25.1 (by norm_num)) (imul_px (-30740913/10000000000) (30740913/10000000000) pt374.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (700273173/1250000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (284605941/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8221966667/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (828357077/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (1052164489/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (541291919/5000000000) := imul_nn (1052164489/10000000000) (541291919/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (772097027/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (787725987/5000000000) := imul_nn (772097027/5000000000) (787725987/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (3361924459/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (823602433/2000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-110041113/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (79793867/1250000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3087427/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (48859/262144) := rpow_mid 26 (by norm_num) rp376 rp377 h1 h2
  have hx26r : (372696921080707247967/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (186392444843722394629/4096000000000000000) := imul_nn (372696921080707247967/8192000000000000000) (186392444843722394629/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1585921/1048576) (1597695/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3109/2048) (5887/1048576) (by norm_num) hx26
  have hc26r : (470981803/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (583119661/10000000000) := cos_encl2 _ (3109/2048) (isub (470981803/10000000000) (583119661/10000000000) (imul_nn (263523289/5000000000) (263527443/5000000000) pt375.1 hd26.1 (by norm_num)) (imul_px (-2242591/400000000) (2242591/400000000) pt375.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9982984581/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4994530017/5000000000) := sin_encl2 _ (3109/2048) (iadd (9982984581/10000000000) (4994530017/5000000000) (imul_nn (156030369/156250000) (9986100999/10000000000) pt375.2 hd26.1 (by norm_num)) (imul_px (-591807/2000000000) (591807/2000000000) pt375.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (470981803/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (583119661/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9982984581/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (4994530017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (86672421/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (5434159/500000000) := imul_nn (86672421/10000000000) (5434159/500000000) hp26 hc26 (by norm_num)
  have hi26 : (1837118633/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (930891961/5000000000) := imul_nn (1837118633/10000000000) (930891961/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (43107461/125000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (845339069/2000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (21588469/125000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1250067429/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-1023652779/5000000000) (-207117879/1250000000) hM hS26 (by norm_num)
  have e2 := imul_nn (12058235143/5000000000) (34919486107/10000000000) hT hI26 (by norm_num)
  have e3 := icmul (1126741473/5000000000) (70644067/250000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (12161323837/5000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (7217661151/2000000000) := iadd (12161323837/5000000000) (7217661151/2000000000) (iadd (2758645591/1250000000) (1330501723/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (12038831961/2500000000) (11806885449/2000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-605501411/5000000000) (-829806777/10000000000) hM hI26 (by norm_num)
  have f3 := icmul (23882542229/5000000000) (12101595493/2500000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (578752649/10000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (12480345609/10000000000) := isub (578752649/10000000000) (12480345609/10000000000) (isub (48985134621/10000000000) (60245430067/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (133/256) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-6580427/1250000000) (-41643389/10000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (25653056341/10000000000) (26003612401/10000000000) hT hi26 (by norm_num)
  have hY := iadd (1024016517/400000000) (6490492253/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (242054319/2000000000) (1517982433/10000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-225450397/2500000000) (-882678093/10000000000) hM hi26 (by norm_num)
  have hYI := isub (261618711/1250000000) (2419784021/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2516479493/10000000000) (-77419281/312500000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-390659765363/2000000000) (-1952339193969/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4363670349/10000000000) (5455875397/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-21229072799/10000000000) (-3384279291/2000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (80165801/1000000000) (101576611/1000000000) hwi hi26 (by norm_num)
  have hZ := iadd (-20427414789/10000000000) (-3181126069/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (37820987/10000000000) (59296189/10000000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-363662035063/10000000000) (-358667871117/10000000000) hw hi26 (by norm_num)
  have hZI := isub (44838211513/1250000000) (90930332813/2500000000) g3 g4 (by norm_num)
  have hPR2 : (2819047671/2500000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (23237119709/10000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (518558369/10000000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (12599644263/10000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2819047671/2500000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (518558369/10000000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (33/64) (133/256) (57209/4096) (48859/262144) (2819047671/2500000000) (518558369/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (28591/2048) ≤ t) (h4 : t ≤ (114391/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28591/2048) ≤ t ∧ t ≤ (114391/8192) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9908885519681384637/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39644899565767181047/4096000000000000000) := imul_nn (9908885519681384637/1024000000000000000) (39644899565767181047/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3558149/1048576) (3560699/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (869/256) (1275/1048576) (by norm_num) hx2
  have hc2r : (-9684855069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1209845269/1250000000) := cos_encl2 _ (869/256) (isub (-9684855069/10000000000) (-1209845269/1250000000) (imul_py (-968181219/1000000000) (-9681805031/10000000000) pt282.1 hd2.1 (by norm_num)) (imul_nx (-3042879/10000000000) (3042879/10000000000) pt282.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-628568437/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2490726993/10000000000) := sin_encl2 _ (869/256) (iadd (-628568437/2500000000) (-2490726993/10000000000) (imul_py (-156406331/625000000) (-500499889/2000000000) pt282.2 hd2.1 (by norm_num)) (imul_nx (-2943113/2500000000) (2943113/2500000000) pt282.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9684855069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1209845269/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-628568437/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2490726993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6756141111/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-210425977/312500000) := imul_px (-6756141111/10000000000) (-210425977/312500000) hp2 hc2 (by norm_num)
  have hi2 : (-438488447/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-433207183/2500000000) := imul_px (-438488447/2500000000) (-433207183/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3243858889/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (102074023/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-438488447/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-433207183/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15705211972641643099/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125671358313135464609/8192000000000000000) := imul_nn (15705211972641643099/1024000000000000000) (125671358313135464609/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1452565/524288) (1454571/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2839/1024) (1003/524288) (by norm_num) hx3
  have hc3r : (-466665613/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2329872563/2500000000) := cos_encl2 _ (2839/1024) (isub (-466665613/500000000) (-2329872563/2500000000) (imul_py (-932640979/1000000000) (-4663196361/5000000000) pt285.1 hd3.1 (by norm_num)) (imul_px (-690247/1000000000) (690247/1000000000) pt285.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7012127/19531250) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (226618737/625000000) := sin_encl2 _ (2839/1024) (iadd (7012127/19531250) (226618737/625000000) (imul_nn (1804025553/5000000000) (360805771/1000000000) pt285.2 hd3.1 (by norm_num)) (imul_nx (-8921041/5000000000) (8921041/5000000000) pt285.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-466665613/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2329872563/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7012127/19531250) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (226618737/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-329637419/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-327739601/625000000) := imul_px (-329637419/625000000) (-327739601/625000000) hp3 hc3 (by norm_num)
  have hi3 : (2020116793/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (512243549/2500000000) := imul_nn (2020116793/10000000000) (512243549/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-406067963/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-24718311/125000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (53232601/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (39518183/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19817771039376064089/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7928979913148357249/409600000000000000) := imul_nn (19817771039376064089/1024000000000000000) (7928979913148357249/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (527863/1048576) (533001/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (259/512) (2569/1048576) (by norm_num) hx4
  have hc4r : (1747137177/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4379727723/5000000000) := cos_encl2 _ (259/512) (isub (1747137177/2000000000) (4379727723/5000000000) (imul_nn (4373778769/5000000000) (8747583793/10000000000) pt288.1 hd4.1 (by norm_num)) (imul_px (-11871653/10000000000) (11871653/10000000000) pt288.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (150754613/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2433512567/5000000000) := sin_encl2 _ (259/512) (iadd (150754613/312500000) (2433512567/5000000000) (imul_nn (4845579103/10000000000) (4845593647/10000000000) pt288.2 hd4.1 (by norm_num)) (imul_px (-21431487/10000000000) (21431487/10000000000) pt288.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1747137177/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4379727723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (150754613/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2433512567/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4228205501/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (852546817/2000000000) := imul_nn (4228205501/10000000000) (852546817/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (2334961187/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2368507273/10000000000) := imul_nn (2334961187/10000000000) (2368507273/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1098932843/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (457053841/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (81285131/312500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2684652737/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (46015439354376677697/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18410521224135094109/819200000000000000) := imul_nn (46015439354376677697/2048000000000000000) (18410521224135094109/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1897355/524288) (1900149/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7417/2048) (1397/524288) (by norm_num) hx5
  have hc5r : (-8882302441/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8857662629/10000000000) := cos_encl2 _ (7417/2048) (isub (-8882302441/10000000000) (-8857662629/10000000000) (imul_py (-221749957/250000000) (-886996679/1000000000) pt291.1 hd5.1 (by norm_num)) (imul_nx (-12304161/10000000000) (12304161/10000000000) pt291.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4641332233/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-918809289/2000000000) := sin_encl2 _ (7417/2048) (iadd (-4641332233/10000000000) (-918809289/2000000000) (imul_py (-18037881/39062500) (-2308840571/5000000000) pt291.2 hd5.1 (by norm_num)) (imul_nx (-23634697/10000000000) (23634697/10000000000) pt291.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8882302441/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8857662629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4641332233/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-918809289/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1924681797/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-238414077/625000000) := imul_px (-1924681797/5000000000) (-238414077/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-502858787/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-197846387/1000000000) := imul_px (-502858787/2500000000) (-197846387/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-412874477/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1529356027/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (147422261/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (706188867/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (51228194984672616511/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (40992231488913649499/1638400000000000000) := imul_nn (51228194984672616511/2048000000000000000) (40992231488913649499/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6463279/1048576) (6469841/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6315/1024) (3281/1048576) (by norm_num) hx6
  have hc6r : (9928895569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4968099611/5000000000) := cos_encl2 _ (6315/1024) (isub (9928895569/10000000000) (4968099611/5000000000) (imul_nn (9932523083/10000000000) (2483142927/2500000000) pt294.1 hd6.1 (by norm_num)) (imul_nx (-1813757/5000000000) (1813757/5000000000) pt294.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-47615901/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-564116853/5000000000) := sin_encl2 _ (6315/1024) (iadd (-47615901/400000000) (-564116853/5000000000) (imul_py (-579659227/5000000000) (-1159312777/10000000000) pt294.2 hd6.1 (by norm_num)) (imul_px (-31079071/10000000000) (31079071/10000000000) pt294.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9928895569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4968099611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-47615901/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-564116853/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3886755413/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1958468531/5000000000) := imul_nn (3886755413/10000000000) (1958468531/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-469265167/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-55207153/1250000000) := imul_px (-469265167/10000000000) (-55207153/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (447051501/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (477516207/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (120423877/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (264531643/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55635517071613749989/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55648651965172057941/2048000000000000000) := imul_nn (55635517071613749989/2048000000000000000) (55648651965172057941/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2131553/1048576) (2138527/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2085/1024) (3487/1048576) (by norm_num) hx7
  have hc7r : (-564619253/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4457491849/10000000000) := cos_encl2 _ (2085/1024) (isub (-564619253/1250000000) (-4457491849/10000000000) (imul_py (-4487235343/10000000000) (-448721053/1000000000) pt96.1 hd7.1 (by norm_num)) (imul_px (-29718681/10000000000) (29718681/10000000000) pt96.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8921734723/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1790325681/2000000000) := sin_encl2 _ (2085/1024) (iadd (8921734723/10000000000) (1790325681/2000000000) (imul_nn (1117082107/1250000000) (279272071/312500000) pt96.2 hd7.1 (by norm_num)) (imul_nx (-14922133/10000000000) (14922133/10000000000) pt96.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-564619253/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4457491849/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8921734723/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1790325681/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1643580673/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-804830349/5000000000) := imul_px (-1643580673/10000000000) (-804830349/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1610879641/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3257222313/10000000000) := imul_nn (1610879641/5000000000) (3257222313/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (18489901/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (777920337/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3342183159/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (880438489/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (59453313118141458491/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (237869397394400042257/8192000000000000000) := imul_nn (59453313118141458491/2048000000000000000) (237869397394400042257/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1021503/262144) (1023425/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (1997/512) (961/262144) (by norm_num) hx8
  have hc8r : (-7281859281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7231363761/10000000000) := cos_encl2 _ (1997/512) (isub (-7281859281/10000000000) (-7231363761/10000000000) (imul_py (-3628317951/5000000000) (-362829357/500000000) pt299.1 hd8.1 (by norm_num)) (imul_nx (-25223379/10000000000) (25223379/10000000000) pt299.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3453549509/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6853848229/10000000000) := sin_encl2 _ (1997/512) (iadd (-3453549509/5000000000) (-6853848229/10000000000) (imul_py (-6880496741/10000000000) (-3440225253/5000000000) pt299.2 hd8.1 (by norm_num)) (imul_nx (-26602277/10000000000) (26602277/10000000000) pt299.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7281859281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7231363761/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3453549509/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6853848229/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2472059787/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-152190969/625000000) := imul_px (-2472059787/10000000000) (-152190969/625000000) hp8 hc8 (by norm_num)
  have hi8 : (-2344835443/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-461586539/2000000000) := imul_px (-2344835443/10000000000) (-461586539/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-376076591/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1657135167/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (249336929/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1213821261/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15705211972648276211/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251342716626169464401/8192000000000000000) := imul_nn (15705211972648276211/512000000000000000) (251342716626169464401/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1452565/262144) (1454571/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (2839/512) (1003/262144) (by norm_num) hx9
  have hc9r : (7370579669/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3711067009/5000000000) := cos_encl2 _ (2839/512) (isub (7370579669/10000000000) (3711067009/5000000000) (imul_nn (7396329773/10000000000) (3698191957/5000000000) pt302.1 hd9.1 (by norm_num)) (imul_nx (-3218763/1250000000) (3218763/1250000000) pt302.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-84479307/125000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-268067843/400000000) := sin_encl2 _ (2839/512) (iadd (-84479307/125000000) (-268067843/400000000) (imul_py (-6730044949/10000000000) (-3364997843/5000000000) pt302.2 hd9.1 (by norm_num)) (imul_px (-28299611/10000000000) (28299611/10000000000) pt302.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7370579669/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3711067009/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-84479307/125000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-268067843/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (583384831/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (296264897/1250000000) := imul_nn (583384831/2500000000) (296264897/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-2158150473/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-84870781/400000000) := imul_px (-2158150473/10000000000) (-84870781/400000000) hp9 hs9 (by norm_num)
  have hS9 : (453156369/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (712984009/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1160802757/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-113493533/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6583321039376600801/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131697505686391976379/4096000000000000000) := imul_nn (6583321039376600801/204800000000000000) (131697505686391976379/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (382221/524288) (386291/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1501/2048) (2035/524288) (by norm_num) hx10
  have hc10r : (7406281257/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7458273853/10000000000) := cos_encl2 _ (1501/2048) (isub (7406281257/10000000000) (7458273853/10000000000) (imul_nn (7432249561/10000000000) (7432305549/10000000000) pt305.1 hd10.1 (by norm_num)) (imul_px (-1623019/625000000) (1623019/625000000) pt305.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3330727633/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6719201977/10000000000) := sin_encl2 _ (1501/2048) (iadd (3330727633/5000000000) (6719201977/10000000000) (imul_nn (3345151711/5000000000) (6690353821/10000000000) pt305.2 hd10.1 (by norm_num)) (imul_px (-7212039/2500000000) (7212039/2500000000) pt305.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7406281257/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7458273853/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3330727633/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6719201977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1109513263/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2254796047/10000000000) := imul_nn (1109513263/5000000000) (2254796047/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1995866133/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1015679389/5000000000) := imul_nn (1995866133/10000000000) (1015679389/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (534436579/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (370972507/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (52191461/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (561705257/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (34279111872275717747/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274297638150780493833/8192000000000000000) := imul_nn (34279111872275717747/1024000000000000000) (274297638150780493833/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (539955/262144) (542157/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4227/2048) (1101/262144) (by norm_num) hx11
  have hc11r : (-4771187081/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1174288829/2500000000) := cos_encl2 _ (4227/2048) (isub (-4771187081/10000000000) (-1174288829/2500000000) (imul_py (-4734192077/10000000000) (-59176879/125000000) pt308.1 hd11.1 (by norm_num)) (imul_px (-9248751/2500000000) (9248751/2500000000) pt308.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (549275703/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8828255981/10000000000) := sin_encl2 _ (4227/2048) (iadd (549275703/625000000) (8828255981/10000000000) (imul_nn (8808294769/10000000000) (440418623/500000000) pt308.2 hd11.1 (by norm_num)) (imul_nx (-19883521/10000000000) (19883521/10000000000) pt308.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4771187081/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1174288829/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (549275703/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8828255981/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-274549459/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-334711543/2500000000) := imul_px (-274549459/2000000000) (-334711543/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2504990781/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2540031299/10000000000) := imul_nn (2504990781/10000000000) (2540031299/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (3248589/25000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (407233471/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3340054157/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3663441813/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (71045966024061918233/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284250956576001259163/8192000000000000000) := imul_nn (71045966024061918233/2048000000000000000) (284250956576001259163/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (429193/131072) (430327/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (6715/2048) (567/131072) (by norm_num) hx12
  have hc12r : (-2477980929/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-618749793/625000000) := cos_encl2 _ (6715/2048) (isub (-2477980929/2500000000) (-618749793/625000000) (imul_py (-4953003273/5000000000) (-4952956929/5000000000) pt311.1 hd12.1 (by norm_num)) (imul_nx (-591717/1000000000) (591717/1000000000) pt311.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1410709633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-264998541/2000000000) := sin_encl2 _ (6715/2048) (iadd (-1410709633/10000000000) (-264998541/2000000000) (imul_py (-1367857569/10000000000) (-1367844769/10000000000) pt311.2 hd12.1 (by norm_num)) (imul_nx (-1339127/312500000) (1339127/312500000) pt311.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2477980929/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-618749793/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1410709633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-264998541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2725773469/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1348096119/5000000000) := imul_px (-2725773469/10000000000) (-1348096119/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-387944359/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-72170429/2000000000) := imul_px (-387944359/10000000000) (-72170429/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1426337869/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-533629177/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1476054899/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (825647417/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (553225/2097152) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (73334467079155986009/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29340712194948483013/819200000000000000) := imul_nn (73334467079155986009/2048000000000000000) (29340712194948483013/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1151235/262144) (1153533/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (9003/2048) (1149/262144) (by norm_num) hx13
  have hc13r : (-1576530249/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3069720051/10000000000) := cos_encl2 _ (9003/2048) (isub (-1576530249/5000000000) (-3069720051/10000000000) (imul_py (-3111405219/10000000000) (-311137533/1000000000) pt314.1 hd13.1 (by norm_num)) (imul_nx (-41655279/10000000000) (41655279/10000000000) pt314.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-148707449/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9489910323/10000000000) := sin_encl2 _ (9003/2048) (iadd (-148707449/156250000) (-9489910323/10000000000) (imul_py (-380145567/400000000) (-2375886971/2500000000) pt314.2 hd13.1 (by norm_num)) (imul_nx (-13637561/10000000000) (13637561/10000000000) pt314.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1576530249/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3069720051/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-148707449/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9489910323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-831771801/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-400856419/5000000000) := imul_px (-831771801/10000000000) (-400856419/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2510640823/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1239230747/5000000000) := imul_px (-2510640823/10000000000) (-1239230747/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-225810967/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-233621399/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (17658759/400000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (412064087/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4258639/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (943166101387537789/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37735550874015155429/1024000000000000000) := imul_nn (943166101387537789/25600000000000000) (37735550874015155429/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5689703/1048576) (5699225/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5561/1024) (4761/1048576) (by norm_num) hx14
  have hc14r : (51145423/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (413440987/625000000) := cos_encl2 _ (5561/1024) (isub (51145423/78125000) (413440987/625000000) (imul_nn (131616021/200000000) (3290434443/5000000000) pt317.1 hd14.1 (by norm_num)) (imul_nx (-17093453/5000000000) (17093453/5000000000) pt317.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7559300009/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-749946227/1000000000) := sin_encl2 _ (5561/1024) (iadd (-7559300009/10000000000) (-749946227/1000000000) (imul_py (-3764709973/5000000000) (-7529342333/10000000000) pt317.2 hd14.1 (by norm_num)) (imul_px (-29880063/10000000000) (29880063/10000000000) pt317.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (51145423/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (413440987/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7559300009/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-749946227/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (205589113/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (167913047/1000000000) := imul_nn (205589113/1250000000) (167913047/1000000000) hp14 hc14 (by norm_num)
  have hi14 : (-383762477/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1884097963/10000000000) := imul_px (-383762477/2000000000) (-1884097963/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-306698383/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-94920361/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-147734341/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1059969789/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (513587/2097152) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (77425863299686439161/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1210064728728067069/32000000000000000) := imul_nn (77425863299686439161/2048000000000000000) (1210064728728067069/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (55711/524288) (60513/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (227/2048) (2401/524288) (by norm_num) hx15
  have hc15r : (9933465717/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4971850541/5000000000) := cos_encl2 _ (227/2048) (isub (9933465717/10000000000) (4971850541/5000000000) (imul_nn (993853129/1000000000) (9938635509/10000000000) pt320.1 hd15.1 (by norm_num)) (imul_px (-5065573/10000000000) (5065573/10000000000) pt320.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (530302139/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1151644719/10000000000) := sin_encl2 _ (227/2048) (iadd (530302139/5000000000) (1151644719/10000000000) (imul_nn (553059349/5000000000) (1106130299/10000000000) pt320.2 hd15.1 (by norm_num)) (imul_px (-2275721/500000000) (2275721/500000000) pt320.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9933465717/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4971850541/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (530302139/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1151644719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2407078607/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2435186199/10000000000) := imul_nn (2407078607/10000000000) (2435186199/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (64251439/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (141017379/5000000000) := imul_nn (64251439/2500000000) (141017379/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1793681841/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2245345477/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-610168827/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-777935031/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (124163/524288) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39635542078765365811/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79289799131458292079/2048000000000000000) := imul_nn (39635542078765365811/1024000000000000000) (79289799131458292079/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (528203/524288) (533173/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2073/2048) (2485/524288) (by norm_num) hx16
  have hc16r : (5259651551/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5340097781/10000000000) := cos_encl2 _ (2073/2048) (isub (5259651551/10000000000) (5340097781/10000000000) (imul_nn (5299844899/10000000000) (5299904433/10000000000) pt323.1 hd16.1 (by norm_num)) (imul_px (-10048337/2500000000) (10048337/2500000000) pt323.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8454820607/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2126289107/2500000000) := sin_encl2 _ (2073/2048) (iadd (8454820607/10000000000) (2126289107/2500000000) (imul_nn (847994089/1000000000) (1696007229/2000000000) pt323.2 hd16.1 (by norm_num)) (imul_px (-25120283/10000000000) (25120283/10000000000) pt323.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5259651551/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5340097781/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8454820607/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2126289107/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (616091417/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (632326661/5000000000) := imul_nn (616091417/5000000000) (632326661/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1980717681/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2014209247/10000000000) := imul_nn (1980717681/10000000000) (2014209247/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (121034587/400000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3509998799/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (760380027/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (154534277/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3850025/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (20251100679971099029/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324094107640036984401/8192000000000000000) := imul_nn (20251100679971099029/512000000000000000) (324094107640036984401/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1943673/1048576) (1953671/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1903/1024) (4999/1048576) (by norm_num) hx17
  have hc17r : (-1441126237/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-139539407/500000000) := cos_encl2 _ (1903/1024) (isub (-1441126237/5000000000) (-139539407/500000000) (imul_py (-113461457/400000000) (-2836504189/10000000000) pt326.1 hd17.1 (by norm_num)) (imul_px (-45716049/10000000000) (45716049/10000000000) pt326.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1196954511/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9602790973/10000000000) := sin_encl2 _ (1903/1024) (iadd (1196954511/1250000000) (9602790973/10000000000) (imul_nn (9589159043/10000000000) (4794634009/5000000000) pt326.2 hd17.1 (by norm_num)) (imul_nx (-2704591/2000000000) (2704591/2000000000) pt326.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1441126237/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-139539407/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1196954511/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9602790973/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-66141749/1000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-126675731/2000000000) := imul_px (-66141749/1000000000) (-126675731/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (1086611237/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2203642447/10000000000) := imul_nn (1086611237/5000000000) (2203642447/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (472889437/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (179788759/625000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2933602501/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3439916663/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3737377/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (10329827366247793673/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16531625787880129523/409600000000000000) := imul_nn (10329827366247793673/256000000000000000) (16531625787880129523/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (347573/131072) (348875/131072) hx18r (by norm_num)
  have hd18 := dtrig _ (5441/2048) (651/131072) (by norm_num) hx18
  have hc18r : (-1774115453/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8824170259/10000000000) := cos_encl2 _ (5441/2048) (isub (-1774115453/2000000000) (-8824170259/10000000000) (imul_py (-4423714163/5000000000) (-4423659599/5000000000) pt329.1 hd18.1 (by norm_num)) (imul_px (-23148939/10000000000) (23148939/10000000000) pt329.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (923358977/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2352369027/5000000000) := sin_encl2 _ (5441/2048) (iadd (923358977/2000000000) (2352369027/5000000000) (imul_nn (186429509/400000000) (2330397607/5000000000) pt329.2 hd18.1 (by norm_num)) (imul_nx (-1098571/250000000) (1098571/250000000) pt329.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1774115453/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8824170259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (923358977/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2352369027/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-988027199/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1943644563/10000000000) := imul_px (-988027199/5000000000) (-1943644563/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1016912413/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1048051107/10000000000) := imul_nn (1016912413/10000000000) (1048051107/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (388392787/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (932975581/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1975257457/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (448796777/1000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (56779/262144) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (84184454853320781909/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42102164908241341547/1024000000000000000) := imul_nn (84184454853320781909/2048000000000000000) (42102164908241341547/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (893013/262144) (895659/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6987/2048) (1323/262144) (by norm_num) hx19
  have hc19r : (-4825548003/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-300751483/312500000) := cos_encl2 _ (6987/2048) (isub (-4825548003/5000000000) (-300751483/312500000) (imul_py (-9637633101/10000000000) (-9637510361/10000000000) pt332.1 hd19.1 (by norm_num)) (imul_nx (-2692581/2000000000) (2692581/2000000000) pt332.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-27162281/100000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1309457427/5000000000) := sin_encl2 _ (6987/2048) (iadd (-27162281/100000000) (-1309457427/5000000000) (imul_py (-166724279/625000000) (-266755449/1000000000) pt332.2 hd19.1 (by norm_num)) (imul_nx (-12159909/2500000000) (12159909/2500000000) pt332.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4825548003/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-300751483/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-27162281/100000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1309457427/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1045188103/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2060676667/10000000000) := imul_px (-1045188103/5000000000) (-2060676667/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-2941603/50000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-112151083/2000000000) := imul_px (-2941603/50000000) (-112151083/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1701983419/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-563850543/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1681097157/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (785442471/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1769149/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (85650981433155223959/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (342684810504217078817/8192000000000000000) := imul_nn (85650981433155223959/2048000000000000000) (342684810504217078817/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4322591/1048576) (4333281/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8453/2048) (5345/1048576) (by norm_num) hx20
  have hc20r : (-5564055761/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5478985973/10000000000) := cos_encl2 _ (8453/2048) (isub (-5564055761/10000000000) (-5478985973/10000000000) (imul_py (-1104311347/2000000000) (-5521484999/10000000000) pt335.1 hd20.1 (by norm_num)) (imul_nx (-21249513/5000000000) (21249513/5000000000) pt335.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8365555867/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16618313/20000000) := sin_encl2 _ (8453/2048) (iadd (-8365555867/10000000000) (-16618313/20000000) (imul_py (-8337410343/10000000000) (-1042162753/1250000000) pt335.2 hd20.1 (by norm_num)) (imul_nx (-7036381/2500000000) (7036381/2500000000) pt335.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5564055761/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5478985973/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8365555867/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-16618313/20000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1173453771/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1142067953/10000000000) := imul_px (-1173453771/10000000000) (-1142067953/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1764287329/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1732003221/10000000000) := imul_px (-1764287329/10000000000) (-1732003221/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-287543719/1000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2269769039/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (319581397/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1097604567/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3449737/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (87045941016923454271/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2176662288585766807/51200000000000000) := imul_nn (87045941016923454271/2048000000000000000) (2176662288585766807/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1259171/262144) (1261917/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (1231/256) (1373/262144) (by norm_num) hx21
  have hc21r : (227104397/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1012697969/10000000000) := cos_encl2 _ (1231/256) (isub (227104397/2500000000) (1012697969/10000000000) (imul_nn (96055119/1000000000) (960564367/10000000000) pt338.1 hd21.1 (by norm_num)) (imul_nx (-26066801/5000000000) (26066801/5000000000) pt338.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4979394963/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2487147833/2500000000) := sin_encl2 _ (1231/256) (iadd (-4979394963/5000000000) (-2487147833/2500000000) (imul_py (-9953758893/10000000000) (-1990724473/2000000000) pt338.2 hd21.1 (by norm_num)) (imul_px (-5031033/10000000000) (5031033/10000000000) pt338.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (227104397/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1012697969/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4979394963/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2487147833/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (184580583/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (20823131/1000000000) := imul_nn (184580583/10000000000) (20823131/1000000000) hp21 hc21 (by norm_num)
  have hi21 : (-409545971/2000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2021445663/10000000000) := imul_px (-409545971/2000000000) (-2021445663/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2690856607/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2061537729/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-44982287/1000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (173763471/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3367361/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (88375994783940651443/2048000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353587437282213734283/8192000000000000000) := imul_nn (88375994783940651443/2048000000000000000) (353587437282213734283/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5718121/1048576) (5729175/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11179/2048) (5527/1048576) (by norm_num) hx22
  have hc22r : (3374525661/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6826558793/10000000000) := cos_encl2 _ (11179/2048) (isub (3374525661/5000000000) (6826558793/10000000000) (imul_nn (678775791/1000000000) (1357570441/2000000000) pt341.1 hd22.1 (by norm_num)) (imul_nx (-9676647/2500000000) (9676647/2500000000) pt341.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-461196693/625000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1826872027/2500000000) := sin_encl2 _ (11179/2048) (iadd (-461196693/625000000) (-1826872027/2500000000) (imul_py (-1835842151/2500000000) (-229477081/312500000) pt341.2 hd22.1 (by norm_num)) (imul_px (-8944621/2500000000) (8944621/2500000000) pt341.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3374525661/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6826558793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-461196693/625000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1826872027/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1338344949/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (171270131/1250000000) := imul_nn (1338344949/10000000000) (171270131/1250000000) hp22 hc22 (by norm_num)
  have hi22 : (-1481071241/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-90567727/625000000) := imul_px (-1481071241/10000000000) (-90567727/625000000) hp22 hs22 (by norm_num)
  have hS22 : (-676255829/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-691376681/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1930894111/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1275320161/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1645243/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (44823457563801668873/1024000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (358672318854454006377/8192000000000000000) := imul_nn (44823457563801668873/1024000000000000000) (358672318854454006377/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (99513/16384) (99687/16384) hx23r (by norm_num)
  have hd23 := dtrig _ (6225/1024) (87/16384) (by norm_num) hx23
  have hc23r : (391262839/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2450808207/2500000000) := cos_encl2 _ (6225/1024) (isub (391262839/400000000) (2450808207/2500000000) (imul_nn (1224041609/1250000000) (9792470931/10000000000) pt344.1 hd23.1 (by norm_num)) (imul_nx (-10761897/10000000000) (10761897/10000000000) pt344.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2078698643/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-987336439/5000000000) := sin_encl2 _ (6225/1024) (iadd (-2078698643/10000000000) (-987336439/5000000000) (imul_py (-126668753/625000000) (-2026671473/10000000000) pt344.2 hd23.1 (by norm_num)) (imul_px (-10399719/2000000000) (10399719/2000000000) pt344.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (391262839/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2450808207/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2078698643/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-987336439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (947542871/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1922690891/10000000000) := imul_nn (947542871/5000000000) (1922690891/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-203845763/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-382573967/10000000000) := imul_px (-203845763/5000000000) (-382573967/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (135643521/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (123131421/1000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2338585637/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-103618383/625000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3178815/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3218529/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (90863737063451105591/2048000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (363540755707434499613/8192000000000000000) := imul_nn (90863737063451105591/2048000000000000000) (363540755707434499613/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (403447/1048576) (414729/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (799/2048) (5641/1048576) (by norm_num) hx24
  have hc24r : (461398859/500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1853806087/2000000000) := cos_encl2 _ (799/2048) (isub (461398859/500000000) (1853806087/2000000000) (imul_nn (9248436891/10000000000) (2312142681/2500000000) pt347.1 hd24.1 (by norm_num)) (imul_px (-20459711/10000000000) (20459711/10000000000) pt347.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (3753339283/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1926451481/5000000000) := sin_encl2 _ (799/2048) (iadd (3753339283/10000000000) (1926451481/5000000000) (imul_nn (760618721/2000000000) (23769679/62500000) pt347.2 hd24.1 (by norm_num)) (imul_px (-24877161/5000000000) (24877161/5000000000) pt347.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (461398859/500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1853806087/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (3753339283/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1926451481/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1748444573/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (355632821/2000000000) := imul_nn (1748444573/10000000000) (355632821/2000000000) hp24 hc24 (by norm_num)
  have hi24 : (711153221/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (369569061/5000000000) := imul_nn (711153221/10000000000) (369569061/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (2291018657/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (601895663/2000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-50857263/312500000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-459378003/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3111611/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (787747/4194304) := rpow_mid 25 (by norm_num) rp378 rp379 h1 h2
  have hx25r : (11503859838597464537/256000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368210424482601103709/8192000000000000000) := imul_nn (11503859838597464537/256000000000000000) (368210424482601103709/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1001021/1048576) (1012163/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (983/1024) (5571/1048576) (by norm_num) hx25
  have hc25r : (355744819/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2889520827/5000000000) := cos_encl2 _ (983/1024) (isub (355744819/625000000) (2889520827/5000000000) (imul_nn (716929863/1250000000) (2867759927/5000000000) pt350.1 hd25.1 (by norm_num)) (imul_px (-217609/50000000) (217609/50000000) pt350.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (326444147/400000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4111082001/5000000000) := sin_encl2 _ (983/1024) (iadd (326444147/400000000) (4111082001/5000000000) (imul_nn (8191576031/10000000000) (4095845823/5000000000) pt350.2 hd25.1 (by norm_num)) (imul_px (-7618089/2500000000) (7618089/2500000000) pt350.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (355744819/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (2889520827/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (326444147/400000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (4111082001/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (1055659763/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (542691079/5000000000) := imul_nn (1055659763/10000000000) (542691079/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (378402769/2500000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1544233567/10000000000) := imul_nn (378402769/2500000000) (1544233567/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (167333921/500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4094860473/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-5691067/500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (625477561/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have e1 := imul_py (-1967452493/10000000000) (-797450717/5000000000) hM hS25 (by norm_num)
  have e2 := imul_px (-1589372181/10000000000) (8734009239/10000000000) hT hI25 (by norm_num)
  have e3 := icmul (1055659763/400000000) (542691079/200000000) (((25:ℕ)):ℝ) (by positivity) hr25 (by norm_num)
  have hPR : (22834669401/10000000000) ≤ PRe 25 σ t ∧ PRe 25 σ t ≤ (6854732351/2000000000) := iadd (22834669401/10000000000) (6854732351/2000000000) (iadd (-1778412337/5000000000) (1427821561/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (46721134133/10000000000) (1786862123/312500000) hT hS25 (by norm_num)
  have f2 := imul_nx (-150261211/5000000000) (54687597/10000000000) hM hI25 (by norm_num)
  have f3 := icmul (378402769/100000000) (1544233567/400000000) (((25:ℕ)):ℝ) (by positivity) hi25 (by norm_num)
  have hPI : (8060607361/10000000000) ≤ PIm 25 σ t ∧ PIm 25 σ t ≤ (9819916729/5000000000) := isub (8060607361/10000000000) (9819916729/5000000000) (isub (5833305817/1250000000) (28740055179/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (133/256) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (5/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-521492209/10000000000) (-100617571/2000000000) hM hr25 (by norm_num)
  have u2 := imul_nn (21130690563/10000000000) (21563283931/10000000000) hT hi25 (by norm_num)
  have hY := iadd (10304599177/5000000000) (5265049019/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (14737484513/10000000000) (1515599981/1000000000) hT hr25 (by norm_num)
  have v2 := imul_py (-185488993/2500000000) (-360665139/5000000000) hM hi25 (by norm_num)
  have hYI := isub (15458814791/10000000000) (7948977891/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1257476807/5000000000) (-2475891113/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-61011772831/312500000) (-390283463001/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1363325119/2500000000) (1636376381/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-52976871727/2500000000) (-206003274027/10000000000) hw hr25 (by norm_num)
  have g2 := imul_nn (257943/3125000) (202155787/2000000000) hwi hi25 (by norm_num)
  have hZ := iadd (-52770517327/2500000000) (-51248123773/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (143920747/2500000000) (177609373/2500000000) hwi hr25 (by norm_num)
  have g4 := imul_py (-301492568281/10000000000) (-73842171547/2500000000) hw hi25 (by norm_num)
  have hZI := isub (36993046147/1250000000) (302203005773/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2320192893/2000000000) ≤ PRe2 25 σ t ∧ PRe2 25 σ t ≤ (11642877131/5000000000) := PRe2_encl 25 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10981107/100000000) ≤ PIm2 25 σ t ∧ PIm2 25 σ t ≤ (1614721177/1250000000) := PIm2_encl 25 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2320192893/2000000000)^2 ≤ PRe2 25 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (10981107/100000000)^2 ≤ PIm2 25 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 25 σ t (133/256) (67/128) (114391/8192) (787747/4194304) (2320192893/2000000000) (10981107/100000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp25.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (114391/8192) ≤ t) (h4 : t ≤ (57209/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114391/8192) ≤ t ∧ t ≤ (57209/4096) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (39644899565663085237/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19827128526352376153/2048000000000000000) := imul_nn (39644899565663085237/4096000000000000000) (19827128526352376153/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (445087/131072) (445409/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6957/2048) (161/131072) (by norm_num) hx2
  have hc2r : (-1209847081/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9672563489/10000000000) := cos_encl2 _ (6957/2048) (isub (-1209847081/1250000000) (-9672563489/10000000000) (imul_py (-9675673719/10000000000) (-4837833209/5000000000) pt247.1 hd2.1 (by norm_num)) (imul_nx (-3102929/10000000000) (3102929/10000000000) pt247.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-634503999/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2514244199/10000000000) := sin_encl2 _ (6957/2048) (iadd (-634503999/2500000000) (-2514244199/10000000000) (imul_py (-2526131051/10000000000) (-315766143/1250000000) pt247.2 hd2.1 (by norm_num)) (imul_nx (-2376989/2000000000) (2376989/2000000000) pt247.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1209847081/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9672563489/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-634503999/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2514244199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6751900813/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6729318779/10000000000) := imul_px (-6751900813/10000000000) (-6729318779/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1770516347/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-349837987/2000000000) := imul_px (-1770516347/10000000000) (-349837987/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3248099187/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3270681221/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1770516347/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-349837987/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (62835679156463579299/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62850510422464763791/4096000000000000000) := imul_nn (62835679156463579299/4096000000000000000) (62850510422464763791/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2909137/1048576) (2913327/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2843/1024) (2095/1048576) (by norm_num) hx3
  have hc3r : (-9347568443/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9333278063/10000000000) := cos_encl2 _ (2843/1024) (isub (-9347568443/10000000000) (-9333278063/10000000000) (imul_py (-373617303/400000000) (-9340413931/10000000000) pt353.1 hd3.1 (by norm_num)) (imul_px (-1783967/2500000000) (1783967/2500000000) pt353.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3552930161/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3590260683/10000000000) := sin_encl2 _ (2843/1024) (iadd (3552930161/10000000000) (3590260683/10000000000) (imul_nn (3571591857/10000000000) (3571598987/10000000000) pt353.2 hd3.1 (by norm_num)) (imul_nx (-291589/156250000) (291589/156250000) pt353.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9347568443/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9333278063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3552930161/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3590260683/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5282254787/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5251591657/10000000000) := imul_px (-5282254787/10000000000) (-5251591657/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1999140951/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (8115339/40000000) := imul_nn (1999140951/10000000000) (8115339/40000000) hp3 hs3 (by norm_num)
  have hS3 : (-5085389/25000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-495227609/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (57156151/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (55928963/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (79289799131379362289/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3965425705267935151/204800000000000000) := imul_nn (79289799131379362289/4096000000000000000) (3965425705267935151/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (266497/524288) (269055/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (523/1024) (1279/524288) (by norm_num) hx4
  have hc4r : (4355934323/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (218393609/250000000) := cos_encl2 _ (523/1024) (isub (4355934323/5000000000) (218393609/250000000) (imul_nn (8723793523/10000000000) (8723819483/10000000000) pt354.1 hd4.1 (by norm_num)) (imul_px (-11924877/10000000000) (11924877/10000000000) pt354.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4866952229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2454765137/5000000000) := sin_encl2 _ (523/1024) (iadd (4866952229/10000000000) (2454765137/5000000000) (imul_nn (2444116989/5000000000) (195529941/400000000) pt354.2 hd4.1 (by norm_num)) (imul_px (-21281749/10000000000) (21281749/10000000000) pt354.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4355934323/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (218393609/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4866952229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2454765137/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2108338797/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2125597617/5000000000) := imul_nn (2108338797/5000000000) (2125597617/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1177839637/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2389192133/10000000000) := imul_nn (1177839637/5000000000) (2389192133/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1091260997/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1135142399/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1292151939/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (667209237/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (184105212241142406297/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9207433353249334291/409600000000000000) := imul_nn (184105212241142406297/8192000000000000000) (9207433353249334291/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3800273/1048576) (3805999/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1857/512) (2863/1048576) (by norm_num) hx5
  have hc5r : (-8857806287/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-220807437/250000000) := cos_encl2 _ (1857/512) (isub (-8857806287/10000000000) (-220807437/250000000) (imul_py (-8845068369/10000000000) (-4422517699/5000000000) pt355.1 hd5.1 (by norm_num)) (imul_nx (-6368959/5000000000) (6368959/5000000000) pt355.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2344711299/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-928220919/2000000000) := sin_encl2 _ (1857/512) (iadd (-2344711299/5000000000) (-928220919/2000000000) (imul_py (-1166318073/2500000000) (-4665254901/10000000000) pt355.2 hd5.1 (by norm_num)) (imul_nx (-12075153/5000000000) (12075153/5000000000) pt355.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8857806287/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-220807437/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2344711299/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-928220919/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-767749517/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1901850761/5000000000) := imul_px (-767749517/2000000000) (-1901850761/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2032276287/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1998729849/10000000000) := imul_px (-2032276287/10000000000) (-1998729849/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1656225591/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-383354181/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (552027591/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (670107099/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (204961157444359598311/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20500953495023742901/819200000000000000) := imul_nn (204961157444359598311/8192000000000000000) (20500953495023742901/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6469375/1048576) (6476033/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6321/1024) (3329/1048576) (by norm_num) hx6
  have hc6r : (9935648203/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (49713449/50000000) := cos_encl2 _ (6321/1024) (isub (9935648203/10000000000) (49713449/50000000) (imul_nn (2484785989/2500000000) (9939194047/10000000000) pt356.1 hd6.1 (by norm_num)) (imul_nx (-3495753/10000000000) (3495753/10000000000) pt356.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-283163749/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1069539899/10000000000) := sin_encl2 _ (6321/1024) (iadd (-283163749/2500000000) (-1069539899/10000000000) (imul_py (-1101100223/10000000000) (-68818417/625000000) pt356.2 hd6.1 (by norm_num)) (imul_px (-31554773/10000000000) (31554773/10000000000) pt356.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9935648203/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (49713449/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-283163749/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1069539899/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (486174849/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (783899141/2000000000) := imul_nn (486174849/1250000000) (783899141/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-89300511/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-209340503/5000000000) := imul_px (-89300511/2000000000) (-209340503/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2233173201/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2386078981/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (26381259/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (251426093/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (222594607860479468189/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27830893429339093659/1024000000000000000) := imul_nn (222594607860479468189/8192000000000000000) (27830893429339093659/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (534535/262144) (536313/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4183/2048) (889/262144) (by norm_num) hx7
  have hc7r : (-4574081243/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4513636027/10000000000) := cos_encl2 _ (4183/2048) (isub (-4574081243/10000000000) (-4513636027/10000000000) (imul_py (-45438717/100000000) (-454384557/1000000000) pt357.1 hd7.1 (by norm_num)) (imul_px (-30209543/10000000000) (30209543/10000000000) pt357.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (889258229/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115431559/1250000000) := sin_encl2 _ (4183/2048) (iadd (889258229/1000000000) (1115431559/1250000000) (imul_nn (1113498971/1250000000) (4454021497/5000000000) pt357.2 hd7.1 (by norm_num)) (imul_nx (-7704739/5000000000) (7704739/5000000000) pt357.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4574081243/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4513636027/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (889258229/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1115431559/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1664367511/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1629935121/10000000000) := imul_px (-1664367511/10000000000) (-1629935121/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (401403993/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3246969957/10000000000) := imul_nn (401403993/1250000000) (3246969957/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (56880569/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (37807193/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (165837849/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (69967921/200000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (237869397394191164291/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118962771158012710943/4096000000000000000) := imul_nn (237869397394191164291/8192000000000000000) (118962771158012710943/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2046845/524288) (2050691/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8003/2048) (1923/524288) (by norm_num) hx8
  have hc8r : (-3615739109/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7180568213/10000000000) := cos_encl2 _ (8003/2048) (isub (-3615739109/5000000000) (-7180568213/10000000000) (imul_py (-1801511863/2500000000) (-7205998979/10000000000) pt358.1 hd8.1 (by norm_num)) (imul_nx (-12715383/5000000000) (12715383/5000000000) pt358.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3479945737/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6906983699/10000000000) := sin_encl2 _ (8003/2048) (iadd (-3479945737/5000000000) (-6906983699/10000000000) (imul_py (-3466730453/5000000000) (-6933414267/10000000000) pt358.2 hd8.1 (by norm_num)) (imul_nx (-3303821/1250000000) (3303821/1250000000) pt358.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3615739109/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7180568213/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3479945737/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6906983699/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1227478163/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-48359017/200000000) := imul_px (-1227478163/5000000000) (-48359017/200000000) hp8 hc8 (by norm_num)
  have hi8 : (-2362757529/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-581456321/2500000000) := imul_px (-2362757529/10000000000) (-581456321/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-471537659/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-166180699/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (953999451/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (586285383/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (62835679156490118011/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125701020844878783199/4096000000000000000) := imul_nn (62835679156490118011/2048000000000000000) (125701020844878783199/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2909013/524288) (2912939/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11371/2048) (1963/524288) (by norm_num) hx9
  have hc9r : (7420430591/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3735236019/5000000000) := cos_encl2 _ (11371/2048) (isub (7420430591/10000000000) (3735236019/5000000000) (imul_nn (372271261/500000000) (7445477409/10000000000) pt359.1 hd9.1 (by norm_num)) (imul_nx (-24994629/10000000000) (24994629/10000000000) pt359.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6703568987/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-415485537/625000000) := sin_encl2 _ (11371/2048) (iadd (-6703568987/10000000000) (-415485537/625000000) (imul_py (-3337846093/5000000000) (-6675645393/10000000000) pt359.2 hd9.1 (by norm_num)) (imul_px (-27876801/10000000000) (27876801/10000000000) pt359.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7420430591/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3735236019/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6703568987/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-415485537/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2349322219/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (298194377/1250000000) := imul_nn (2349322219/10000000000) (298194377/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-1070329461/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2104695983/10000000000) := imul_px (-1070329461/5000000000) (-2104695983/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (463171583/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (361874013/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1186659471/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-932125217/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (26339501137257484601/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65864295292573704021/2048000000000000000) := imul_nn (26339501137257484601/819200000000000000) (65864295292573704021/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (772571/1048576) (780837/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1517/2048) (4133/1048576) (by norm_num) hx10
  have hc10r : (7353155221/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1851602301/2500000000) := cos_encl2 _ (1517/2048) (isub (7353155221/10000000000) (1851602301/2500000000) (imul_nn (7379753549/10000000000) (1844952719/2500000000) pt360.1 hd10.1 (by norm_num)) (imul_px (-3324791/1250000000) (3324791/1250000000) pt360.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3359536867/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1355460347/2000000000) := sin_encl2 _ (1517/2048) (iadd (3359536867/5000000000) (1355460347/2000000000) (imul_nn (1687040381/2500000000) (1349642789/2000000000) pt360.2 hd10.1 (by norm_num)) (imul_px (-2908779/1000000000) (2908779/1000000000) pt360.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7353155221/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1851602301/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3359536867/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1355460347/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1101554607/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (559779063/2500000000) := imul_nn (1101554607/5000000000) (559779063/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (12582059/62500000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (102446179/500000000) := imul_nn (12582059/62500000) (102446179/500000000) hp10 hs10 (by norm_num)
  have hS10 : (2666280797/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1481432139/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (826469969/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1116798363/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (137148819075285636347/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137181190661573036967/4096000000000000000) := imul_nn (137148819075285636347/4096000000000000000) (137181190661573036967/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2168107/1048576) (2176725/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4243/2048) (4309/1048576) (by norm_num) hx11
  have hc11r : (-4838906193/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1191694469/2500000000) := cos_encl2 _ (4243/2048) (isub (-4838906193/10000000000) (-1191694469/2500000000) (imul_py (-600357789/1250000000) (-4802821757/10000000000) pt361.1 hd11.1 (by norm_num)) (imul_px (-36043881/10000000000) (36043881/10000000000) pt361.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8751307291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (175817099/200000000) := sin_encl2 _ (4243/2048) (iadd (8751307291/10000000000) (175817099/200000000) (imul_nn (877104409/1000000000) (8771118151/10000000000) pt361.2 hd11.1 (by norm_num)) (imul_nx (-19736799/10000000000) (19736799/10000000000) pt361.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4838906193/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1191694469/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8751307291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (175817099/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-696115587/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-84918183/625000000) := imul_px (-696115587/5000000000) (-84918183/625000000) hp11 hc11 (by norm_num)
  have hi11 : (2494414913/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (126463521/500000000) := imul_nn (2494414913/10000000000) (126463521/500000000) hp11 hs11 (by norm_num)
  have hS11 : (1274049623/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (32083467/200000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1660442441/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3646068783/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (284250956575791923633/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142159024527772779637/4096000000000000000) := imul_nn (284250956575791923633/8192000000000000000) (142159024527772779637/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3441813/1048576) (3450731/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6731/2048) (4459/1048576) (by norm_num) hx12
  have hc12r : (-9901163603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9888782851/10000000000) := cos_encl2 _ (6731/2048) (isub (-9901163603/10000000000) (-9888782851/10000000000) (imul_py (-9895017961/10000000000) (-9894928493/10000000000) pt362.1 hd12.1 (by norm_num)) (imul_nx (-3072821/5000000000) (3072821/5000000000) pt362.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1487283623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1403114737/10000000000) := sin_encl2 _ (6731/2048) (iadd (-1487283623/10000000000) (-1403114737/10000000000) (imul_py (-722602857/5000000000) (-722596323/5000000000) pt362.2 hd12.1 (by norm_num)) (imul_nx (-42077909/10000000000) (42077909/10000000000) pt362.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9901163603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9888782851/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1487283623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1403114737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-680703611/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2693138231/10000000000) := imul_px (-680703611/2500000000) (-2693138231/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-102250541/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-191064057/5000000000) := imul_px (-102250541/2500000000) (-191064057/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1448764821/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1088964881/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1455941359/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3263940669/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (553225/2097152) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (293407121949275380209/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14673818779106815787/409600000000000000) := imul_nn (293407121949275380209/8192000000000000000) (14673818779106815787/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4614121/1048576) (4623383/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9021/2048) (4631/1048576) (by norm_num) hx13
  have hc13r : (-3069849691/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2985636863/10000000000) := cos_encl2 _ (9021/2048) (isub (-3069849691/10000000000) (-2985636863/10000000000) (imul_py (-1513879021/5000000000) (-23654129/78125000) pt363.1 hd13.1 (by norm_num)) (imul_nx (-42091649/10000000000) (42091649/10000000000) pt363.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2385997521/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4758576577/5000000000) := sin_encl2 _ (9021/2048) (iadd (-2385997521/2500000000) (-4758576577/5000000000) (imul_py (-4765309047/5000000000) (-1191315643/1250000000) pt363.2 hd13.1 (by norm_num)) (imul_nx (-1337199/1000000000) (1337199/1000000000) pt363.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3069849691/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2985636863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2385997521/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4758576577/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-101227617/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-155950599/2000000000) := imul_px (-101227617/1250000000) (-155950599/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2517687757/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2485576451/10000000000) := imul_px (-2517687757/10000000000) (-2485576451/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2258585757/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-467179469/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (394194961/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (389182109/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4258639/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (3773555087398895989/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18872228846251304971/512000000000000000) := imul_nn (3773555087398895989/102400000000000000) (18872228846251304971/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5699015/1048576) (5708345/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2785/512) (4665/1048576) (by norm_num) hx14
  have hc14r : (3306742833/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3340014677/5000000000) := cos_encl2 _ (2785/512) (isub (3306742833/5000000000) (3340014677/5000000000) (imul_nn (332336231/500000000) (1038561/1562500) pt364.1 hd14.1 (by norm_num)) (imul_nx (-16619477/5000000000) (16619477/5000000000) pt364.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3750430527/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3720822713/5000000000) := sin_encl2 _ (2785/512) (iadd (-3750430527/5000000000) (-3720822713/5000000000) (imul_py (-747129021/1000000000) (-747121627/1000000000) pt364.2 hd14.1 (by norm_num)) (imul_px (-7392711/2500000000) (7392711/2500000000) pt364.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3306742833/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3340014677/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3750430527/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3720822713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (415378277/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1695623013/10000000000) := imul_nn (415378277/2500000000) (1695623013/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-237997319/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-74782903/400000000) := imul_px (-237997319/1250000000) (-74782903/400000000) hp14 hs14 (by norm_num)
  have hS14 : (-597072649/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-173094863/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1509783591/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1091208357/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (513587/2097152) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (309776570554175490961/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605175171698857331/16000000000000000) := imul_nn (309776570554175490961/8192000000000000000) (605175171698857331/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (30253/262144) (32723/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (123/1024) (1235/262144) (by norm_num) hx15
  have hc15r : (9922190521/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2483397827/2500000000) := cos_encl2 _ (123/1024) (isub (9922190521/10000000000) (2483397827/2500000000) (imul_nn (4963917913/5000000000) (9927946003/10000000000) pt365.1 hd15.1 (by norm_num)) (imul_px (-1129061/2000000000) (1129061/2000000000) pt365.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1799219/15625000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1245057567/10000000000) := sin_encl2 _ (123/1024) (iadd (1799219/15625000) (1245057567/10000000000) (imul_nn (599136107/5000000000) (1198285513/10000000000) pt365.2 hd15.1 (by norm_num)) (imul_px (-23386027/5000000000) (23386027/5000000000) pt365.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9922190521/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2483397827/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1799219/15625000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1245057567/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2404346401/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1216355171/5000000000) := imul_nn (2404346401/10000000000) (1216355171/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (279031657/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (304911319/10000000000) := imul_nn (279031657/10000000000) (304911319/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (225909219/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2259615479/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-615375967/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-393148519/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (124163/524288) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (158579598262811687611/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39654257052666708321/1024000000000000000) := imul_nn (158579598262811687611/4096000000000000000) (39654257052666708321/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (8325/8192) (8403/8192) hx16r (by norm_num)
  have hd16 := dtrig _ (2091/2048) (39/8192) (by norm_num) hx16
  have hc16r : (5184518443/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1316440147/2500000000) := cos_encl2 _ (2091/2048) (isub (5184518443/10000000000) (1316440147/2500000000) (imul_nn (1306277477/2500000000) (5225169123/10000000000) pt366.1 hd16.1 (by norm_num)) (imul_px (-8118293/2000000000) (8118293/2000000000) pt366.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8501316899/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8551164891/10000000000) := sin_encl2 _ (2091/2048) (iadd (8501316899/10000000000) (8551164891/10000000000) (imul_nn (8526192583/10000000000) (8526289207/10000000000) pt366.2 hd16.1 (by norm_num)) (imul_px (-6218921/2500000000) (6218921/2500000000) pt366.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5184518443/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1316440147/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8501316899/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8551164891/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (60729067/500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (124704863/1000000000) := imul_nn (60729067/500000000) (124704863/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (398322081/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2025105069/10000000000) := imul_nn (398322081/2000000000) (2025105069/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (755463773/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3506664109/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (760858471/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1238808031/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3850025/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (81023526909956769229/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162085302200163263199/4096000000000000000) := imul_nn (81023526909956769229/2048000000000000000) (162085302200163263199/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (976669/524288) (981731/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3825/2048) (2531/524288) (by norm_num) hx17
  have hc17r : (-118861567/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-287917877/1000000000) := cos_encl2 _ (3825/2048) (isub (-118861567/400000000) (-287917877/1000000000) (imul_py (-2925376017/10000000000) (-365667741/1250000000) pt367.1 hd17.1 (by norm_num)) (imul_px (-23081579/5000000000) (23081579/5000000000) pt367.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4774153263/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1197082807/1250000000) := sin_encl2 _ (3825/2048) (iadd (4774153263/5000000000) (1197082807/1250000000) (imul_nn (9562428777/10000000000) (1912508041/2000000000) pt367.2 hd17.1 (by norm_num)) (imul_nx (-14122251/10000000000) (14122251/10000000000) pt367.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-118861567/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-287917877/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4774153263/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1197082807/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-340953473/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-326719601/5000000000) := imul_px (-340953473/5000000000) (-326719601/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (2167019939/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (549411623/2500000000) := imul_nn (2167019939/10000000000) (549411623/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (1169974073/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2853224907/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (292787841/1000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3436454523/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3737377/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (41329064469674071073/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8267763894876645277/204800000000000000) := imul_nn (41329064469674071073/1024000000000000000) (8267763894876645277/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (43601/16384) (43759/16384) hx18r (by norm_num)
  have hd18 := dtrig _ (1365/512) (79/16384) (by norm_num) hx18
  have hc18r : (-557022709/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8868106833/10000000000) := cos_encl2 _ (1365/512) (isub (-557022709/625000000) (-8868106833/10000000000) (imul_py (-8890286763/10000000000) (-4445091707/5000000000) pt368.1 hd18.1 (by norm_num)) (imul_px (-22076581/10000000000) (22076581/10000000000) pt368.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (2267797487/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (577672771/1250000000) := sin_encl2 _ (1365/512) (iadd (2267797487/5000000000) (577672771/1250000000) (imul_nn (2289230979/5000000000) (286157199/625000000) pt368.2 hd18.1 (by norm_num)) (imul_nx (-5358373/1250000000) (5358373/1250000000) pt368.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-557022709/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8868106833/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (2267797487/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (577672771/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-15882903/80000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-488330549/2500000000) := imul_px (-15882903/80000000) (-488330549/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (999027019/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1029482331/10000000000) := imul_nn (999027019/10000000000) (1029482331/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (354585271/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (899902711/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3926905429/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2232968427/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (56779/262144) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (336817319265720596109/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21056051194898015653/512000000000000000) := imul_nn (336817319265720596109/8192000000000000000) (21056051194898015653/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1790863/524288) (1796209/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3503/1024) (2673/524288) (by norm_num) hx19
  have hc19r : (-4813263057/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4799145051/5000000000) := cos_encl2 _ (3503/1024) (isub (-4813263057/5000000000) (-4799145051/5000000000) (imul_py (-9612470573/10000000000) (-9612345643/10000000000) pt369.1 hd19.1 (by norm_num)) (imul_nx (-14055541/10000000000) (14055541/10000000000) pt369.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2805891691/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-676960129/2500000000) := sin_encl2 _ (3503/1024) (iadd (-2805891691/10000000000) (-676960129/2500000000) (imul_py (-2756884019/10000000000) (-689212047/2500000000) pt369.2 hd19.1 (by norm_num)) (imul_nx (-6125959/1250000000) (6125959/1250000000) pt369.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4813263057/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4799145051/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2805891691/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-676960129/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1042527249/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-64223799/312500000) := imul_px (-1042527249/5000000000) (-64223799/312500000) hp19 hc19 (by norm_num)
  have hi19 : (-303870629/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-579795953/10000000000) := imul_px (-303870629/5000000000) (-579795953/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1730469227/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1155258857/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3319164171/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3886140901/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1769149/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (342684810504006828159/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171382847637801530383/4096000000000000000) := imul_nn (342684810504006828159/8192000000000000000) (171382847637801530383/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4333267/1048576) (4344109/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4237/1024) (5421/1048576) (by norm_num) hx20
  have hc20r : (-2739585343/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-337019409/625000000) := cos_encl2 _ (4237/1024) (isub (-2739585343/5000000000) (-337019409/625000000) (imul_py (-5435776937/10000000000) (-5435704293/10000000000) pt370.1 hd20.1 (by norm_num)) (imul_nx (-43393749/10000000000) (43393749/10000000000) pt370.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1052711353/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8365374149/10000000000) := sin_encl2 _ (4237/1024) (iadd (-1052711353/1250000000) (-8365374149/10000000000) (imul_py (-2098397143/2500000000) (-8393476401/10000000000) pt370.2 hd20.1 (by norm_num)) (imul_nx (-7025563/2500000000) (7025563/2500000000) pt370.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2739585343/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-337019409/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1052711353/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8365374149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-577775797/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1124000881/10000000000) := imul_px (-577775797/5000000000) (-1124000881/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-355225227/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-435930379/2500000000) := imul_px (-355225227/2000000000) (-435930379/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-2886020821/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1139629869/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (385759509/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (428483877/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3449737/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (348265966173512324071/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1088588025873566393/25600000000000000) := imul_nn (348265966173512324071/8192000000000000000) (1088588025873566393/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5047655/1048576) (5058201/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9869/2048) (5273/1048576) (by norm_num) hx21
  have hc21r : (1012561003/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (139072443/1250000000) := cos_encl2 _ (9869/2048) (isub (1012561003/10000000000) (139072443/1250000000) (imul_nn (212512711/2000000000) (33205531/312500000) pt267.1 hd21.1 (by norm_num)) (imul_nx (-6250319/1250000000) (6250319/1250000000) pt267.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-497436483/500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4968958559/5000000000) := sin_encl2 _ (9869/2048) (iadd (-497436483/500000000) (-4968958559/5000000000) (imul_py (-2485846563/2500000000) (-4971630263/5000000000) pt267.2 hd21.1 (by norm_num)) (imul_px (-333963/625000000) (333963/625000000) pt267.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1012561003/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (139072443/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-497436483/500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4968958559/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (205741393/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (114384497/5000000000) := imul_nn (205741393/10000000000) (114384497/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-102283063/500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1009638389/5000000000) := imul_px (-102283063/500000000) (-1009638389/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-670069857/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-256311343/1250000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-62827903/1250000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (123142607/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3367361/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (353587437282003254843/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176835447714227216517/4096000000000000000) := imul_nn (353587437282003254843/8192000000000000000) (176835447714227216517/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5728803/1048576) (5739997/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (175/32) (5597/1048576) (by norm_num) hx22
  have hc22r : (6823871249/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6901615497/10000000000) := cos_encl2 _ (175/32) (isub (6823871249/10000000000) (6901615497/10000000000) (imul_nn (686269449/1000000000) (107231129/156250000) pt371.1 hd22.1 (by norm_num)) (imul_nx (-38823241/10000000000) (38823241/10000000000) pt371.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-228437919/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7236646531/10000000000) := sin_encl2 _ (175/32) (iadd (-228437919/312500000) (-7236646531/10000000000) (imul_py (-7273381777/10000000000) (-3636639081/5000000000) pt371.2 hd22.1 (by norm_num)) (imul_px (-36631631/10000000000) (36631631/10000000000) pt371.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6823871249/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6901615497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-228437919/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7236646531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (135318183/1000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (692612853/5000000000) := imul_nn (135318183/1000000000) (692612853/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-366798849/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-717517831/5000000000) := imul_px (-366798849/2500000000) (-717517831/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-663548799/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-332632519/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-98490931/500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-262378611/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1645243/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (179336159427121706273/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179378488599142058823/4096000000000000000) := imul_nn (179336159427121706273/4096000000000000000) (179378488599142058823/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1594917/262144) (1597659/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12471/2048) (1371/262144) (by norm_num) hx23
  have hc23r : (9802529311/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9822811207/10000000000) := cos_encl2 _ (12471/2048) (isub (9802529311/10000000000) (9822811207/10000000000) (imul_nn (4906301579/5000000000) (122659217/125000000) pt372.1 hd23.1 (by norm_num)) (imul_nx (-10073847/10000000000) (10073847/10000000000) pt372.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1977504309/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1874837713/10000000000) := sin_encl2 _ (12471/2048) (iadd (-1977504309/10000000000) (-1874837713/10000000000) (imul_py (-1926184183/10000000000) (-1926157839/10000000000) pt372.2 hd23.1 (by norm_num)) (imul_px (-25660063/5000000000) (25660063/5000000000) pt372.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9802529311/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9822811207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1977504309/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1874837713/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1899146219/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (481632691/2500000000) := imul_nn (1899146219/10000000000) (481632691/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-193922229/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-363231859/10000000000) := imul_px (-193922229/5000000000) (-363231859/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (572048621/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (630632863/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1178831539/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-837562457/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3178815/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3218529/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (363540755707223791391/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181813281580426959187/4096000000000000000) := imul_nn (363540755707223791391/8192000000000000000) (181813281580426959187/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (414251/1048576) (425429/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (205/512) (5589/1048576) (by norm_num) hx24
  have hc24r : (2297045437/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (461493179/500000000) := cos_encl2 _ (205/512) (isub (2297045437/2500000000) (461493179/500000000) (imul_nn (1151119657/1250000000) (1151136009/1250000000) pt373.1 hd24.1 (by norm_num)) (imul_px (-5193877/2500000000) (5193877/2500000000) pt373.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1924320211/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3946866251/10000000000) := sin_encl2 _ (205/512) (iadd (1924320211/5000000000) (3946866251/10000000000) (imul_nn (974431413/2500000000) (3897781021/10000000000) pt373.2 hd24.1 (by norm_num)) (imul_px (-4908523/1000000000) (4908523/1000000000) pt373.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (2297045437/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (461493179/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1924320211/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (3946866251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1700102/9765625) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1770650363/10000000000) := imul_nn (1700102/9765625) (1770650363/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (182302533/2500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (757163971/10000000000) := imul_nn (182302533/2500000000) (757163971/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2312953069/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3031916089/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-814226473/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-917960943/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3111611/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (787747/4194304) := rpow_mid 25 (by norm_num) rp378 rp379 h1 h2
  have hx25r : (46026303060298785137/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (184148667064936284691/4096000000000000000) := imul_nn (46026303060298785137/1024000000000000000) (184148667064936284691/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (253037/262144) (255891/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (497/512) (1427/262144) (by norm_num) hx25
  have hc25r : (700273173/1250000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (284605941/500000000) := cos_encl2 _ (497/512) (isub (700273173/1250000000) (284605941/500000000) (imul_nn (2823555133/5000000000) (2823596969/5000000000) pt374.1 hd25.1 (by norm_num)) (imul_px (-22462441/5000000000) (22462441/5000000000) pt374.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8221966667/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (828357077/1000000000) := sin_encl2 _ (497/512) (iadd (8221966667/10000000000) (828357077/1000000000) (imul_nn (412635379/500000000) (8252829857/10000000000) pt374.2 hd25.1 (by norm_num)) (imul_px (-30740913/10000000000) (30740913/10000000000) pt374.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (700273173/1250000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (284605941/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8221966667/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (828357077/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (519508769/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (1710491/16000000) := imul_nn (519508769/5000000000) (1710491/16000000) hp25 hc25 (by norm_num)
  have hi25 : (19061239/125000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1555766589/10000000000) := imul_nn (19061239/125000000) (1555766589/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (3351970607/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (1025243241/2500000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-51776913/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (318902823/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1524191/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (385929/2097152) := rpow_mid 26 (by norm_num) rp380 rp381 h1 h2
  have hx26r : (372696921080707247967/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (186392444843722394629/4096000000000000000) := imul_nn (372696921080707247967/8192000000000000000) (186392444843722394629/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1585921/1048576) (1597695/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3109/2048) (5887/1048576) (by norm_num) hx26
  have hc26r : (470981803/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (583119661/10000000000) := cos_encl2 _ (3109/2048) (isub (470981803/10000000000) (583119661/10000000000) (imul_nn (263523289/5000000000) (263527443/5000000000) pt375.1 hd26.1 (by norm_num)) (imul_px (-2242591/400000000) (2242591/400000000) pt375.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9982984581/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4994530017/5000000000) := sin_encl2 _ (3109/2048) (iadd (9982984581/10000000000) (4994530017/5000000000) (imul_nn (156030369/156250000) (9986100999/10000000000) pt375.2 hd26.1 (by norm_num)) (imul_px (-591807/2000000000) (591807/2000000000) pt375.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (470981803/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (583119661/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9982984581/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (4994530017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (42788161/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (26827191/2500000000) := imul_nn (42788161/5000000000) (26827191/2500000000) hp26 hc26 (by norm_num)
  have hi26 : (1813885599/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (919119823/5000000000) := imul_nn (1813885599/10000000000) (919119823/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (3437546929/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (32877201/78125000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1710331773/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (619011323/2500000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-1010973931/5000000000) (-819102979/5000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (23882636943/10000000000) (691660523/200000000) hT hI26 (by norm_num)
  have e3 := icmul (556246093/2500000000) (348753483/1250000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (24085673453/10000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (4466856007/1250000000) := iadd (24085673453/10000000000) (4466856007/1250000000) (iadd (21860689081/10000000000) (1029525631/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6000128643/1250000000) (58777243501/10000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-1189662387/10000000000) (-163015997/2000000000) hM hI26 (by norm_num)
  have f3 := icmul (23580512787/5000000000) (11948557699/2500000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (1021878333/10000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (6402940157/5000000000) := isub (1021878333/10000000000) (6402940157/5000000000) (isub (48816109129/10000000000) (1873965809/312500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (133/256) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (5/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-12889627/2500000000) (-8156493/2000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (1583039761/625000000) (25674768533/10000000000) hT hi26 (by norm_num)
  have hY := iadd (6319269417/2500000000) (6408496517/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (298741487/2500000000) (1498785909/10000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-176643341/2000000000) (-172885971/2000000000) hM hi26 (by norm_num)
  have hYI := isub (2059395803/10000000000) (1191001307/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1257476807/5000000000) (-2475891113/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-244162162617/1250000000) (-195233766809/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (170455873/312500000) (6547050477/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-20960591909/10000000000) (-16707387693/10000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (19787997/200000000) (150438097/1250000000) hwi hi26 (by norm_num)
  have hZ := iadd (-19971192059/10000000000) (-15503882917/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (46678357/10000000000) (7025559/1000000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-359062853901/10000000000) (-354131718053/10000000000) hw hi26 (by norm_num)
  have hZI := isub (35417839641/1000000000) (359133109491/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2801167547/2500000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (2304661729/1000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (966064193/10000000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (1615906259/1250000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2801167547/2500000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (966064193/10000000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (133/256) (67/128) (57209/4096) (385929/2097152) (2801167547/2500000000) (966064193/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

end RB2_H_c49
end EM

#print axioms EM.RB2_H_c49.tile0
#print axioms EM.RB2_H_c49.tile1
#print axioms EM.RB2_H_c49.tile2
#print axioms EM.RB2_H_c49.tile3
#print axioms EM.RB2_H_c49.tile4
#print axioms EM.RB2_H_c49.tile5
#print axioms EM.RB2_H_c49.tile6
#print axioms EM.RB2_H_c49.tile7
#print axioms EM.RB2_H_c49.tile8
#print axioms EM.RB2_H_c49.tile9
