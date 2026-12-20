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
namespace RB2_H_c5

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

theorem pt0 : ((-4326886743/5000000000) ≤ Real.cos (5359/2048) ∧ Real.cos (5359/2048) ≤ (-1730754697/2000000000)) ∧ ((1252801971/2500000000) ≤ Real.sin (5359/2048) ∧ Real.sin (5359/2048) ≤ (1002241577/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 8 8 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (2286961/4194304) :=
  rpow_hi 2 (by norm_num) (7/8) 7 8 (2286961/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((312404617/10000000000) ≤ Real.cos (3153/2048) ∧ Real.cos (3153/2048) ≤ (156202309/5000000000)) ∧ ((78086867/78125000) ≤ Real.sin (3153/2048) ∧ Real.sin (3153/2048) ≤ (9995118977/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 8 8 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (6415625/16777216) :=
  rpow_hi 3 (by norm_num) (7/8) 7 8 (6415625/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((4977559107/10000000000) ≤ Real.cos (5359/1024) ∧ Real.cos (5359/1024) ≤ (1244389777/2500000000)) ∧ ((-1734634317/2000000000) ≤ Real.sin (5359/1024) ∧ Real.sin (5359/1024) ≤ (-67759153/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 8 8 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (4987899/16777216) :=
  rpow_hi 4 (by norm_num) (7/8) 7 8 (4987899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-2422006181/10000000000) ≤ Real.cos (1859/1024) ∧ Real.cos (1859/1024) ≤ (-121100309/500000000)) ∧ ((606391369/625000000) ≤ Real.sin (1859/1024) ∧ Real.sin (1859/1024) ≤ (1940452381/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 5 (by norm_num) (1) 8 8 (3355441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (1025797/4194304) :=
  rpow_hi 5 (by norm_num) (7/8) 7 8 (1025797/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-73208333/80000000) ≤ Real.cos (349/128) ∧ Real.cos (349/128) ≤ (-1143880203/1250000000)) ∧ ((2016087621/5000000000) ≤ Real.sin (349/128) ∧ Real.sin (349/128) ≤ (4032175243/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (7/8) 7 8 (9147839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 6 8 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-71049979/500000000) ≤ Real.cos (3509/2048) ∧ Real.cos (3509/2048) ≤ (-1420999579/10000000000)) ∧ ((2474630783/2500000000) ≤ Real.sin (3509/2048) ∧ Real.sin (3509/2048) ≤ (9898523133/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (7/8) 7 8 (1603905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 6 8 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((6744708379/10000000000) ≤ Real.cos (11167/2048) ∧ Real.cos (11167/2048) ≤ (337235419/500000000)) ∧ ((-7383014891/10000000000) ≤ Real.sin (11167/2048) ∧ Real.sin (11167/2048) ≤ (-738301489/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (7/8) 7 8 (2493947/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 6 8 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-598215259/1250000000) ≤ Real.cos (4239/2048) ∧ Real.cos (4239/2048) ≤ (-4785722071/10000000000)) ∧ ((1756096401/2000000000) ≤ Real.sin (4239/2048) ∧ Real.sin (4239/2048) ≤ (4390241003/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (7/8) 7 8 (4103183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 6 8 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-1345447681/5000000000) ≤ Real.cos (9093/2048) ∧ Real.cos (9093/2048) ≤ (-2690895361/10000000000)) ∧ ((-9631151653/10000000000) ≤ Real.sin (9093/2048) ∧ Real.sin (9093/2048) ≤ (-2407787913/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (7/8) 7 8 (874535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((6:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (547037/2097152) :=
  rpow_hi 6 (by norm_num) (3/4) 6 8 (547037/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-588745703/625000000) ≤ Real.cos (5733/2048) ∧ Real.cos (5733/2048) ≤ (-9419931247/10000000000)) ∧ ((3356321691/10000000000) ≤ Real.sin (5733/2048) ∧ Real.sin (5733/2048) ≤ (839080423/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt28 : ((-2554423803/10000000000) ≤ Real.cos (1873/1024) ∧ Real.cos (1873/1024) ≤ (-1277211901/5000000000)) ∧ ((966824281/1000000000) ≤ Real.sin (1873/1024) ∧ Real.sin (1873/1024) ≤ (9668242811/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt29 : ((1937526887/2500000000) ≤ Real.cos (11467/2048) ∧ Real.cos (11467/2048) ≤ (7750107549/10000000000)) ∧ ((-6319480437/10000000000) ≤ Real.sin (11467/2048) ∧ Real.sin (11467/2048) ≤ (-1579870109/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt30 : ((-3100812247/5000000000) ≤ Real.cos (4587/2048) ∧ Real.cos (4587/2048) ≤ (-6201624493/10000000000)) ∧ ((3922367067/5000000000) ≤ Real.sin (4587/2048) ∧ Real.sin (4587/2048) ≤ (1568946827/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt31 : ((-833857939/10000000000) ≤ Real.cos (1185/256) ∧ Real.cos (1185/256) ≤ (-416928969/5000000000)) ∧ ((-9965173403/10000000000) ≤ Real.sin (1185/256) ∧ Real.sin (1185/256) ≤ (-4982586701/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt32 : ((-9290730697/10000000000) ≤ Real.cos (2829/1024) ∧ Real.cos (2829/1024) ≤ (-1161341337/1250000000)) ∧ ((3698962437/10000000000) ≤ Real.sin (2829/1024) ∧ Real.sin (2829/1024) ≤ (1849481219/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt33 : ((-249179521/1250000000) ≤ Real.cos (907/512) ∧ Real.cos (907/512) ≤ (-1993436167/10000000000)) ∧ ((9799296517/10000000000) ≤ Real.sin (907/512) ∧ Real.sin (907/512) ≤ (4899648259/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt34 : ((7266890571/10000000000) ≤ Real.cos (11317/2048) ∧ Real.cos (11317/2048) ≤ (1816722643/2500000000)) ∧ ((-6869665307/10000000000) ≤ Real.sin (11317/2048) ∧ Real.sin (11317/2048) ≤ (-3434832653/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt35 : ((-5513560751/10000000000) ≤ Real.cos (4413/2048) ∧ Real.cos (4413/2048) ≤ (-22054243/40000000)) ∧ ((8342700273/10000000000) ≤ Real.sin (4413/2048) ∧ Real.sin (4413/2048) ≤ (4171350137/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt36 : ((-354535023/2000000000) ≤ Real.cos (4643/1024) ∧ Real.cos (4643/1024) ≤ (-886337557/5000000000)) ∧ ((-1230203381/1250000000) ≤ Real.sin (4643/1024) ∧ Real.sin (4643/1024) ≤ (-9841627047/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 6 (by norm_num) (1) 8 8 (349525/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((6:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (3498145/16777216) :=
  rpow_hi 6 (by norm_num) (7/8) 7 8 (3498145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-1918137949/2000000000) ≤ Real.cos (2923/1024) ∧ Real.cos (2923/1024) ≤ (-599418109/625000000)) ∧ ((2831725663/10000000000) ≤ Real.sin (2923/1024) ∧ Real.sin (2923/1024) ≤ (88491427/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 9 16 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 8 16 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-3384030453/10000000000) ≤ Real.cos (981/512) ∧ Real.cos (981/512) ≤ (-846007613/2500000000)) ∧ ((58812579/62500000) ≤ Real.sin (981/512) ∧ Real.sin (981/512) ≤ (9410012641/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 9 16 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 8 16 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((524600799/625000000) ≤ Real.cos (11691/2048) ∧ Real.cos (11691/2048) ≤ (1678722557/2000000000)) ∧ ((-1358934887/2500000000) ≤ Real.sin (11691/2048) ∧ Real.sin (11691/2048) ≤ (-5435739547/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 9 16 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 8 16 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-7148371313/10000000000) ≤ Real.cos (303/128) ∧ Real.cos (303/128) ≤ (-446773207/625000000)) ∧ ((6992909807/10000000000) ≤ Real.sin (303/128) ∧ Real.sin (303/128) ≤ (437056863/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 9 16 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 8 16 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((290430593/5000000000) ≤ Real.cos (4885/1024) ∧ Real.cos (4885/1024) ≤ (580861187/10000000000)) ∧ ((-9983115761/10000000000) ≤ Real.sin (4885/1024) ∧ Real.sin (4885/1024) ≤ (-124788947/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 9 16 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 8 16 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((271266249/312500000) ≤ Real.cos (133/256) ∧ Real.cos (133/256) ≤ (8680519969/10000000000)) ∧ ((496473293/1000000000) ≤ Real.sin (133/256) ∧ Real.sin (133/256) ≤ (4964732931/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 9 16 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 8 16 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-101729157/156250000) ≤ Real.cos (4669/2048) ∧ Real.cos (4669/2048) ≤ (-6510666047/10000000000)) ∧ ((474387877/625000000) ≤ Real.sin (4669/2048) ∧ Real.sin (4669/2048) ≤ (7590206033/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 9 16 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 8 16 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-7706556917/10000000000) ≤ Real.cos (7849/2048) ∧ Real.cos (7849/2048) ≤ (-1926639229/2500000000)) ∧ ((-3186258797/5000000000) ≤ Real.sin (7849/2048) ∧ Real.sin (7849/2048) ≤ (-6372517593/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 9 16 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 8 16 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((608914651/1250000000) ≤ Real.cos (10693/2048) ∧ Real.cos (10693/2048) ≤ (4871317209/10000000000)) ∧ ((-4366642551/5000000000) ≤ Real.sin (10693/2048) ∧ Real.sin (10693/2048) ≤ (-8733285101/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 9 16 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 8 16 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((9810817149/10000000000) ≤ Real.cos (399/2048) ∧ Real.cos (399/2048) ≤ (196216343/200000000)) ∧ ((1935940821/10000000000) ≤ Real.sin (399/2048) ∧ Real.sin (399/2048) ≤ (967970411/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 9 16 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 8 16 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-2421681417/2500000000) ≤ Real.cos (185/64) ∧ Real.cos (185/64) ≤ (-9686725667/10000000000)) ∧ ((620853537/2500000000) ≤ Real.sin (185/64) ∧ Real.sin (185/64) ≤ (2483414149/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 17 32 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 16 32 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-156991399/400000000) ≤ Real.cos (4043/2048) ∧ Real.cos (4043/2048) ≤ (-1962392487/5000000000)) ∧ ((2299402951/2500000000) ≤ Real.sin (4043/2048) ∧ Real.sin (4043/2048) ≤ (1839522361/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 17 32 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 16 32 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((8768879021/10000000000) ≤ Real.cos (11841/2048) ∧ Real.cos (11841/2048) ≤ (4384439511/5000000000)) ∧ ((-480694921/1000000000) ≤ Real.sin (11841/2048) ∧ Real.sin (11841/2048) ≤ (-4806949209/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 17 32 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 16 32 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-771599673/1000000000) ≤ Real.cos (2511/1024) ∧ Real.cos (2511/1024) ≤ (-7715996729/10000000000)) ∧ ((3180542189/5000000000) ≤ Real.sin (2511/1024) ∧ Real.sin (2511/1024) ≤ (6361084379/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 17 32 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 16 32 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((380627419/2500000000) ≤ Real.cos (2491/512) ∧ Real.cos (2491/512) ≤ (1522509677/10000000000)) ∧ ((-4941709327/5000000000) ≤ Real.sin (2491/512) ∧ Real.sin (2491/512) ≤ (-9883418653/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 17 32 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 16 32 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((8126737889/10000000000) ≤ Real.cos (637/1024) ∧ Real.cos (637/1024) ≤ (812673789/1000000000)) ∧ ((728398621/1250000000) ≤ Real.sin (637/1024) ∧ Real.sin (637/1024) ≤ (5827188969/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 17 32 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 16 32 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-3650143107/5000000000) ≤ Real.cos (4893/2048) ∧ Real.cos (4893/2048) ≤ (-7300286213/10000000000)) ∧ ((213567679/312500000) ≤ Real.sin (4893/2048) ∧ Real.sin (4893/2048) ≤ (6834165729/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 17 32 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 16 32 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-6919212581/10000000000) ≤ Real.cos (4043/1024) ∧ Real.cos (4043/1024) ≤ (-345960629/500000000)) ∧ ((-7219729723/10000000000) ≤ Real.sin (4043/1024) ∧ Real.sin (4043/1024) ≤ (-3609864861/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 17 32 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 16 32 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 18 32 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 17 32 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 18 32 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 17 32 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 18 32 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 17 32 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 18 32 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 17 32 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 10 16 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 9 16 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 10 16 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 9 16 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 10 16 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 9 16 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 10 16 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 9 16 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 10 16 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 9 16 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 10 16 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 9 16 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-4885577977/5000000000) ≤ Real.cos (5995/2048) ∧ Real.cos (5995/2048) ≤ (-9771155953/10000000000)) ∧ ((2127089871/10000000000) ≤ Real.sin (5995/2048) ∧ Real.sin (5995/2048) ≤ (132943117/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((-1113073047/2500000000) ≤ Real.cos (2081/1024) ∧ Real.cos (2081/1024) ≤ (-4452292187/10000000000)) ∧ ((2238541577/2500000000) ≤ Real.sin (2081/1024) ∧ Real.sin (2081/1024) ≤ (8954166309/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((181942527/200000000) ≤ Real.cos (11991/2048) ∧ Real.cos (11991/2048) ≤ (9097126351/10000000000)) ∧ ((-4152383913/10000000000) ≤ Real.sin (11991/2048) ∧ Real.sin (11991/2048) ≤ (-519047989/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((-822518273/1000000000) ≤ Real.cos (5195/2048) ∧ Real.cos (5195/2048) ≤ (-8225182729/10000000000)) ∧ ((5687386839/10000000000) ≤ Real.sin (5195/2048) ∧ Real.sin (5195/2048) ≤ (142184671/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt127 : ((489154497/2000000000) ≤ Real.cos (10157/2048) ∧ Real.cos (10157/2048) ≤ (1222886243/5000000000)) ∧ ((-4848149053/5000000000) ≤ Real.sin (10157/2048) ∧ Real.sin (10157/2048) ≤ (-1939259621/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt128 : ((7487584021/10000000000) ≤ Real.cos (371/512) ∧ Real.cos (371/512) ≤ (3743792011/5000000000)) ∧ ((3314215047/5000000000) ≤ Real.sin (371/512) ∧ Real.sin (371/512) ≤ (1325686019/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((-4002793941/5000000000) ≤ Real.cos (2559/1024) ∧ Real.cos (2559/1024) ≤ (-8005587881/10000000000)) ∧ ((2996271127/5000000000) ≤ Real.sin (2559/1024) ∧ Real.sin (2559/1024) ≤ (1198508451/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((-1509827839/2500000000) ≤ Real.cos (8323/2048) ∧ Real.cos (8323/2048) ≤ (-1207862271/2000000000)) ∧ ((-498147813/625000000) ≤ Real.sin (8323/2048) ∧ Real.sin (8323/2048) ≤ (-7970365007/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((6830762987/10000000000) ≤ Real.cos (11191/2048) ∧ Real.cos (11191/2048) ≤ (1707690747/2500000000)) ∧ ((-7303470203/10000000000) ≤ Real.sin (11191/2048) ∧ Real.sin (11191/2048) ≤ (-3651735101/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp132 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 17 32 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 16 32 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (815/64) ≤ t) (h4 : t ≤ (1657/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (815/64) ≤ t ∧ t ≤ (1657/128) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (56491495215559641/6400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (574272439094650969/64000000000000000) := imul_nn (56491495215559641/6400000000000000) (574272439094650969/64000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (666783/262144) (705121/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (5359/2048) (19169/262144) (by norm_num) hx2
  have hc2r : (-9020212711/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8264197923/10000000000) := cos_encl2 _ (5359/2048) (isub (-9020212711/10000000000) (-8264197923/10000000000) (imul_py (-4326886743/5000000000) (-2157659287/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-14657569/400000000) (14657569/400000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (2182506101/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1411001457/2500000000) := sin_encl2 _ (5359/2048) (iadd (2182506101/5000000000) (1411001457/2500000000) (imul_nn (999562029/2000000000) (1002241577/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-632797943/10000000000) (632797943/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9020212711/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-8264197923/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (2182506101/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1411001457/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-4918306991/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-516512247/1250000000) := imul_px (-4918306991/10000000000) (-516512247/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (109125279/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (307741671/1000000000) := imul_nn (109125279/500000000) (307741671/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (5081693009/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (733487753/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (109125279/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (307741671/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (6415625/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (89536901526375007/6400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1820400562324531343/128000000000000000) := imul_nn (89536901526375007/6400000000000000) (1820400562324531343/128000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (746371/524288) (867965/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (3153/2048) (60797/524288) (by norm_num) hx3
  have hc3r : (-848740571/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (735724679/5000000000) := cos_encl2 _ (3153/2048) (isub (-848740571/10000000000) (735724679/5000000000) (imul_nn (310304169/10000000000) (156202309/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-57952237/500000000) (57952237/500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (9891690163/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (10031345753/10000000000) := sin_encl2 _ (3153/2048) (iadd (9891690163/10000000000) (10031345753/10000000000) (imul_nn (9927916939/10000000000) (9995118977/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-4528347/1250000000) (4528347/1250000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-848740571/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (735724679/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (9891690163/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (10031345753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-64911857/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (562683779/10000000000) := imul_px (-64911857/2000000000) (562683779/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1648614339/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3835997141/10000000000) := imul_nn (1648614339/5000000000) (3835997141/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1189283431/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6430585803/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2739867129/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6913413851/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4987899/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (112982990431195077/6400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (114854487818856623/6400000000000000) := imul_nn (112982990431195077/6400000000000000) (114854487818856623/6400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (666783/131072) (705121/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (5359/1024) (19169/131072) (by norm_num) hx4
  have hc4r : (3655895183/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (249839677/400000000) := cos_encl2 _ (5359/1024) (isub (3655895183/10000000000) (249839677/400000000) (imul_nn (615541/1250000) (1244389777/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-1268432817/10000000000) (1268432817/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2350282243/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3926230701/5000000000) := sin_encl2 _ (5359/1024) (iadd (-2350282243/2500000000) (-3926230701/5000000000) (imul_py (-1734634317/2000000000) (-8580418789/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-727957387/10000000000) (727957387/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (3655895183/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (249839677/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2350282243/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-3926230701/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (913973359/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1856945567/10000000000) := imul_nn (913973359/10000000000) (1856945567/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1397486979/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-981557207/5000000000) := imul_px (-1397486979/5000000000) (-981557207/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (5671107083/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (828753137/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (26847603/100000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4950299437/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1025797/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (262338379726606221/12800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (266683862090477843/12800000000000000) := imul_nn (262338379726606221/12800000000000000) (266683862090477843/12800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1725565/1048576) (2081667/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1859/1024) (178051/1048576) (by norm_num) hx5
  have hc5r : (-1017369029/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-739619459/10000000000) := cos_encl2 _ (1859/1024) (isub (-1017369029/2500000000) (-739619459/10000000000) (imul_py (-2422006181/10000000000) (-1193544697/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-329493987/2000000000) (329493987/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (2287781601/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (10113525011/10000000000) := sin_encl2 _ (1859/1024) (iadd (2287781601/2500000000) (10113525011/10000000000) (imul_nn (956238951/1000000000) (1940452381/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-205631553/5000000000) (205631553/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1017369029/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-739619459/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (2287781601/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (10113525011/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-497633981/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-73961897/5000000000) := imul_px (-497633981/5000000000) (-73961897/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (22877801/125000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1236727669/5000000000) := imul_nn (22877801/125000000) (1236727669/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (4675839121/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1017450947/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (225749219/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (296950191/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-1017450947/10000000000) (0) hM hS5 (by norm_num)
  have e2 := imul_nn (28747752107/5000000000) (48051412743/5000000000) hT hI5 (by norm_num)
  have e3 := icmul (-497633981/1000000000) (-73961897/1000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (51501713457/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (23840801629/2500000000) := iadd (51501713457/10000000000) (23840801629/2500000000) (iadd (56478053267/10000000000) (48051412743/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (29771944403/5000000000) (105369763699/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-927969347/10000000000) (0) hM hI5 (by norm_num)
  have f3 := icmul (22877801/25000000) (1236727669/1000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (11794153029/2500000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (48573306323/5000000000) := isub (11794153029/2500000000) (48573306323/5000000000) (isub (29771944403/5000000000) (53148866523/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (7/8) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (3/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (7775531/625000000) hM hr5 (by norm_num)
  have u2 := imul_nn (2913344971/1250000000) (16009826153/5000000000) hT hi5 (by norm_num)
  have hY := iadd (2913344971/1250000000) (16072030401/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1288405479/1000000000) (-235464633/1250000000) hT hr5 (by norm_num)
  have v2 := imul_py (-154590959/5000000000) (0) hM hi5 (by norm_num)
  have hYI := isub (-1288405479/1000000000) (-787267573/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/8) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1677061157227/10000000000) (-810821533203/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2445/256) (1657/128) hT h2s (by norm_num)
  have g1 := imul_nx (23987959489/10000000000) (166912524011/10000000000) hw hr5 (by norm_num)
  have g2 := imul_nn (8740034913/5000000000) (16009826153/5000000000) hwi hi5 (by norm_num)
  have hZ := iadd (8293605863/2000000000) (198932176317/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1288405479/1000000000) (-706393899/5000000000) hwi hr5 (by norm_num)
  have g4 := imul_py (-8296271743/200000000) (-29679701893/1000000000) hw hi5 (by norm_num)
  have hZI := isub (14195648207/500000000) (51675099919/1250000000) g3 g4 (by norm_num)
  have hPR2 : (36120816877/10000000000) ≤ PRe2 5 σ t ∧ PRe2 5 σ t ≤ (10878170363/1250000000) := PRe2_encl 5 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6586970303/1250000000) ≤ PIm2 5 σ t ∧ PIm2 5 σ t ≤ (27619663341/2500000000) := PIm2_encl 5 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (36120816877/10000000000)^2 ≤ PRe2 5 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6586970303/1250000000)^2 ≤ PIm2 5 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 5 σ t (7/8) (1) (1657/128) (1025797/4194304) (36120816877/10000000000) (6586970303/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (1657/128) ≤ t) (h4 : t ≤ (3341/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1657/128) ≤ t ∧ t ≤ (3341/256) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp13 rp14 h1 h2
  have hx2r : (574272439093143099/64000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1157902365126873197/128000000000000000) := imul_nn (574272439093143099/64000000000000000) (1157902365126873197/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2820481/1048576) (2897535/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (349/128) (38527/1048576) (by norm_num) hx2
  have hc2r : (-9299192657/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2249178421/2500000000) := cos_encl2 _ (349/128) (isub (-9299192657/10000000000) (-2249178421/2500000000) (imul_py (-73208333/80000000) (-2286216179/2500000000) pt12.1 hd2.1 (by norm_num)) (imul_px (-18518879/1250000000) (18518879/1250000000) pt12.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1846612023/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (218420237/500000000) := sin_encl2 _ (349/128) (iadd (1846612023/5000000000) (218420237/500000000) (imul_nn (4029453543/10000000000) (4032175243/10000000000) pt12.2 hd2.1 (by norm_num)) (imul_nx (-336229497/10000000000) (336229497/10000000000) pt12.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9299192657/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2249178421/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1846612023/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (218420237/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2764667261/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-490549137/1000000000) := imul_px (-2764667261/5000000000) (-490549137/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (1006872027/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1298734849/5000000000) := imul_nn (1006872027/5000000000) (1298734849/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (2235332739/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (509450863/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1006872027/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1298734849/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp16 rp17 h1 h2
  have hx3r : (910200281160756973/64000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3670463656443125659/256000000000000000) := imul_nn (910200281160756973/64000000000000000) (3670463656443125659/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (433947/262144) (464357/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (3509/2048) (15205/262144) (by norm_num) hx3
  have hc3r : (-1995138391/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-422235221/5000000000) := cos_encl2 _ (3509/2048) (isub (-1995138391/10000000000) (-422235221/5000000000) (imul_py (-71049979/500000000) (-1418609253/10000000000) pt15.1 hd3.1 (by norm_num)) (imul_px (-574138811/10000000000) (574138811/10000000000) pt15.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (9799450907/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4990472311/5000000000) := sin_encl2 _ (3509/2048) (iadd (9799450907/10000000000) (4990472311/5000000000) (imul_nn (2470468099/2500000000) (9898523133/10000000000) pt15.2 hd3.1 (by norm_num)) (imul_nx (-82421489/10000000000) (82421489/10000000000) pt15.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1995138391/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-422235221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (9799450907/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4990472311/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-109406281/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-322926131/10000000000) := imul_px (-109406281/1250000000) (-322926131/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3747317387/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4378555537/10000000000) := imul_nn (3747317387/10000000000) (4378555537/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (359541523/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4771582499/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5761061441/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1395205047/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp19 rp20 h1 h2
  have hx4r : (1148544878187056703/64000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (231580473025226299/12800000000000000) := imul_nn (1148544878187056703/64000000000000000) (231580473025226299/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (5640727/1048576) (5794281/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (11167/2048) (76777/1048576) (by norm_num) hx4
  have hc4r : (1546510569/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7285294599/10000000000) := cos_encl2 _ (11167/2048) (isub (1546510569/2500000000) (7285294599/10000000000) (imul_nn (1345325699/2000000000) (337235419/500000000) pt18.1 hd4.1 (by norm_num)) (imul_nx (-540586219/10000000000) (540586219/10000000000) pt18.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1575372829/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3434687353/5000000000) := sin_encl2 _ (11167/2048) (iadd (-1575372829/2000000000) (-3434687353/5000000000) (imul_py (-7383014891/10000000000) (-184080599/250000000) pt18.2 hd4.1 (by norm_num)) (imul_px (-246924627/5000000000) (246924627/5000000000) pt18.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1546510569/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (7285294599/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1575372829/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-3434687353/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (73564823/400000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2575741649/10000000000) := imul_nn (73564823/400000000) (2575741649/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-87027911/312500000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1021138217/5000000000) := imul_px (-87027911/312500000) (-1021138217/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1086907161/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1836831037/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2976168289/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4933748801/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp22 rp23 h1 h2
  have hx5r : (2666838620901757719/128000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (537713206544530159/25600000000000000) := imul_nn (2666838620901757719/128000000000000000) (537713206544530159/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1040595/524288) (1129773/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (4239/2048) (44589/524288) (by norm_num) hx5
  have hc5r : (-553247369/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2010831501/5000000000) := cos_encl2 _ (4239/2048) (isub (-553247369/1000000000) (-2010831501/5000000000) (imul_py (-598215259/1250000000) (-238420731/500000000) pt21.1 hd5.1 (by norm_num)) (imul_px (-373375809/5000000000) (373375809/5000000000) pt21.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (8341717403/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4593746101/5000000000) := sin_encl2 _ (4239/2048) (iadd (8341717403/10000000000) (4593746101/5000000000) (imul_nn (8748727599/10000000000) (4390241003/5000000000) pt21.2 hd5.1 (by norm_num)) (imul_nx (-101752549/2500000000) (101752549/2500000000) pt21.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-553247369/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2010831501/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (8341717403/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4593746101/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1654596251/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-491786577/5000000000) := imul_px (-1654596251/10000000000) (-491786577/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (510030881/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (686925551/2500000000) := imul_nn (510030881/2500000000) (686925551/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (1889969777/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3181875497/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (5016291813/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1536290201/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp25 rp26 h1 h2
  have hx6r : (2968945440509339497/128000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1197253677338781049/51200000000000000) := imul_nn (2968945440509339497/128000000000000000) (1197253677338781049/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2278203/524288) (2377413/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (9093/2048) (49605/524288) (by norm_num) hx6
  have hc6r : (-225133589/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-17676091/100000000) := cos_encl2 _ (9093/2048) (isub (-225133589/625000000) (-17676091/100000000) (imul_py (-1345447681/5000000000) (-1339425581/5000000000) pt24.1 hd6.1 (by norm_num)) (imul_nx (-455621031/5000000000) (455621031/5000000000) pt24.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1977149621/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4666723529/5000000000) := sin_encl2 _ (9093/2048) (iadd (-1977149621/2000000000) (-4666723529/5000000000) (imul_py (-9631151653/10000000000) (-958804351/1000000000) pt24.2 hd6.1 (by norm_num)) (imul_nx (-63649113/2500000000) (63649113/2500000000) pt24.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-225133589/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-17676091/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1977149621/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4666723529/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-939608789/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-92139007/2500000000) := imul_px (-939608789/10000000000) (-92139007/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-2578673357/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-973037019/5000000000) := imul_px (-2578673357/10000000000) (-973037019/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (568066153/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2997597483/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (304702307/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5735376967/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-749399371/5000000000) (-71008269/2000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (7888933167/2500000000) (74851150183/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-2818826367/5000000000) (-276417021/1250000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (3052410149/1250000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (7228477267/1000000000) := iadd (3052410149/1250000000) (7228477267/1000000000) (iadd (15028466963/5000000000) (37248054419/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9192242339/2500000000) (78241978053/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-716922121/5000000000) (-304702307/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (-7736020071/5000000000) (-2919111057/2500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (48750115891/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (95147862437/10000000000) := isub (48750115891/10000000000) (95147862437/10000000000) (isub (37073671663/10000000000) (15935164459/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (46069503/10000000000) (117451099/5000000000) hM hr6 (by norm_num)
  have u2 := imul_px (-16826850949/5000000000) (-2519253657/1000000000) hT hi6 (by norm_num)
  have hY := iadd (-6721526479/2000000000) (-6239408593/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6131314383/5000000000) (-1192768239/2500000000) hT hr6 (by norm_num)
  have v2 := imul_nx (121629627/5000000000) (32233417/500000000) hM hi6 (by norm_num)
  have hYI := isub (-6453648553/5000000000) (-501433221/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-7/32) (-3/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-852708206177/5000000000) (-838374328613/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1657/256) (10023/1024) hT h2s (by norm_num)
  have g1 := imul_nx (30898791253/5000000000) (40060606249/2500000000) hw hr6 (by norm_num)
  have g2 := imul_px (-3155034553/1250000000) (-2519253657/2000000000) hwi hi6 (by norm_num)
  have hZ := iadd (18278653041/5000000000) (147646156711/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-367878863/400000000) (-1192768239/5000000000) hwi hr6 (by norm_num)
  have g4 := imul_nx (326307703007/10000000000) (439771186513/10000000000) hw hi6 (by norm_num)
  have hZI := isub (-56121019761/1250000000) (-65738647897/2000000000) g3 g4 (by norm_num)
  have hPR2 : (1870291937/500000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (45569614967/5000000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (45021613133/10000000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (97036327109/10000000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1870291937/500000000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (45021613133/10000000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (3/4) (7/8) (3341/256) (547037/2097152) (1870291937/500000000) (45021613133/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (3341/256) ≤ t) (h4 : t ≤ (421/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3341/256) ≤ t ∧ t ≤ (421/32) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp13 rp14 h1 h2
  have hx2r : (1157902365123832887/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (145907481508055557/16000000000000000) := imul_nn (1157902365123832887/128000000000000000) (145907481508055557/16000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2896795/1048576) (2973797/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (5733/2048) (38501/1048576) (by norm_num) hx2
  have hc2r : (-596447919/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9290345963/10000000000) := cos_encl2 _ (5733/2048) (isub (-596447919/625000000) (-9290345963/10000000000) (imul_py (-588745703/625000000) (-9413581419/10000000000) pt27.1 hd2.1 (by norm_num)) (imul_px (-962777/78125000) (962777/78125000) pt27.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (3008183723/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (115693663/312500000) := sin_encl2 _ (5733/2048) (iadd (3008183723/10000000000) (115693663/312500000) (imul_nn (3354059247/10000000000) (839080423/2500000000) pt27.2 hd2.1 (by norm_num)) (imul_nx (-86468881/2500000000) (86468881/2500000000) pt27.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-596447919/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9290345963/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (3008183723/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (115693663/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2837201199/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1013119091/2000000000) := imul_px (-2837201199/5000000000) (-1013119091/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (1640223287/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2201340227/10000000000) := imul_nn (1640223287/10000000000) (2201340227/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2162798801/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (986880909/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1640223287/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2201340227/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp16 rp17 h1 h2
  have hx3r : (1835231828218520849/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (462515773529648579/32000000000000000) := imul_nn (1835231828218520849/128000000000000000) (462515773529648579/32000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1856979/1048576) (1978925/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1873/1024) (60973/1048576) (by norm_num) hx3
  have hc3r : (-6233233/20000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1987912551/10000000000) := cos_encl2 _ (1873/1024) (isub (-6233233/20000000) (-1987912551/10000000000) (imul_py (-2554423803/10000000000) (-79690789/312500000) pt28.1 hd3.1 (by norm_num)) (imul_px (-562192697/10000000000) (562192697/10000000000) pt28.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4751680947/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2454194607/2500000000) := sin_encl2 _ (1873/1024) (iadd (4751680947/5000000000) (2454194607/2500000000) (imul_nn (9651897511/10000000000) (9668242811/10000000000) pt28.2 hd3.1 (by norm_num)) (imul_nx (-148535617/10000000000) (148535617/10000000000) pt28.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-6233233/20000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1987912551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4751680947/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2454194607/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-683616579/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-190044813/2500000000) := imul_px (-683616579/5000000000) (-190044813/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1817046363/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4306537223/10000000000) := imul_nn (1817046363/5000000000) (4306537223/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (739591111/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4174225293/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5274316013/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (130157549/200000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp19 rp20 h1 h2
  have hx4r : (2315804730249219339/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (29181496301592419/1600000000000000) := imul_nn (2315804730249219339/128000000000000000) (29181496301592419/1600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (1448569/262144) (1486983/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (11467/2048) (19207/262144) (by norm_num) hx4
  have hc4r : (7266283659/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (8213128869/10000000000) := cos_encl2 _ (11467/2048) (isub (7266283659/10000000000) (8213128869/10000000000) (imul_nn (7729304979/10000000000) (7750107549/10000000000) pt29.1 hd4.1 (by norm_num)) (imul_nx (-11575533/250000000) (11575533/250000000) pt29.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-3443661109/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-45877409/80000000) := sin_encl2 _ (11467/2048) (iadd (-3443661109/5000000000) (-45877409/80000000) (imul_py (-6319480437/10000000000) (-3151258953/5000000000) pt29.2 hd4.1 (by norm_num)) (imul_px (-567841781/10000000000) (567841781/10000000000) pt29.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (7266283659/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8213128869/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-3443661109/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-45877409/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2160278121/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1451890367/5000000000) := imul_nn (2160278121/10000000000) (1451890367/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-2435037107/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-852464337/5000000000) := imul_px (-2435037107/10000000000) (-852464337/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1023728513/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7078006027/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1419639453/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (600368597/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (4103183/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp22 rp23 h1 h2
  have hx5r : (5377132065439210947/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (67757336113513079/3200000000000000) := imul_nn (5377132065439210947/256000000000000000) (67757336113513079/3200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1129769/524288) (1218775/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (4587/2048) (44503/524288) (by norm_num) hx5
  have hc5r : (-6867506993/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5513400397/10000000000) := cos_encl2 _ (4587/2048) (isub (-6867506993/10000000000) (-5513400397/10000000000) (imul_py (-3100812247/5000000000) (-386205181/625000000) pt30.1 hd5.1 (by norm_num)) (imul_px (-665882499/10000000000) (665882499/10000000000) pt30.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (7290062313/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8371144991/10000000000) := sin_encl2 _ (4587/2048) (iadd (7290062313/10000000000) (8371144991/10000000000) (imul_nn (7816473169/10000000000) (1568946827/2000000000) pt30.2 hd5.1 (by norm_num)) (imul_nx (-65801357/1250000000) (65801357/1250000000) pt30.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-6867506993/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-5513400397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (7290062313/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (8371144991/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2053864503/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-674202763/5000000000) := imul_px (-2053864503/10000000000) (-674202763/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (1782921537/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (125177867/500000000) := imul_nn (1782921537/10000000000) (125177867/500000000) hp5 hs5 (by norm_num)
  have hS5 : (1532389031/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5729600501/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4622200443/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1826626529/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (874535/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp25 rp26 h1 h2
  have hx6r : (5986268386687811261/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (150866147309077169/6400000000000000) := imul_nn (5986268386687811261/256000000000000000) (150866147309077169/6400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (4754561/1048576) (4952959/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (1185/256) (99199/1048576) (by norm_num) hx6
  have hc6r : (-355319721/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (28153543/2500000000) := cos_encl2 _ (1185/256) (isub (-355319721/2000000000) (28153543/2500000000) (imul_py (-833857939/10000000000) (-415063247/5000000000) pt31.1 hd6.1 (by norm_num)) (imul_nx (-471370333/5000000000) (471370333/5000000000) pt31.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2008811863/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2460423547/2500000000) := sin_encl2 _ (1185/256) (iadd (-2008811863/2000000000) (-2460423547/2500000000) (imul_py (-9965173403/10000000000) (-99205801/100000000) pt31.2 hd6.1 (by norm_num)) (imul_nx (-9860739/1250000000) (9860739/1250000000) pt31.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-355319721/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (28153543/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2008811863/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2460423547/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-463421427/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (29375133/10000000000) := imul_px (-463421427/10000000000) (29375133/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2619968451/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-410409261/2000000000) := imul_px (-2619968451/10000000000) (-410409261/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (520271327/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2879487817/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (250278999/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5254459811/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-1439743909/10000000000) (-325169579/10000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (26130691739/10000000000) (69128986889/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-1390264281/5000000000) (88125399/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (5477604817/2500000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (17245017027/2500000000) := iadd (5477604817/2500000000) (17245017027/2500000000) (iadd (2469094783/1000000000) (6880381731/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8487434099/2500000000) (15153304637/2000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-1313614953/10000000000) (-250278999/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (-7859905353/5000000000) (-1231227783/1000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (1860491729/400000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (23199987211/2500000000) := isub (1860491729/400000000) (23199987211/2500000000) (isub (6840003079/2000000000) (38540069069/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (7/8) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-917973/1250000000) (115855357/10000000000) hM hr6 (by norm_num)
  have u2 := imul_px (-17234479967/5000000000) (-26780807441/10000000000) hT hi6 (by norm_num)
  have hY := iadd (-17238151859/5000000000) (-6666238021/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6096888149/10000000000) (193233297/5000000000) hT hr6 (by norm_num)
  have v2 := imul_nx (64126447/2500000000) (654992113/10000000000) hM hi6 (by norm_num)
  have hYI := isub (-3375940131/5000000000) (64980403/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-7/32) (-3/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-177465/1024) (-1704166412353/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3341/512) (1263/128) hT h2s (by norm_num)
  have g1 := imul_nx (-1272719233/2500000000) (20078389537/2500000000) hw hr6 (by norm_num)
  have g2 := imul_px (-25851719951/10000000000) (-334760093/250000000) hwi hi6 (by norm_num)
  have hZ := iadd (-30942596883/10000000000) (16730788607/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-17861977/39062500) (144924973/5000000000) hwi hr6 (by norm_num)
  have g4 := imul_nx (349702838957/10000000000) (7094615191/156250000) hw hi6 (by norm_num)
  have hZI := isub (-7166063099/156250000) (-349412989011/10000000000) g3 g4 (by norm_num)
  have hPR2 : (34813137019/10000000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (87147708223/10000000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10019369739/2500000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (18264586159/2000000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (34813137019/10000000000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (10019369739/2500000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (3/4) (7/8) (421/32) (547037/2097152) (34813137019/10000000000) (10019369739/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (1657/128) ≤ t) (h4 : t ≤ (421/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1657/128) ≤ t ∧ t ≤ (421/32) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (574272439093143099/64000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (145907481508055557/16000000000000000) := imul_nn (574272439093143099/64000000000000000) (145907481508055557/16000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2819995/1048576) (2973797/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2829/1024) (76901/1048576) (by norm_num) hx2
  have hc2r : (-4781003543/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4497234519/5000000000) := cos_encl2 _ (2829/1024) (isub (-4781003543/5000000000) (-4497234519/5000000000) (imul_py (-9290730697/10000000000) (-9265745427/10000000000) pt32.1 hd2.1 (by norm_num)) (imul_px (-271276389/10000000000) (271276389/10000000000) pt32.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (15038233/50000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1095082693/2500000000) := sin_encl2 _ (2829/1024) (iadd (15038233/50000000) (1095082693/2500000000) (imul_nn (1844507467/5000000000) (1849481219/5000000000) pt32.2 hd2.1 (by norm_num)) (imul_nx (-340684167/5000000000) (340684167/5000000000) pt32.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4781003543/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4497234519/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (15038233/50000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1095082693/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-651715317/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2248616723/5000000000) := imul_px (-651715317/1250000000) (-2248616723/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1503822941/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2388392841/10000000000) := imul_nn (1503822941/10000000000) (2388392841/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (598284683/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2751383277/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1503822941/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2388392841/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (6415625/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (910200281160756973/64000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (462515773529648579/32000000000000000) := imul_nn (910200281160756973/64000000000000000) (462515773529648579/32000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1735925/1048576) (1979147/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (907/512) (121611/1048576) (by norm_num) hx3
  have hc3r : (-782482999/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-105441719/1250000000) := cos_encl2 _ (907/512) (isub (-782482999/2500000000) (-105441719/1250000000) (imul_py (-249179521/1250000000) (-99001479/500000000) pt33.1 hd3.1 (by norm_num)) (imul_px (-284123957/2500000000) (284123957/2500000000) pt33.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1900439869/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5015244919/5000000000) := sin_encl2 _ (907/512) (iadd (1900439869/2000000000) (5015244919/5000000000) (imul_nn (1946678533/2000000000) (4899648259/5000000000) pt33.2 hd3.1 (by norm_num)) (imul_nx (-5779833/250000000) (5779833/250000000) pt33.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-782482999/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-105441719/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1900439869/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5015244919/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1196889279/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1405889/50000000) := imul_px (-1196889279/10000000000) (-1405889/50000000) hp3 hc3 (by norm_num)
  have hi3 : (158369923/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1917834919/5000000000) := imul_nn (158369923/500000000) (1917834919/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (717877637/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2610794377/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4671221401/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6224062679/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4987899/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (1148544878187056703/64000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (29181496301592419/1600000000000000) := imul_nn (1148544878187056703/64000000000000000) (29181496301592419/1600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (5640963/1048576) (5947645/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (11317/2048) (153341/1048576) (by norm_num) hx4
  have hc4r : (618458619/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (8271492383/10000000000) := cos_encl2 _ (11317/2048) (isub (618458619/1000000000) (8271492383/10000000000) (imul_nn (7189188001/10000000000) (1816722643/2500000000) pt34.1 hd4.1 (by norm_num)) (imul_nx (-1004601811/10000000000) (1004601811/10000000000) pt34.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-7932356297/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5733519151/10000000000) := sin_encl2 _ (11317/2048) (iadd (-7932356297/10000000000) (-5733519151/10000000000) (imul_py (-6869665307/10000000000) (-6796210141/10000000000) pt34.2 hd4.1 (by norm_num)) (imul_px (-106269099/1000000000) (106269099/1000000000) pt34.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (618458619/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8271492383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-7932356297/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-5733519151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (154614581/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2459130799/10000000000) := imul_nn (154614581/1000000000) (2459130799/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-117915249/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-44793097/312500000) := imul_px (-117915249/500000000) (-44793097/312500000) hp4 hs4 (by norm_num)
  have hS4 : (1027106799/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7680719553/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2312916421/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (191627343/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1025797/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (2666838620901757719/128000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (67757336113513079/3200000000000000) := imul_nn (2666838620901757719/128000000000000000) (67757336113513079/3200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2081375/1048576) (2437537/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (4413/2048) (178081/1048576) (by norm_num) hx5
  have hc5r : (-866301523/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4017196431/10000000000) := cos_encl2 _ (4413/2048) (isub (-866301523/1250000000) (-4017196431/10000000000) (imul_py (-5513560751/10000000000) (-679255983/1250000000) pt35.1 hd5.1 (by norm_num)) (imul_px (-1416851433/10000000000) (1416851433/10000000000) pt35.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (7286012371/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2319768833/2500000000) := sin_encl2 _ (4413/2048) (iadd (7286012371/10000000000) (2319768833/2500000000) (imul_nn (8222387429/10000000000) (4171350137/5000000000) pt35.2 hd5.1 (by norm_num)) (imul_nx (-468187529/5000000000) (468187529/5000000000) pt35.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-866301523/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4017196431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (7286012371/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2319768833/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-26483819/156250000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-803438759/10000000000) := imul_px (-26483819/156250000) (-803438759/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (728600759/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1134687381/5000000000) := imul_nn (728600759/5000000000) (1134687381/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (3440569579/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3438640397/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3770117939/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (7060058337/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3498145/16777216) := rpow_mid 6 (by norm_num) rp37 rp38 h1 h2
  have hx6r : (2968945440509339497/128000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (150866147309077169/6400000000000000) := imul_nn (2968945440509339497/128000000000000000) (150866147309077169/6400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2278071/524288) (2476361/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (4643/1024) (99145/524288) (by norm_num) hx6
  have hc6r : (-1816883473/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (60056231/5000000000) := cos_encl2 _ (4643/1024) (isub (-1816883473/5000000000) (60056231/5000000000) (imul_py (-354535023/2000000000) (-1740979369/10000000000) pt36.1 hd6.1 (by norm_num)) (imul_nx (-1861091831/10000000000) (1861091831/10000000000) pt36.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-5088423573/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9330436919/10000000000) := sin_encl2 _ (4643/1024) (iadd (-5088423573/5000000000) (-9330436919/10000000000) (imul_py (-1230203381/1250000000) (-9665657017/10000000000) pt36.2 hd6.1 (by norm_num)) (imul_nx (-167610049/5000000000) (167610049/5000000000) pt36.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-1816883473/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (60056231/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-5088423573/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9330436919/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-151532217/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (6261033/2500000000) := imul_px (-151532217/2000000000) (6261033/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-1060965269/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-194383917/1250000000) := imul_px (-1060965269/5000000000) (-194383917/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (1341454247/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3451162463/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1648187401/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5504987001/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-107848827/1250000000) (0) hM hS6 (by norm_num)
  have e2 := imul_nn (5334075241/2500000000) (4526561577/625000000) hT hI6 (by norm_num)
  have e3 := icmul (-454596651/1000000000) (18783099/1250000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (7963771919/5000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (9071906253/1250000000) := iadd (7963771919/5000000000) (9071906253/1250000000) (iadd (5118377587/2500000000) (4526561577/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (34731088863/10000000000) (22702178077/2500000000) hT hS6 (by norm_num)
  have f2 := imul_py (-43007711/625000000) (0) hM hI6 (by norm_num)
  have f3 := icmul (-3182895807/2500000000) (-583151751/625000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (44061516879/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (3257138091/312500000) := isub (44061516879/10000000000) (3257138091/312500000) (isub (34731088863/10000000000) (22874208921/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (7/8) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (3/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-3130517/10000000000) (23676909/2500000000) hM hr6 (by norm_num)
  have u2 := imul_px (-27916648641/10000000000) (-5032721101/2500000000) hT hi6 (by norm_num)
  have hY := iadd (-13959889579/5000000000) (-156532631/78125000) u1 u2 (by norm_num)
  have v1 := imul_px (-199359573/200000000) (164743431/5000000000) hT hr6 (by norm_num)
  have v2 := imul_nx (0) (132620659/5000000000) hM hi6 (by norm_num)
  have hYI := isub (-79947031/78125000) (164743431/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/8) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-177369/1024) (-837905578613/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4971/512) (421/32) hT h2s (by norm_num)
  have g1 := imul_nx (-108448551/250000000) (16404490843/1250000000) hw hr6 (by norm_num)
  have g2 := imul_px (-27916648641/10000000000) (-15098163303/10000000000) hwi hi6 (by norm_num)
  have hZ := iadd (-32254590681/10000000000) (116137763441/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-199359573/200000000) (164743431/5000000000) hwi hr6 (by norm_num)
  have g4 := imul_nx (52120117903/2000000000) (73508729999/2000000000) hw hi6 (by norm_num)
  have hZI := isub (-75502325729/2000000000) (-260271102653/10000000000) g3 g4 (by norm_num)
  have hPR2 : (5099530359/2000000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (172164383/19531250) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (38653556383/10000000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (105730152471/10000000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5099530359/2000000000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (38653556383/10000000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (7/8) (1) (421/32) (3498145/16777216) (5099530359/2000000000) (38653556383/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (421/32) ≤ t) (h4 : t ≤ (6763/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (421/32) ≤ t ∧ t ≤ (6763/512) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp40 rp41 h1 h2
  have hx2r : (145907481507672447/16000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2343877191066460171/256000000000000000) := imul_nn (145907481507672447/16000000000000000) (2343877191066460171/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1486897/524288) (1506255/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (2923/1024) (9679/524288) (by norm_num) hx2
  have hc2r : (-9642966877/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9536778277/10000000000) := cos_encl2 _ (2923/1024) (isub (-9642966877/10000000000) (-9536778277/10000000000) (imul_py (-1918137949/2000000000) (-9589055409/10000000000) pt39.1 hd2.1 (by norm_num)) (imul_px (-13069283/2500000000) (13069283/2500000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (2654187207/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (3008781569/10000000000) := sin_encl2 _ (2923/1024) (iadd (2654187207/10000000000) (3008781569/10000000000) (imul_nn (353905389/1250000000) (88491427/312500000) pt39.2 hd2.1 (by norm_num)) (imul_nx (-35411181/2000000000) (35411181/2000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9642966877/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9536778277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (2654187207/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3008781569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3409304439/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6457615783/10000000000) := imul_px (-3409304439/5000000000) (-6457615783/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (449305853/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2127530353/10000000000) := imul_nn (449305853/2500000000) (2127530353/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1590695561/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3542384217/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (449305853/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2127530353/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp43 rp44 h1 h2
  have hx3r : (231257886764440969/16000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7429914908268440237/512000000000000000) := imul_nn (231257886764440969/16000000000000000) (7429914908268440237/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (989251/524288) (1019837/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (981/512) (15293/524288) (by norm_num) hx3
  have hc3r : (-365851189/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-777027347/2500000000) := cos_encl2 _ (981/512) (isub (-365851189/1000000000) (-777027347/2500000000) (imul_py (-3384030453/10000000000) (-135303633/400000000) pt42.1 hd3.1 (by norm_num)) (imul_px (-274481437/10000000000) (274481437/10000000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (930730039/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1901744341/2000000000) := sin_encl2 _ (981/512) (iadd (930730039/1000000000) (1901744341/2000000000) (imul_nn (4703004727/5000000000) (9410012641/10000000000) pt42.2 hd3.1 (by norm_num)) (imul_nx (-12338633/1250000000) (12338633/1250000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-365851189/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-777027347/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (930730039/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1901744341/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2112243441/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-335077667/2000000000) := imul_px (-2112243441/10000000000) (-335077667/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (5016986391/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2744932319/5000000000) := imul_nn (5016986391/10000000000) (2744932319/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (1069147681/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (933497941/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6814209803/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7617394991/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp46 rp47 h1 h2
  have hx4r : (291814963015540659/16000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (468775438212991757/25600000000000000) := imul_nn (291814963015540659/16000000000000000) (468775438212991757/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (5947333/1048576) (6024251/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (11691/2048) (38459/1048576) (by norm_num) hx4
  have hc4r : (8188598539/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1718596273/2000000000) := cos_encl2 _ (11691/2048) (isub (8188598539/10000000000) (1718596273/2000000000) (imul_nn (8387967119/10000000000) (1678722557/2000000000) pt45.1 hd4.1 (by norm_num)) (imul_nx (-9968429/500000000) (9968429/500000000) pt45.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-5743595111/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5124227827/10000000000) := sin_encl2 _ (11691/2048) (iadd (-5743595111/10000000000) (-5124227827/10000000000) (imul_py (-1358934887/2500000000) (-543208339/1000000000) pt45.2 hd4.1 (by norm_num)) (imul_px (-307855563/10000000000) (307855563/10000000000) pt45.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8188598539/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1718596273/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-5743595111/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-5124227827/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3754487787/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4296491707/10000000000) := imul_nn (3754487787/10000000000) (4296491707/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-2871798241/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-587367017/2500000000) := imul_px (-2871798241/10000000000) (-587367017/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (1205908867/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6163487589/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1971205781/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (5267926923/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5r : (677573361134363307/32000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1088462860179783737/51200000000000000) := imul_nn (677573361134363307/32000000000000000) (1088462860179783737/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2437529/1048576) (2526823/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (303/128) (44647/1048576) (by norm_num) hx5
  have hc5r : (-7446120303/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3422071259/5000000000) := cos_encl2 _ (303/128) (isub (-7446120303/10000000000) (-3422071259/5000000000) (imul_py (-7148371313/10000000000) (-1785472877/2500000000) pt48.1 hd5.1 (by norm_num)) (imul_px (-29774899/1000000000) (29774899/1000000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (3341101293/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3648639073/5000000000) := sin_encl2 _ (303/128) (iadd (3341101293/5000000000) (3648639073/5000000000) (imul_nn (1746642731/2500000000) (437056863/625000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-152184169/5000000000) (152184169/5000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-7446120303/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3422071259/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (3341101293/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (3648639073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-133200301/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-691971553/2500000000) := imul_px (-133200301/400000000) (-691971553/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (2702394983/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3263443263/10000000000) := imul_nn (2702394983/10000000000) (3263443263/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1493627943/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3395601377/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1328961309/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4265685093/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp52 rp53 h1 h2
  have hx6r : (754330736544617941/32000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2423533858079071007/102400000000000000) := imul_nn (754330736544617941/32000000000000000) (2423533858079071007/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (4952681/1048576) (5051799/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (4885/1024) (49559/1048576) (by norm_num) hx6
  have hc6r : (108378967/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (13158683/125000000) := cos_encl2 _ (4885/1024) (isub (108378967/10000000000) (13158683/125000000) (imul_nn (29010621/500000000) (580861187/10000000000) pt51.1 hd6.1 (by norm_num)) (imul_nx (-471833453/10000000000) (471833453/10000000000) pt51.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-78207571/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4972256133/5000000000) := sin_encl2 _ (4885/1024) (iadd (-78207571/78125000) (-4972256133/5000000000) (imul_py (-9983115761/10000000000) (-9971965593/10000000000) pt51.2 hd6.1 (by norm_num)) (imul_px (-27453327/10000000000) (27453327/10000000000) pt51.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (108378967/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (13158683/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-78207571/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4972256133/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (39558039/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (429760929/10000000000) := imul_nn (39558039/10000000000) (429760929/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-4086799059/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-3629720991/10000000000) := imul_px (-4086799059/10000000000) (-3629720991/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (766592991/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1912681153/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1279003743/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (980329839/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7r : (819228172751893559/32000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3290047584516776913/128000000000000000) := imul_nn (819228172751893559/32000000000000000) (3290047584516776913/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (122719/262144) (149665/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (133/256) (13473/262144) (by norm_num) hx7
  have hc7r : (8413890703/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1787136897/2000000000) := cos_encl2 _ (133/256) (isub (8413890703/10000000000) (1787136897/2000000000) (imul_nn (8669055219/10000000000) (8680519969/10000000000) pt54.1 hd7.1 (by norm_num)) (imul_px (-63791129/2500000000) (63791129/2500000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (282002303/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5410871869/10000000000) := sin_encl2 _ (133/256) (iadd (282002303/625000000) (5410871869/10000000000) (imul_nn (2479087893/5000000000) (4964732931/10000000000) pt54.2 hd7.1 (by norm_num)) (imul_px (-223069469/5000000000) (223069469/5000000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (8413890703/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1787136897/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (282002303/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (5410871869/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1407988331/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1688686277/5000000000) := imul_nn (1407988331/5000000000) (1688686277/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1510096923/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (511279527/2500000000) := imul_nn (1510096923/10000000000) (511279527/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1087290661/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (360136743/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4068104409/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6946767303/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp58 rp59 h1 h2
  have hx8r : (875444889046817321/32000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14063263146386756701/512000000000000000) := imul_nn (875444889046817321/32000000000000000) (14063263146386756701/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2332985/1048576) (2448071/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (4669/2048) (57543/1048576) (by norm_num) hx8
  have hc8r : (-6927195919/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-380270793/625000000) := cos_encl2 _ (4669/2048) (isub (-6927195919/10000000000) (-380270793/625000000) (imul_py (-101729157/156250000) (-6500862559/10000000000) pt57.1 hd8.1 (by norm_num)) (imul_px (-416529871/10000000000) (416529871/10000000000) pt57.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (3610744683/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1589498737/2000000000) := sin_encl2 _ (4669/2048) (iadd (3610744683/5000000000) (1589498737/2000000000) (imul_nn (3789388509/5000000000) (7590206033/10000000000) pt57.2 hd8.1 (by norm_num)) (imul_nx (-89321913/2500000000) (89321913/2500000000) pt57.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6927195919/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-380270793/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (3610744683/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1589498737/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-489826919/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-944484113/5000000000) := imul_px (-489826919/2000000000) (-944484113/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2242014803/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (702466119/2500000000) := imul_nn (2242014803/10000000000) (702466119/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (1900028049/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2656883317/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1577529803/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (9756631779/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp61 rp62 h1 h2
  have hx9r : (231257886764538641/8000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (14859829816530881693/512000000000000000) := imul_nn (231257886764538641/8000000000000000) (14859829816530881693/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (3957841/1048576) (4079535/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (7849/2048) (60847/1048576) (by norm_num) hx9
  have hc9r : (-4038171389/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-915474501/1250000000) := cos_encl2 _ (7849/2048) (isub (-4038171389/5000000000) (-915474501/1250000000) (imul_py (-7706556917/10000000000) (-7693581869/10000000000) pt60.1 hd9.1 (by norm_num)) (imul_nx (-369785861/10000000000) (369785861/10000000000) pt60.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6819715383/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1478647699/2500000000) := sin_encl2 _ (7849/2048) (iadd (-6819715383/10000000000) (-1478647699/2500000000) (imul_py (-3186258797/5000000000) (-1272357717/2000000000) pt60.2 hd9.1 (by norm_num)) (imul_nx (-447197789/10000000000) (447197789/10000000000) pt60.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-4038171389/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-915474501/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6819715383/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1478647699/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-336514443/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1064007221/5000000000) := imul_px (-336514443/1250000000) (-1064007221/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-454647909/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-859276707/5000000000) := imul_px (-454647909/2000000000) (-859276707/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (-158417499/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (24888689/78125000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (4036879667/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1607615673/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10r : (96938832415009931/3200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (7786191491962382847/256000000000000000) := imul_nn (96938832415009931/3200000000000000) (7786191491962382847/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (5410975/1048576) (5538657/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (10693/2048) (63841/1048576) (by norm_num) hx10
  have hc10r : (541321943/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1080606073/2000000000) := cos_encl2 _ (10693/2048) (isub (541321943/1250000000) (1080606073/2000000000) (imul_nn (48622887/100000000) (4871317209/10000000000) pt63.1 hd10.1 (by norm_num)) (imul_nx (-132928289/2500000000) (132928289/2500000000) pt63.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-9029868051/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8420515867/10000000000) := sin_encl2 _ (10693/2048) (iadd (-9029868051/10000000000) (-8420515867/10000000000) (imul_py (-4366642551/5000000000) (-136204669/156250000) pt63.2 hd10.1 (by norm_num)) (imul_px (-296582949/10000000000) (296582949/10000000000) pt63.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (541321943/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1080606073/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-9029868051/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8420515867/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (592946297/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (213573627/1250000000) := imul_nn (592946297/5000000000) (213573627/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (-356937041/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-2305889207/10000000000) := imul_px (-356937041/1250000000) (-2305889207/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (393805099/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (611792651/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1181383339/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2866094579/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp67 rp68 h1 h2
  have hx11r : (504756954923859857/16000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16216965729941415669/512000000000000000) := imul_nn (504756954923859857/16000000000000000) (16216965729941415669/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (137761/1048576) (270815/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (399/2048) (66527/1048576) (by norm_num) hx11
  have hc11r : (2417061391/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9933643093/10000000000) := cos_encl2 _ (399/2048) (isub (2417061391/2500000000) (9933643093/10000000000) (imul_nn (9791071507/10000000000) (196216343/200000000) pt66.1 hd11.1 (by norm_num)) (imul_px (-122825943/10000000000) (122825943/10000000000) pt66.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1309596279/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (639597253/2500000000) := sin_encl2 _ (399/2048) (iadd (1309596279/10000000000) (639597253/2500000000) (imul_nn (1932044469/10000000000) (967970411/5000000000) pt66.2 hd11.1 (by norm_num)) (imul_px (-62244819/1000000000) (62244819/1000000000) pt66.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (2417061391/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (9933643093/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1309596279/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (639597253/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (2509366389/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (2995107297/10000000000) := imul_nn (2509366389/10000000000) (2995107297/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (339902091/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (771383623/10000000000) := imul_nn (339902091/10000000000) (771383623/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (90724109/312500000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1577889701/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (152128543/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (6503572781/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-3944724253/10000000000) (-635068763/5000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (10007205719/5000000000) (42952795623/5000000000) hT hI11 (by norm_num)
  have e3 := icmul (27603030279/10000000000) (32946180267/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (5459089683/1250000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (117581633987/10000000000) := iadd (5459089683/1250000000) (117581633987/10000000000) (iadd (3213937437/2000000000) (2115886343/250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (38194849889/10000000000) (10421160203/1000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-3251786391/10000000000) (-5324499/80000000) hM hI11 (by norm_num)
  have f3 := icmul (3738923001/10000000000) (8485219853/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (30375192411/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (5186223271/500000000) := isub (30375192411/10000000000) (5186223271/500000000) (isub (4857551533/1250000000) (107463388421/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1497553649/10000000000) (-219569559/2000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (1117959221/2500000000) (636824639/625000000) hT hi11 (by norm_num)
  have hY := iadd (594856647/2000000000) (9091346429/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (6602770311/2000000000) (2472645343/625000000) hT hr11 (by norm_num)
  have v2 := imul_py (-96422953/2500000000) (-37176791/2500000000) hM hi11 (by norm_num)
  have hYI := isub (33162558719/10000000000) (399480173/100000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-174758518219/1000000000) (-177465/1024) hm hsq (by norm_num)
  have hwi := imul_nn (0) (16511230469/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-523420513131/10000000000) (-434887408421/10000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (0) (636824639/5000000000) hwi hi11 (by norm_num)
  have hZ := iadd (-523420513131/10000000000) (-433613759143/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (4945290687/10000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-67402929467/5000000000) (-14726739399/2500000000) hw hi11 (by norm_num)
  have hZI := isub (14726739399/2500000000) (139751149621/10000000000) g3 g4 (by norm_num)
  have hPR2 : (35161737331/10000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (2256190793/200000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10847448591/10000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (22050476723/2500000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (35161737331/10000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (10847448591/10000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (1/2) (9/16) (6763/512) (5058523/16777216) (35161737331/10000000000) (10847448591/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (6763/512) ≤ t) (h4 : t ≤ (3395/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6763/512) ≤ t ∧ t ≤ (3395/256) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp70 rp71 h1 h2
  have hx2r : (2343877191060305841/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (235323467800403143/25600000000000000) := imul_nn (2343877191060305841/256000000000000000) (235323467800403143/25600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1505813/524288) (1525227/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (185/64) (9707/524288) (by norm_num) hx2
  have hc2r : (-973270517/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-96390859/100000000) := cos_encl2 _ (185/64) (isub (-973270517/1000000000) (-96390859/100000000) (imul_py (-2421681417/2500000000) (-4842532701/5000000000) pt69.1 hd2.1 (by norm_num)) (imul_px (-22989751/5000000000) (22989751/5000000000) pt69.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (287955291/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1331380161/5000000000) := sin_encl2 _ (185/64) (iadd (287955291/1250000000) (1331380161/5000000000) (imul_nn (2482988501/10000000000) (2483414149/10000000000) pt69.2 hd2.1 (by norm_num)) (imul_nx (-179346173/10000000000) (179346173/10000000000) pt69.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-973270517/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-96390859/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (287955291/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1331380161/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-860257931/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3334905837/5000000000) := imul_px (-860257931/1250000000) (-3334905837/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (797008173/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (75314253/400000000) := imul_nn (797008173/5000000000) (75314253/400000000) hp2 hs2 (by norm_num)
  have hS2 : (389742069/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1665094163/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (797008173/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (75314253/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp73 rp74 h1 h2
  have hx3r : (3714957454128062407/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (745957744006250321/51200000000000000) := imul_nn (3714957454128062407/256000000000000000) (745957744006250321/51200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2039609/1048576) (2100423/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4043/2048) (30407/1048576) (by norm_num) hx3
  have hc3r : (-4191500771/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-365641899/1000000000) := cos_encl2 _ (4043/2048) (isub (-4191500771/10000000000) (-365641899/1000000000) (imul_py (-156991399/400000000) (-1961567393/5000000000) pt72.1 hd3.1 (by norm_num)) (imul_px (-66678949/2500000000) (66678949/2500000000) pt72.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4539966127/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (145491003/156250000) := sin_encl2 _ (4043/2048) (iadd (4539966127/5000000000) (145491003/156250000) (imul_nn (9193744641/10000000000) (1839522361/2000000000) pt72.2 hd3.1 (by norm_num)) (imul_nx (-113812387/10000000000) (113812387/10000000000) pt72.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4191500771/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-365641899/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4539966127/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (145491003/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-483992961/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1019894351/5000000000) := imul_px (-483992961/2000000000) (-1019894351/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5065377703/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5375954833/10000000000) := imul_nn (5065377703/10000000000) (5375954833/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (697971747/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (161299953/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6659394049/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3629405579/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp76 rp77 h1 h2
  have hx4r : (4687754382123756477/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (47064693560050481/2560000000000000) := imul_nn (4687754382123756477/256000000000000000) (47064693560050481/2560000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6024245/1048576) (6100939/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (11841/2048) (38347/1048576) (by norm_num) hx4
  have hc4r : (8587222477/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4472335897/5000000000) := cos_encl2 _ (11841/2048) (isub (8587222477/10000000000) (4472335897/5000000000) (imul_nn (8763015249/10000000000) (4384439511/5000000000) pt75.1 hd4.1 (by norm_num)) (imul_nx (-43948193/2500000000) (43948193/2500000000) pt75.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-5127631931/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1120763017/2500000000) := sin_encl2 _ (11841/2048) (iadd (-5127631931/10000000000) (-1120763017/2500000000) (imul_py (-480694921/1000000000) (-4803734789/10000000000) pt75.2 hd4.1 (by norm_num)) (imul_px (-320682721/10000000000) (320682721/10000000000) pt75.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8587222477/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4472335897/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-5127631931/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1120763017/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4111574907/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1118084241/2500000000) := imul_nn (4111574907/10000000000) (1118084241/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-2563816577/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-536623001/2500000000) := imul_px (-2563816577/10000000000) (-536623001/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2404773327/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1440684147/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (31996699/78125000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2556159577/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp79 rp80 h1 h2
  have hx5r : (10884628601785508421/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (109280834254335821/5120000000000000) := imul_nn (10884628601785508421/512000000000000000) (109280834254335821/5120000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2526525/1048576) (2616003/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2511/1024) (44739/1048576) (by norm_num) hx5
  have hc5r : (-319496061/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3718784369/5000000000) := cos_encl2 _ (2511/1024) (isub (-319496061/400000000) (-3718784369/5000000000) (imul_py (-771599673/1000000000) (-7708973533/10000000000) pt78.1 hd5.1 (by norm_num)) (imul_px (-54280959/2000000000) (54280959/2000000000) pt78.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1205216073/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3345149227/5000000000) := sin_encl2 _ (2511/1024) (iadd (1205216073/2000000000) (3345149227/5000000000) (imul_nn (158882361/250000000) (6361084379/10000000000) pt78.2 hd5.1 (by norm_num)) (imul_nx (-13168563/400000000) (13168563/400000000) pt78.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-319496061/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3718784369/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1205216073/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (3345149227/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3572075941/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3163027767/10000000000) := imul_px (-3572075941/10000000000) (-3163027767/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (512550813/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (747998397/2500000000) := imul_nn (512550813/2000000000) (747998397/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (1237470713/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2599708821/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (6658331537/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4052156371/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp82 rp83 h1 h2
  have hx6r : (12117669290383019323/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (243320935921290731/10240000000000000) := imul_nn (12117669290383019323/512000000000000000) (243320935921290731/10240000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (315737/65536) (321959/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (2491/512) (3111/65536) (by norm_num) hx6
  have hc6r : (210325491/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (995838239/5000000000) := cos_encl2 _ (2491/512) (isub (210325491/2000000000) (995838239/5000000000) (imul_nn (95049641/625000000) (1522509677/10000000000) pt81.1 hd6.1 (by norm_num)) (imul_nx (-469166801/10000000000) (469166801/10000000000) pt81.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-995569233/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9800009281/10000000000) := sin_encl2 _ (2491/512) (iadd (-995569233/1000000000) (-9800009281/10000000000) (imul_py (-4941709327/5000000000) (-9872282957/10000000000) pt81.2 hd6.1 (by norm_num)) (imul_px (-18068419/2500000000) (18068419/2500000000) pt81.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (210325491/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (995838239/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-995569233/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9800009281/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (202973301/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (162619757/2000000000) := imul_nn (202973301/5000000000) (162619757/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-4064395709/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-756595019/2000000000) := imul_px (-4064395709/10000000000) (-756595019/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (328683463/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1706403803/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (648483957/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4321337647/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp85 rp86 h1 h2
  have hx7r : (13160190338054765177/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (330318247802290629/12800000000000000) := imul_nn (13160190338054765177/512000000000000000) (330318247802290629/12800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (598477/1048576) (706099/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (637/1024) (53811/1048576) (by norm_num) hx7
  have hc7r : (3908498059/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8425778557/10000000000) := cos_encl2 _ (637/1024) (isub (3908498059/5000000000) (8425778557/10000000000) (imul_nn (1623207357/2000000000) (812673789/1000000000) pt84.1 hd7.1 (by norm_num)) (imul_px (-299040667/10000000000) (299040667/10000000000) pt84.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (675308319/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (249769531/400000000) := sin_encl2 _ (637/1024) (iadd (675308319/1250000000) (249769531/400000000) (imul_nn (2909757929/5000000000) (5827188969/10000000000) pt84.2 hd7.1 (by norm_num)) (imul_px (-208524653/5000000000) (208524653/5000000000) pt84.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (3908498059/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (8425778557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (675308319/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (249769531/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (2780234007/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (796161539/2500000000) := imul_nn (2780234007/10000000000) (796161539/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (960734853/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2360101121/10000000000) := imul_nn (960734853/5000000000) (2360101121/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2211825661/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3298726881/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2257702767/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (417589923/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp88 rp89 h1 h2
  have hx8r : (14063263146374407463/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1411940806801213633/51200000000000000) := imul_nn (14063263146374407463/512000000000000000) (1411940806801213633/51200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (611867/262144) (640741/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (4893/2048) (14437/262144) (by norm_num) hx8
  have hc8r : (-30706651/40000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5530271/8000000) := cos_encl2 _ (4893/2048) (isub (-30706651/40000000) (-5530271/8000000) (imul_py (-3650143107/5000000000) (-3644607643/5000000000) pt87.1 hd8.1 (by norm_num)) (imul_px (-47047067/1250000000) (47047067/1250000000) pt87.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (6421754587/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3618106409/5000000000) := sin_encl2 _ (4893/2048) (iadd (6421754587/10000000000) (3618106409/5000000000) (imul_nn (1705950419/2500000000) (6834165729/10000000000) pt87.2 hd8.1 (by norm_num)) (imul_nx (-402047089/10000000000) (402047089/10000000000) pt87.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-30706651/40000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5530271/8000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (6421754587/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3618106409/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1357055621/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-458057167/2000000000) := imul_px (-1357055621/5000000000) (-458057167/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (1063792611/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (639597153/2500000000) := imul_nn (1063792611/5000000000) (639597153/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (21369251/125000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4307167927/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1660747689/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (461991369/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp91 rp92 h1 h2
  have hx9r : (3714957454129631423/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1491915488011898369/51200000000000000) := imul_nn (3714957454129631423/128000000000000000) (1491915488011898369/51200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2039609/524288) (2100423/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (4043/1024) (30407/524288) (by norm_num) hx9
  have hc9r : (-11465521/15625000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6488854909/10000000000) := cos_encl2 _ (4043/1024) (isub (-11465521/15625000) (-6488854909/10000000000) (imul_py (-6919212581/10000000000) (-863446971/1250000000) pt90.1 hd9.1 (by norm_num)) (imul_nx (-418720859/10000000000) (418720859/10000000000) pt90.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1524204313/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1361259131/2000000000) := sin_encl2 _ (4043/1024) (iadd (-1524204313/2000000000) (-1361259131/2000000000) (imul_py (-7219729723/10000000000) (-7207587497/10000000000) pt90.2 hd9.1 (by norm_num)) (imul_nx (-200645921/5000000000) (200645921/5000000000) pt90.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-11465521/15625000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6488854909/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1524204313/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1361259131/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-122298949/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-504854801/2500000000) := imul_px (-122298949/500000000) (-504854801/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-2540341733/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2118211047/10000000000) := imul_px (-2540341733/10000000000) (-2118211047/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-7364389/100000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2287748723/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (4102649023/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7121616333/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_nx (-571937181/5000000000) (7364389/200000000) hM hS9 (by norm_num)
  have e2 := imul_nn (1354795671/250000000) (47222436427/5000000000) hT hI9 (by norm_num)
  have e3 := icmul (-1100690541/500000000) (-4543693209/2500000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (15517070829/5000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (19159579867/2500000000) := iadd (15517070829/5000000000) (19159579867/2500000000) (iadd (26523976239/5000000000) (5925818269/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-9766445569/10000000000) (3792435017/1250000000) hT hS9 (by norm_num)
  have f2 := imul_py (-3560808167/10000000000) (-1923116729/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (-22863075597/10000000000) (-19063899423/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (11220570583/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (567633639/100000000) := isub (11220570583/10000000000) (567633639/100000000) (isub (-196083221/250000000) (33900288303/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (946602751/10000000000) (122298949/1000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-4211162199/1250000000) (-13989708311/5000000000) hT hi9 (by norm_num)
  have hY := iadd (-32742694841/10000000000) (-6689106783/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-16218942651/5000000000) (-3334309589/1250000000) hT hr9 (by norm_num)
  have v2 := imul_nx (248227857/2500000000) (1270170867/10000000000) hM hi9 (by norm_num)
  have hYI := isub (-33708056169/10000000000) (-1383369407/500000000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-880694046021/5000000000) (-1747116432189/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (8288574219/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (176408023739/5000000000) (107707956219/2500000000) hw hr9 (by norm_num)
  have g2 := imul_px (-21055811/100000000) (0) hwi hi9 (by norm_num)
  have hZ := iadd (175355233189/5000000000) (107707956219/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-253420979/1250000000) (0) hwi hr9 (by norm_num)
  have g4 := imul_nx (74015226541/2000000000) (447452767823/10000000000) hw hi9 (by norm_num)
  have hZI := isub (-89896027131/2000000000) (-74015226541/2000000000) g3 g4 (by norm_num)
  have hPR2 : (47659674357/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (96998850453/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4178482309/2000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (70190761127/10000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (47659674357/10000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4178482309/2000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (1/2) (17/32) (3395/256) (699051/2097152) (47659674357/10000000000) (4178482309/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (6763/512) ≤ t) (h4 : t ≤ (3395/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6763/512) ≤ t ∧ t ≤ (3395/256) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp93 rp94 h1 h2
  have hx2r : (2343877191060305841/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (235323467800403143/25600000000000000) := imul_nn (2343877191060305841/256000000000000000) (235323467800403143/25600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1505813/524288) (1525227/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (185/64) (9707/524288) (by norm_num) hx2
  have hc2r : (-973270517/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-96390859/100000000) := cos_encl2 _ (185/64) (isub (-973270517/1000000000) (-96390859/100000000) (imul_py (-2421681417/2500000000) (-4842532701/5000000000) pt69.1 hd2.1 (by norm_num)) (imul_px (-22989751/5000000000) (22989751/5000000000) pt69.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (287955291/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1331380161/5000000000) := sin_encl2 _ (185/64) (iadd (287955291/1250000000) (1331380161/5000000000) (imul_nn (2482988501/10000000000) (2483414149/10000000000) pt69.2 hd2.1 (by norm_num)) (imul_nx (-179346173/10000000000) (179346173/10000000000) pt69.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-973270517/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-96390859/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (287955291/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1331380161/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3367297439/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3263445549/5000000000) := imul_px (-3367297439/5000000000) (-3263445549/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (7799299/50000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (921255279/5000000000) := imul_nn (7799299/50000000) (921255279/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1632702561/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1736554451/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (7799299/50000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (921255279/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp95 rp96 h1 h2
  have hx3r : (3714957454128062407/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (745957744006250321/51200000000000000) := imul_nn (3714957454128062407/256000000000000000) (745957744006250321/51200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2039609/1048576) (2100423/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4043/2048) (30407/1048576) (by norm_num) hx3
  have hc3r : (-4191500771/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-365641899/1000000000) := cos_encl2 _ (4043/2048) (isub (-4191500771/10000000000) (-365641899/1000000000) (imul_py (-156991399/400000000) (-1961567393/5000000000) pt72.1 hd3.1 (by norm_num)) (imul_px (-66678949/2500000000) (66678949/2500000000) pt72.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4539966127/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (145491003/156250000) := sin_encl2 _ (4043/2048) (iadd (4539966127/5000000000) (145491003/156250000) (imul_nn (9193744641/10000000000) (1839522361/2000000000) pt72.2 hd3.1 (by norm_num)) (imul_nx (-113812387/10000000000) (113812387/10000000000) pt72.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4191500771/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-365641899/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4539966127/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (145491003/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1169146713/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-492736979/2500000000) := imul_px (-1169146713/5000000000) (-492736979/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (244721319/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2597260881/5000000000) := imul_nn (244721319/500000000) (2597260881/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (57944481/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (751080493/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (322714309/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10995363/15625000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp97 rp98 h1 h2
  have hx4r : (4687754382123756477/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (47064693560050481/2560000000000000) := imul_nn (4687754382123756477/256000000000000000) (47064693560050481/2560000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6024245/1048576) (6100939/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (11841/2048) (38347/1048576) (by norm_num) hx4
  have hc4r : (8587222477/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4472335897/5000000000) := cos_encl2 _ (11841/2048) (isub (8587222477/10000000000) (4472335897/5000000000) (imul_nn (8763015249/10000000000) (4384439511/5000000000) pt75.1 hd4.1 (by norm_num)) (imul_nx (-43948193/2500000000) (43948193/2500000000) pt75.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-5127631931/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1120763017/2500000000) := sin_encl2 _ (11841/2048) (iadd (-5127631931/10000000000) (-1120763017/2500000000) (imul_py (-480694921/1000000000) (-4803734789/10000000000) pt75.2 hd4.1 (by norm_num)) (imul_px (-320682721/10000000000) (320682721/10000000000) pt75.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8587222477/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4472335897/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-5127631931/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1120763017/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (393725761/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4282724839/10000000000) := imul_nn (393725761/1000000000) (4282724839/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-613779833/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-102774389/500000000) := imul_px (-613779833/2500000000) (-102774389/500000000) hp4 hs4 (by norm_num)
  have hS4 : (2432184653/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (231395433/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (31243491/78125000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (249077227/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp99 rp100 h1 h2
  have hx5r : (10884628601785508421/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (109280834254335821/5120000000000000) := imul_nn (10884628601785508421/512000000000000000) (109280834254335821/5120000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2526525/1048576) (2616003/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2511/1024) (44739/1048576) (by norm_num) hx5
  have hc5r : (-319496061/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3718784369/5000000000) := cos_encl2 _ (2511/1024) (isub (-319496061/400000000) (-3718784369/5000000000) (imul_py (-771599673/1000000000) (-7708973533/10000000000) pt78.1 hd5.1 (by norm_num)) (imul_px (-54280959/2000000000) (54280959/2000000000) pt78.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1205216073/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3345149227/5000000000) := sin_encl2 _ (2511/1024) (iadd (1205216073/2000000000) (3345149227/5000000000) (imul_nn (158882361/250000000) (6361084379/10000000000) pt78.2 hd5.1 (by norm_num)) (imul_nx (-13168563/400000000) (13168563/400000000) pt78.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-319496061/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3718784369/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1205216073/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (3345149227/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3396861449/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-601575549/2000000000) := imul_px (-3396861449/10000000000) (-601575549/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (487409627/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (711308203/2500000000) := imul_nn (487409627/2000000000) (711308203/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (1467507857/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (34712601/125000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (6436214983/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (978347169/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp101 rp102 h1 h2
  have hx6r : (12117669290383019323/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (243320935921290731/10240000000000000) := imul_nn (12117669290383019323/512000000000000000) (243320935921290731/10240000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (315737/65536) (321959/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (2491/512) (3111/65536) (by norm_num) hx6
  have hc6r : (210325491/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (995838239/5000000000) := cos_encl2 _ (2491/512) (isub (210325491/2000000000) (995838239/5000000000) (imul_nn (95049641/625000000) (1522509677/10000000000) pt81.1 hd6.1 (by norm_num)) (imul_nx (-469166801/10000000000) (469166801/10000000000) pt81.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-995569233/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9800009281/10000000000) := sin_encl2 _ (2491/512) (iadd (-995569233/1000000000) (-9800009281/10000000000) (imul_py (-4941709327/5000000000) (-9872282957/10000000000) pt81.2 hd6.1 (by norm_num)) (imul_px (-18068419/2500000000) (18068419/2500000000) pt81.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (210325491/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (995838239/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-995569233/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9800009281/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (383841273/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (192205643/2500000000) := imul_nn (383841273/10000000000) (192205643/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-768614889/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-3576977779/10000000000) := imul_px (-768614889/2000000000) (-3576977779/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (185134913/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (886457663/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1296570269/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4249799573/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp103 rp104 h1 h2
  have hx7r : (13160190338054765177/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (330318247802290629/12800000000000000) := imul_nn (13160190338054765177/512000000000000000) (330318247802290629/12800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (598477/1048576) (706099/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (637/1024) (53811/1048576) (by norm_num) hx7
  have hc7r : (3908498059/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8425778557/10000000000) := cos_encl2 _ (637/1024) (isub (3908498059/5000000000) (8425778557/10000000000) (imul_nn (1623207357/2000000000) (812673789/1000000000) pt84.1 hd7.1 (by norm_num)) (imul_px (-299040667/10000000000) (299040667/10000000000) pt84.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (675308319/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (249769531/400000000) := sin_encl2 _ (637/1024) (iadd (675308319/1250000000) (249769531/400000000) (imul_nn (2909757929/5000000000) (5827188969/10000000000) pt84.2 hd7.1 (by norm_num)) (imul_px (-208524653/5000000000) (208524653/5000000000) pt84.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (3908498059/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (8425778557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (675308319/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (249769531/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (2616206867/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (374594911/1250000000) := imul_nn (2616206867/10000000000) (374594911/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (4520269/25000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (555215133/2500000000) := imul_nn (4520269/25000000) (555215133/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (4467555997/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (327129497/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2200624069/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1294132021/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp105 rp106 h1 h2
  have hx8r : (14063263146374407463/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1411940806801213633/51200000000000000) := imul_nn (14063263146374407463/512000000000000000) (1411940806801213633/51200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (611867/262144) (640741/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (4893/2048) (14437/262144) (by norm_num) hx8
  have hc8r : (-30706651/40000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5530271/8000000) := cos_encl2 _ (4893/2048) (isub (-30706651/40000000) (-5530271/8000000) (imul_py (-3650143107/5000000000) (-3644607643/5000000000) pt87.1 hd8.1 (by norm_num)) (imul_px (-47047067/1250000000) (47047067/1250000000) pt87.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (6421754587/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3618106409/5000000000) := sin_encl2 _ (4893/2048) (iadd (6421754587/10000000000) (3618106409/5000000000) (imul_nn (1705950419/2500000000) (6834165729/10000000000) pt87.2 hd8.1 (by norm_num)) (imul_nx (-402047089/10000000000) (402047089/10000000000) pt87.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-30706651/40000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5530271/8000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (6421754587/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3618106409/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-508669981/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2146189799/10000000000) := imul_px (-508669981/2000000000) (-2146189799/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1993725687/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1198712369/5000000000) := imul_nn (1993725687/10000000000) (1198712369/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (481051523/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4396400141/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (255798953/400000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (8868084843/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-2060812567/10000000000) (-168368033/2000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (21117777333/2500000000) (367518897/31250000) hT hI8 (by norm_num)
  have e3 := icmul (-508669981/250000000) (-2146189799/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (2482539901/400000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (99594688483/10000000000) := iadd (2482539901/400000000) (99594688483/10000000000) (iadd (16482059353/2000000000) (186822731/16000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (25416808203/10000000000) (58303822183/10000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-4156914771/10000000000) (-349725131/1250000000) hM hI8 (by norm_num)
  have f3 := icmul (1993725687/1250000000) (1198712369/625000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (9035211347/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (23255465729/5000000000) := isub (9035211347/10000000000) (23255465729/5000000000) (isub (28214609251/10000000000) (31230368477/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (938958037/10000000000) (298048817/2500000000) hM hr8 (by norm_num)
  have u2 := imul_nn (26335091447/10000000000) (158969863/50000000) hT hi8 (by norm_num)
  have hY := iadd (6818512371/2500000000) (8246541967/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-33729191123/10000000000) (-44295293/15625000) hT hr8 (by norm_num)
  have v2 := imul_py (-561896423/5000000000) (-218063747/2500000000) hM hi8 (by norm_num)
  have hYI := isub (-6571387227/2000000000) (-13612597337/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-220171070099/1250000000) (-1747096900939/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4127807617/5000000000) (8288574219/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (74992030933/2000000000) (447977656177/10000000000) hw hr8 (by norm_num)
  have g2 := imul_nn (329188643/2000000000) (248390411/625000000) hwi hi8 (by norm_num)
  have hZ := iadd (9415152447/250000000) (451951902753/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-4216148891/10000000000) (-1771811719/10000000000) hwi hr8 (by norm_num)
  have g4 := imul_py (-211137428019/5000000000) (-87080799227/2500000000) hw hi8 (by norm_num)
  have hZI := isub (344107048017/10000000000) (420503044319/10000000000) g3 g4 (by norm_num)
  have hPR2 : (49493393777/10000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (45332748031/5000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (262322571/100000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (67319639571/10000000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (49493393777/10000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (262322571/100000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (17/32) (9/16) (3395/256) (347403/1048576) (49493393777/10000000000) (262322571/100000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (421/32) ≤ t) (h4 : t ≤ (6763/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (421/32) ≤ t ∧ t ≤ (6763/512) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp107 rp108 h1 h2
  have hx2r : (145907481507672447/16000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2343877191066460171/256000000000000000) := imul_nn (145907481507672447/16000000000000000) (2343877191066460171/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1486897/524288) (1506255/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (2923/1024) (9679/524288) (by norm_num) hx2
  have hc2r : (-9642966877/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9536778277/10000000000) := cos_encl2 _ (2923/1024) (isub (-9642966877/10000000000) (-9536778277/10000000000) (imul_py (-1918137949/2000000000) (-9589055409/10000000000) pt39.1 hd2.1 (by norm_num)) (imul_px (-13069283/2500000000) (13069283/2500000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (2654187207/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (3008781569/10000000000) := sin_encl2 _ (2923/1024) (iadd (2654187207/10000000000) (3008781569/10000000000) (imul_nn (353905389/1250000000) (88491427/312500000) pt39.2 hd2.1 (by norm_num)) (imul_nx (-35411181/2000000000) (35411181/2000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9642966877/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9536778277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (2654187207/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3008781569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-652952189/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6183834133/10000000000) := imul_px (-652952189/1000000000) (-6183834133/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (107564191/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2037329939/10000000000) := imul_nn (107564191/625000000) (2037329939/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (347047811/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3816165867/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (107564191/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2037329939/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp109 rp110 h1 h2
  have hx3r : (231257886764440969/16000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7429914908268440237/512000000000000000) := imul_nn (231257886764440969/16000000000000000) (7429914908268440237/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (989251/524288) (1019837/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (981/512) (15293/524288) (by norm_num) hx3
  have hc3r : (-365851189/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-777027347/2500000000) := cos_encl2 _ (981/512) (isub (-365851189/1000000000) (-777027347/2500000000) (imul_py (-3384030453/10000000000) (-135303633/400000000) pt42.1 hd3.1 (by norm_num)) (imul_px (-274481437/10000000000) (274481437/10000000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (930730039/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1901744341/2000000000) := sin_encl2 _ (981/512) (iadd (930730039/1000000000) (1901744341/2000000000) (imul_nn (4703004727/5000000000) (9410012641/10000000000) pt42.2 hd3.1 (by norm_num)) (imul_nx (-12338633/1250000000) (12338633/1250000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-365851189/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-777027347/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (930730039/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1901744341/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-49301929/250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1564211079/10000000000) := imul_px (-49301929/250000000) (-1564211079/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4684063711/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5125562921/10000000000) := imul_nn (4684063711/10000000000) (5125562921/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (29968019/200000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (562988697/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6405090767/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (358144643/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp111 rp112 h1 h2
  have hx4r : (291814963015540659/16000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (468775438212991757/25600000000000000) := imul_nn (291814963015540659/16000000000000000) (468775438212991757/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (5947333/1048576) (6024251/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (11691/2048) (38459/1048576) (by norm_num) hx4
  have hc4r : (8188598539/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1718596273/2000000000) := cos_encl2 _ (11691/2048) (isub (8188598539/10000000000) (1718596273/2000000000) (imul_nn (8387967119/10000000000) (1678722557/2000000000) pt45.1 hd4.1 (by norm_num)) (imul_nx (-9968429/500000000) (9968429/500000000) pt45.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-5743595111/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5124227827/10000000000) := sin_encl2 _ (11691/2048) (iadd (-5743595111/10000000000) (-5124227827/10000000000) (imul_py (-1358934887/2500000000) (-543208339/1000000000) pt45.2 hd4.1 (by norm_num)) (imul_px (-307855563/10000000000) (307855563/10000000000) pt45.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8188598539/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1718596273/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-5743595111/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-5124227827/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3442880409/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3939900633/10000000000) := imul_nn (3442880409/10000000000) (3939900633/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1316725421/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-2154471673/10000000000) := imul_px (-1316725421/5000000000) (-2154471673/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4941281359/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6191855421/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (150865597/400000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (5008421187/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp113 rp114 h1 h2
  have hx5r : (677573361134363307/32000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1088462860179783737/51200000000000000) := imul_nn (677573361134363307/32000000000000000) (1088462860179783737/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2437529/1048576) (2526823/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (303/128) (44647/1048576) (by norm_num) hx5
  have hc5r : (-7446120303/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3422071259/5000000000) := cos_encl2 _ (303/128) (isub (-7446120303/10000000000) (-3422071259/5000000000) (imul_py (-7148371313/10000000000) (-1785472877/2500000000) pt48.1 hd5.1 (by norm_num)) (imul_px (-29774899/1000000000) (29774899/1000000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (3341101293/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3648639073/5000000000) := sin_encl2 _ (303/128) (iadd (3341101293/5000000000) (3648639073/5000000000) (imul_nn (1746642731/2500000000) (437056863/625000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-152184169/5000000000) (152184169/5000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-7446120303/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3422071259/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (3341101293/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (3648639073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1505669181/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-625752563/2500000000) := imul_px (-1505669181/5000000000) (-625752563/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (2443786279/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (184446503/625000000) := imul_nn (2443786279/10000000000) (184446503/625000000) hp5 hs5 (by norm_num)
  have hS5 : (1929942997/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3688845169/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1553856551/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1591913047/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp115 rp116 h1 h2
  have hx6r : (754330736544617941/32000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2423533858079071007/102400000000000000) := imul_nn (754330736544617941/32000000000000000) (2423533858079071007/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (4952681/1048576) (5051799/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (4885/1024) (49559/1048576) (by norm_num) hx6
  have hc6r : (108378967/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (13158683/125000000) := cos_encl2 _ (4885/1024) (isub (108378967/10000000000) (13158683/125000000) (imul_nn (29010621/500000000) (580861187/10000000000) pt51.1 hd6.1 (by norm_num)) (imul_nx (-471833453/10000000000) (471833453/10000000000) pt51.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-78207571/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4972256133/5000000000) := sin_encl2 _ (4885/1024) (iadd (-78207571/78125000) (-4972256133/5000000000) (imul_py (-9983115761/10000000000) (-9971965593/10000000000) pt51.2 hd6.1 (by norm_num)) (imul_px (-27453327/10000000000) (27453327/10000000000) pt51.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (108378967/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (13158683/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-78207571/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4972256133/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (17683583/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (384231107/10000000000) := imul_nn (17683583/5000000000) (384231107/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-3653834543/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-811294927/2500000000) := imul_px (-3653834543/10000000000) (-811294927/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1965310163/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1018269069/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2561591661/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4714385527/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp117 rp118 h1 h2
  have hx7r : (819228172751893559/32000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3290047584516776913/128000000000000000) := imul_nn (819228172751893559/32000000000000000) (3290047584516776913/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (122719/262144) (149665/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (133/256) (13473/262144) (by norm_num) hx7
  have hc7r : (8413890703/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1787136897/2000000000) := cos_encl2 _ (133/256) (isub (8413890703/10000000000) (1787136897/2000000000) (imul_nn (8669055219/10000000000) (8680519969/10000000000) pt54.1 hd7.1 (by norm_num)) (imul_px (-63791129/2500000000) (63791129/2500000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (282002303/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5410871869/10000000000) := sin_encl2 _ (133/256) (iadd (282002303/625000000) (5410871869/10000000000) (imul_nn (2479087893/5000000000) (4964732931/10000000000) pt54.2 hd7.1 (by norm_num)) (imul_px (-223069469/5000000000) (223069469/5000000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (8413890703/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1787136897/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (282002303/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (5410871869/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (623376419/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (747653561/2500000000) := imul_nn (623376419/2500000000) (747653561/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (668584243/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1810922321/10000000000) := imul_nn (668584243/5000000000) (1810922321/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (4458815839/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (176592263/250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3898760147/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (815663481/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp119 rp120 h1 h2
  have hx8r : (875444889046817321/32000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14063263146386756701/512000000000000000) := imul_nn (875444889046817321/32000000000000000) (14063263146386756701/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2332985/1048576) (2448071/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (4669/2048) (57543/1048576) (by norm_num) hx8
  have hc8r : (-6927195919/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-380270793/625000000) := cos_encl2 _ (4669/2048) (isub (-6927195919/10000000000) (-380270793/625000000) (imul_py (-101729157/156250000) (-6500862559/10000000000) pt57.1 hd8.1 (by norm_num)) (imul_px (-416529871/10000000000) (416529871/10000000000) pt57.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (3610744683/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1589498737/2000000000) := sin_encl2 _ (4669/2048) (iadd (3610744683/5000000000) (1589498737/2000000000) (imul_nn (3789388509/5000000000) (7590206033/10000000000) pt57.2 hd8.1 (by norm_num)) (imul_nx (-89321913/2500000000) (89321913/2500000000) pt57.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6927195919/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-380270793/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (3610744683/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1589498737/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2150649253/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1658751893/10000000000) := imul_px (-2150649253/10000000000) (-1658751893/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1968771231/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (616853903/2500000000) := imul_nn (1968771231/10000000000) (616853903/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (1154083293/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5404938627/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2933765689/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (449636173/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-47293213/200000000) (-865562469/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (77194709691/10000000000) (14848092959/1250000000) hT hI8 (by norm_num)
  have e3 := icmul (-2150649253/1250000000) (-1658751893/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (57624855017/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (104649166059/10000000000) := iadd (57624855017/10000000000) (104649166059/10000000000) (iadd (74830049041/10000000000) (117919181203/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (30366816647/10000000000) (4462109367/625000000) hT hS8 (by norm_num)
  have f2 := imul_py (-1967158257/5000000000) (-1100162133/5000000000) hM hI8 (by norm_num)
  have f3 := icmul (1968771231/1250000000) (616853903/312500000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (12827816017/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (29788948269/5000000000) := isub (12827816017/10000000000) (29788948269/5000000000) (isub (32567140913/10000000000) (37664033193/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (622031959/10000000000) (940909049/10000000000) hM hr8 (by norm_num)
  have u2 := imul_nn (25901646507/10000000000) (16296027133/5000000000) hT hi8 (by norm_num)
  have hY := iadd (13261839233/5000000000) (6706592663/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-28407892379/10000000000) (-681967331/312500000) hT hr8 (by norm_num)
  have v2 := imul_py (-1079494331/10000000000) (-738289211/10000000000) hM hi8 (by norm_num)
  have hYI := isub (-864675099/312500000) (-20743460261/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-174750705719/1000000000) (-177457/1024) hm hsq (by norm_num)
  have hwi := imul_nn (421/256) (16511230469/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (71864534833/2500000000) (93956868679/2500000000) hw hr8 (by norm_num)
  have g2 := imul_nn (3237705813/10000000000) (8148013567/10000000000) hwi hi8 (by norm_num)
  have hZ := iadd (58139169029/2000000000) (383975488283/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1420394619/2000000000) (-681967331/2500000000) hwi hr8 (by norm_num)
  have g4 := imul_py (-862365239/20000000) (-6823676491/200000000) hw hi8 (by norm_num)
  have hZI := isub (66816370291/2000000000) (13389210943/312500000) g3 g4 (by norm_num)
  have hPR2 : (43886455079/10000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (11923383937/1250000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3334945679/1250000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (77875768437/10000000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (43886455079/10000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3334945679/1250000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (9/16) (5/8) (6763/512) (1302183/4194304) (43886455079/10000000000) (3334945679/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (6763/512) ≤ t) (h4 : t ≤ (3395/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6763/512) ≤ t ∧ t ≤ (3395/256) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp107 rp108 h1 h2
  have hx2r : (2343877191060305841/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (235323467800403143/25600000000000000) := imul_nn (2343877191060305841/256000000000000000) (235323467800403143/25600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1505813/524288) (1525227/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (185/64) (9707/524288) (by norm_num) hx2
  have hc2r : (-973270517/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-96390859/100000000) := cos_encl2 _ (185/64) (isub (-973270517/1000000000) (-96390859/100000000) (imul_py (-2421681417/2500000000) (-4842532701/5000000000) pt69.1 hd2.1 (by norm_num)) (imul_px (-22989751/5000000000) (22989751/5000000000) pt69.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (287955291/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1331380161/5000000000) := sin_encl2 _ (185/64) (iadd (287955291/1250000000) (1331380161/5000000000) (imul_nn (2482988501/10000000000) (2483414149/10000000000) pt69.2 hd2.1 (by norm_num)) (imul_nx (-179346173/10000000000) (179346173/10000000000) pt69.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-973270517/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-96390859/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (287955291/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1331380161/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-411892887/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3125086201/5000000000) := imul_px (-411892887/625000000) (-3125086201/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1493726879/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (18030293/100000000) := imul_nn (1493726879/10000000000) (18030293/100000000) hp2 hs2 (by norm_num)
  have hS2 : (213107113/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1874913799/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1493726879/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (18030293/100000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp109 rp110 h1 h2
  have hx3r : (3714957454128062407/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (745957744006250321/51200000000000000) := imul_nn (3714957454128062407/256000000000000000) (745957744006250321/51200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2039609/1048576) (2100423/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4043/2048) (30407/1048576) (by norm_num) hx3
  have hc3r : (-4191500771/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-365641899/1000000000) := cos_encl2 _ (4043/2048) (isub (-4191500771/10000000000) (-365641899/1000000000) (imul_py (-156991399/400000000) (-1961567393/5000000000) pt72.1 hd3.1 (by norm_num)) (imul_px (-66678949/2500000000) (66678949/2500000000) pt72.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4539966127/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (145491003/156250000) := sin_encl2 _ (4043/2048) (iadd (4539966127/5000000000) (145491003/156250000) (imul_nn (9193744641/10000000000) (1839522361/2000000000) pt72.2 hd3.1 (by norm_num)) (imul_nx (-113812387/10000000000) (113812387/10000000000) pt72.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4191500771/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-365641899/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4539966127/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (145491003/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2259378453/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-368031519/2000000000) := imul_px (-2259378453/10000000000) (-368031519/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (4569636671/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1254803013/2500000000) := imul_nn (4569636671/10000000000) (1254803013/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (230067071/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1909670003/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (121267271/200000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (852780169/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp111 rp112 h1 h2
  have hx4r : (4687754382123756477/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (47064693560050481/2560000000000000) := imul_nn (4687754382123756477/256000000000000000) (47064693560050481/2560000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6024245/1048576) (6100939/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (11841/2048) (38347/1048576) (by norm_num) hx4
  have hc4r : (8587222477/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4472335897/5000000000) := cos_encl2 _ (11841/2048) (isub (8587222477/10000000000) (4472335897/5000000000) (imul_nn (8763015249/10000000000) (4384439511/5000000000) pt75.1 hd4.1 (by norm_num)) (imul_nx (-43948193/2500000000) (43948193/2500000000) pt75.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-5127631931/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1120763017/2500000000) := sin_encl2 _ (11841/2048) (iadd (-5127631931/10000000000) (-1120763017/2500000000) (imul_py (-480694921/1000000000) (-4803734789/10000000000) pt75.2 hd4.1 (by norm_num)) (imul_px (-320682721/10000000000) (320682721/10000000000) pt75.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8587222477/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4472335897/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-5127631931/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1120763017/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (225655067/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4101151459/10000000000) := imul_nn (225655067/625000000) (4101151459/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-470206077/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-942445283/5000000000) := imul_px (-470206077/2000000000) (-942445283/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (4760816427/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3005410731/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (742466633/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2468675393/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp113 rp114 h1 h2
  have hx5r : (10884628601785508421/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (109280834254335821/5120000000000000) := imul_nn (10884628601785508421/512000000000000000) (109280834254335821/5120000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2526525/1048576) (2616003/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2511/1024) (44739/1048576) (by norm_num) hx5
  have hc5r : (-319496061/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3718784369/5000000000) := cos_encl2 _ (2511/1024) (isub (-319496061/400000000) (-3718784369/5000000000) (imul_py (-771599673/1000000000) (-7708973533/10000000000) pt78.1 hd5.1 (by norm_num)) (imul_px (-54280959/2000000000) (54280959/2000000000) pt78.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1205216073/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3345149227/5000000000) := sin_encl2 _ (2511/1024) (iadd (1205216073/2000000000) (3345149227/5000000000) (imul_nn (158882361/250000000) (6361084379/10000000000) pt78.2 hd5.1 (by norm_num)) (imul_nx (-13168563/400000000) (13168563/400000000) pt78.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-319496061/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3718784369/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1205216073/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (3345149227/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1615120871/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2720035527/10000000000) := imul_px (-1615120871/5000000000) (-2720035527/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2203832093/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2705671083/10000000000) := imul_nn (2203832093/10000000000) (2705671083/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (306114937/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (658157187/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2958082629/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (7643021869/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp115 rp116 h1 h2
  have hx6r : (12117669290383019323/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (243320935921290731/10240000000000000) := imul_nn (12117669290383019323/512000000000000000) (243320935921290731/10240000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (315737/65536) (321959/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (2491/512) (3111/65536) (by norm_num) hx6
  have hc6r : (210325491/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (995838239/5000000000) := cos_encl2 _ (2491/512) (isub (210325491/2000000000) (995838239/5000000000) (imul_nn (95049641/625000000) (1522509677/10000000000) pt81.1 hd6.1 (by norm_num)) (imul_nx (-469166801/10000000000) (469166801/10000000000) pt81.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-995569233/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9800009281/10000000000) := sin_encl2 _ (2491/512) (iadd (-995569233/1000000000) (-9800009281/10000000000) (imul_py (-4941709327/5000000000) (-9872282957/10000000000) pt81.2 hd6.1 (by norm_num)) (imul_px (-18068419/2500000000) (18068419/2500000000) pt81.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (210325491/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (995838239/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-995569233/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9800009281/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (171588107/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (90869663/1250000000) := imul_nn (171588107/5000000000) (90869663/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-3633804653/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-3198024237/10000000000) := imul_px (-3633804653/10000000000) (-3198024237/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1873750899/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4017743239/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (456472121/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4340818/9765625) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp117 rp118 h1 h2
  have hx7r : (13160190338054765177/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (330318247802290629/12800000000000000) := imul_nn (13160190338054765177/512000000000000000) (330318247802290629/12800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (598477/1048576) (706099/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (637/1024) (53811/1048576) (by norm_num) hx7
  have hc7r : (3908498059/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8425778557/10000000000) := cos_encl2 _ (637/1024) (isub (3908498059/5000000000) (8425778557/10000000000) (imul_nn (1623207357/2000000000) (812673789/1000000000) pt84.1 hd7.1 (by norm_num)) (imul_px (-299040667/10000000000) (299040667/10000000000) pt84.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (675308319/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (249769531/400000000) := sin_encl2 _ (637/1024) (iadd (675308319/1250000000) (249769531/400000000) (imul_nn (2909757929/5000000000) (5827188969/10000000000) pt84.2 hd7.1 (by norm_num)) (imul_px (-208524653/5000000000) (208524653/5000000000) pt84.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (3908498059/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (8425778557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (675308319/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (249769531/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1158306239/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (2819957823/10000000000) := imul_nn (1158306239/5000000000) (2819957823/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (400263133/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (417967039/2000000000) := imul_nn (400263133/2500000000) (417967039/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (4190363377/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3418850531/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3883413137/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6534832827/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp119 rp120 h1 h2
  have hx8r : (14063263146374407463/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1411940806801213633/51200000000000000) := imul_nn (14063263146374407463/512000000000000000) (1411940806801213633/51200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (611867/262144) (640741/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (4893/2048) (14437/262144) (by norm_num) hx8
  have hc8r : (-30706651/40000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5530271/8000000) := cos_encl2 _ (4893/2048) (isub (-30706651/40000000) (-5530271/8000000) (imul_py (-3650143107/5000000000) (-3644607643/5000000000) pt87.1 hd8.1 (by norm_num)) (imul_px (-47047067/1250000000) (47047067/1250000000) pt87.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (6421754587/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3618106409/5000000000) := sin_encl2 _ (4893/2048) (iadd (6421754587/10000000000) (3618106409/5000000000) (imul_nn (1705950419/2500000000) (6834165729/10000000000) pt87.2 hd8.1 (by norm_num)) (imul_nx (-402047089/10000000000) (402047089/10000000000) pt87.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-30706651/40000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5530271/8000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (6421754587/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3618106409/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2383332189/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-942312407/5000000000) := imul_px (-2383332189/10000000000) (-942312407/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (1750742131/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (561647017/2500000000) := imul_nn (1750742131/10000000000) (561647017/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (451757797/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (619134531/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1408538817/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1756284179/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp121 rp122 h1 h2
  have hx9r : (3714957454129631423/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1491915488011898369/51200000000000000) := imul_nn (3714957454129631423/128000000000000000) (1491915488011898369/51200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2039609/524288) (2100423/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (4043/1024) (30407/524288) (by norm_num) hx9
  have hc9r : (-11465521/15625000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6488854909/10000000000) := cos_encl2 _ (4043/1024) (isub (-11465521/15625000) (-6488854909/10000000000) (imul_py (-6919212581/10000000000) (-863446971/1250000000) pt90.1 hd9.1 (by norm_num)) (imul_nx (-418720859/10000000000) (418720859/10000000000) pt90.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1524204313/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1361259131/2000000000) := sin_encl2 _ (4043/1024) (iadd (-1524204313/2000000000) (-1361259131/2000000000) (imul_py (-7219729723/10000000000) (-7207587497/10000000000) pt90.2 hd9.1 (by norm_num)) (imul_nx (-200645921/5000000000) (200645921/5000000000) pt90.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-11465521/15625000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6488854909/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1524204313/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1361259131/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1066062213/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1643487011/10000000000) := imul_px (-1066062213/5000000000) (-1643487011/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2214379071/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-861943953/5000000000) := imul_px (-2214379071/10000000000) (-861943953/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (-162546619/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3309589237/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3419776197/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7057532989/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_nx (-361986323/2500000000) (35557073/2500000000) hM hS9 (by norm_num)
  have e2 := imul_nn (2823235647/625000000) (93595017569/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (-9594559917/5000000000) (-14791383099/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (12267352613/5000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (39472931381/5000000000) := iadd (12267352613/5000000000) (39472931381/5000000000) (iadd (2186191253/500000000) (93737245861/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-431129509/1000000000) (1097271041/250000000) hT hS9 (by norm_num)
  have f2 := imul_py (-3087670683/10000000000) (-1282416073/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (-19929411639/10000000000) (-7757495577/5000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (12486112137/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (33453961981/5000000000) := isub (12486112137/10000000000) (33453961981/5000000000) (isub (-3028879017/10000000000) (46978512323/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (616307629/10000000000) (932804437/10000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-14683236223/5000000000) (-11385404207/5000000000) hT hi9 (by norm_num)
  have hY := iadd (-28750164817/10000000000) (-21838003977/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-14137817239/5000000000) (-2713599281/1250000000) hT hr9 (by norm_num)
  have v2 := imul_nx (161614491/2500000000) (242197711/2500000000) hM hi9 (by norm_num)
  have hYI := isub (-14622212661/5000000000) (-5588813053/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-880733108521/5000000000) (-1746882057189/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4127807617/2500000000) (3395/1024) hT h2s (by norm_num)
  have g1 := imul_nx (287097797073/10000000000) (375566514693/10000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-114712783/156250000) (-2846351051/10000000000) hwi hi9 (by norm_num)
  have hZ := iadd (279756178961/10000000000) (186360081821/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-353445431/500000000) (-33919991/125000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (301142885159/10000000000) (39005539253/1000000000) hw hi9 (by norm_num)
  have hZI := isub (-7942486023/200000000) (-303856484439/10000000000) g3 g4 (by norm_num)
  have hPR2 : (9511010551/2500000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (48386028899/5000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (999333069/500000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (2459895333/312500000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9511010551/2500000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (999333069/500000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (9/16) (5/8) (3395/256) (4874821/16777216) (9511010551/2500000000) (999333069/500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (3395/256) ≤ t) (h4 : t ≤ (6817/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3395/256) ≤ t ∧ t ≤ (6817/512) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp70 rp71 h1 h2
  have hx2r : (235323467799785253/25600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2362592164941602689/256000000000000000) := imul_nn (235323467799785253/25600000000000000) (2362592164941602689/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1525049/524288) (1544391/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (5995/2048) (9671/524288) (by norm_num) hx2
  have hc2r : (-2452598047/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4865128691/5000000000) := cos_encl2 _ (5995/2048) (isub (-2452598047/2500000000) (-4865128691/5000000000) (imul_py (-4885577977/5000000000) (-610593351/625000000) pt123.1 hd2.1 (by norm_num)) (imul_px (-19618117/5000000000) (19618117/5000000000) pt123.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (973244779/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (2307328309/10000000000) := sin_encl2 _ (5995/2048) (iadd (973244779/5000000000) (2307328309/10000000000) (imul_nn (425345599/2000000000) (132943117/625000000) pt123.2 hd2.1 (by norm_num)) (imul_nx (-180238437/10000000000) (180238437/10000000000) pt123.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2452598047/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4865128691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (973244779/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2307328309/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3468498239/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3366449109/5000000000) := imul_px (-3468498239/5000000000) (-3366449109/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (168360347/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1631527879/10000000000) := imul_nn (168360347/1250000000) (1631527879/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1531501761/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1633550891/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (168360347/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1631527879/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp73 rp74 h1 h2
  have hx3r : (372978872002506931/25600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7489239971856566183/512000000000000000) := imul_nn (372978872002506931/25600000000000000) (7489239971856566183/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1050209/524288) (1080735/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2081/1024) (15263/524288) (by norm_num) hx3
  have hc3r : (-1178241161/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4189733071/10000000000) := cos_encl2 _ (2081/1024) (isub (-1178241161/2500000000) (-4189733071/10000000000) (imul_py (-1113073047/2500000000) (-4450405527/10000000000) pt124.1 hd3.1 (by norm_num)) (imul_px (-32584057/1250000000) (32584057/1250000000) pt124.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (441037873/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4541890413/5000000000) := sin_encl2 _ (2081/1024) (iadd (441037873/500000000) (4541890413/5000000000) (imul_nn (8950371977/10000000000) (8954166309/10000000000) pt124.2 hd3.1 (by norm_num)) (imul_nx (-129614517/10000000000) (129614517/10000000000) pt124.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1178241161/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4189733071/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (441037873/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4541890413/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-13605161/50000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1168653019/5000000000) := imul_px (-13605161/50000000) (-1168653019/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (30754957/62500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1311131209/2500000000) := imul_nn (30754957/62500000) (1311131209/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (170985661/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (29056117/312500000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (783459487/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1375210543/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp76 rp77 h1 h2
  have hx4r : (470646935599886241/25600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (472518432988017863/25600000000000000) := imul_nn (470646935599886241/25600000000000000) (472518432988017863/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (3050451/524288) (3088941/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (11991/2048) (19245/524288) (by norm_num) hx4
  have hc4r : (446928819/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4624773797/5000000000) := cos_encl2 _ (11991/2048) (isub (446928819/500000000) (4624773797/5000000000) (imul_nn (9090997623/10000000000) (9097126351/10000000000) pt125.1 hd4.1 (by norm_num)) (imul_nx (-152421243/10000000000) (152421243/10000000000) pt125.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-4486311443/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-953914731/2500000000) := sin_encl2 _ (11991/2048) (iadd (-4486311443/10000000000) (-953914731/2500000000) (imul_py (-4152383913/10000000000) (-2074793227/5000000000) pt125.2 hd4.1 (by norm_num)) (imul_px (-33392753/1000000000) (33392753/1000000000) pt125.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (446928819/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4624773797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-4486311443/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-953914731/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4279803679/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (46247749/100000000) := imul_nn (4279803679/10000000000) (46247749/100000000) hp4 hc4 (by norm_num)
  have hi4 : (-2243156257/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1826943173/10000000000) := imul_px (-2243156257/10000000000) (-1826943173/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4621775001/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1388642661/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (4024519639/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2524554771/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp79 rp80 h1 h2
  have hx5r : (1092808342542120393/51200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1097153824906932683/51200000000000000) := imul_nn (1092808342542120393/51200000000000000) (1097153824906932683/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2615157/1048576) (2704523/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (5195/2048) (44683/1048576) (by norm_num) hx5
  have hc5r : (-4233769757/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1993839503/2500000000) := cos_encl2 _ (5195/2048) (isub (-4233769757/5000000000) (-1993839503/2500000000) (imul_py (-822518273/1000000000) (-2054428699/2500000000) pt126.1 hd5.1 (by norm_num)) (imul_px (-15147299/625000000) (15147299/625000000) pt126.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1066344621/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1207577359/2000000000) := sin_encl2 _ (5195/2048) (iadd (1066344621/2000000000) (1207577359/2000000000) (imul_nn (284111153/500000000) (142184671/250000000) pt126.2 hd5.1 (by norm_num)) (imul_nx (-70099991/2000000000) (70099991/2000000000) pt126.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4233769757/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1993839503/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1066344621/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1207577359/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-189340013/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3391737237/10000000000) := imul_px (-189340013/500000000) (-3391737237/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1133729907/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2700226111/10000000000) := imul_nn (1133729907/5000000000) (2700226111/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (834974741/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2162833407/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (6291979453/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (7749335653/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp82 rp83 h1 h2
  have hx6r : (1216604679605215159/51200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2442884860346743613/102400000000000000) := imul_nn (1216604679605215159/51200000000000000) (2442884860346743613/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2575407/524288) (2624977/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (10157/2048) (24785/524288) (by norm_num) hx6
  have hc6r : (496165079/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (363018969/1250000000) := cos_encl2 _ (10157/2048) (isub (496165079/2500000000) (363018969/1250000000) (imul_nn (1221519791/5000000000) (1222886243/5000000000) pt127.1 hd6.1 (by norm_num)) (imul_nx (-229189633/5000000000) (229189633/5000000000) pt127.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1226489833/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9569842919/10000000000) := sin_encl2 _ (10157/2048) (iadd (-1226489833/1250000000) (-9569842919/10000000000) (imul_py (-4848149053/5000000000) (-9685463477/10000000000) pt127.2 hd6.1 (by norm_num)) (imul_px (-57810279/5000000000) (57810279/5000000000) pt127.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (496165079/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (363018969/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1226489833/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9569842919/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (47882101/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (592807689/5000000000) := imul_nn (47882101/625000000) (592807689/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-4005700337/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-3694126851/10000000000) := imul_px (-4005700337/10000000000) (-3694126851/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1601088357/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (669689757/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (571569779/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2027604401/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp85 rp86 h1 h2
  have hx7r : (1321272991207923341/51200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3316317371529035667/128000000000000000) := imul_nn (1321272991207923341/51200000000000000) (3316317371529035667/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (705927/1048576) (813689/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (371/512) (53881/1048576) (by norm_num) hx7
  have hc7r : (7137097483/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7828185411/10000000000) := cos_encl2 _ (371/512) (isub (7137097483/10000000000) (7828185411/10000000000) (imul_nn (934712359/1250000000) (3743792011/5000000000) pt128.1 hd7.1 (by norm_num)) (imul_px (-340601389/10000000000) (340601389/10000000000) pt128.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1246986051/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1402635809/2000000000) := sin_encl2 _ (371/512) (iadd (1246986051/2000000000) (1402635809/2000000000) (imul_nn (1323935841/2000000000) (1325686019/2000000000) pt128.2 hd7.1 (by norm_num)) (imul_px (-7694979/200000000) (7694979/200000000) pt128.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (7137097483/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (7828185411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1246986051/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1402635809/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1269208839/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (739694273/2500000000) := imul_nn (1269208839/5000000000) (739694273/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (221754813/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (662683381/2500000000) := imul_nn (221754813/1000000000) (662683381/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (827901207/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6307225877/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2251913623/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3352971163/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp88 rp89 h1 h2
  have hx8r : (1411940806799973779/51200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14175552989637515959/512000000000000000) := imul_nn (1411940806799973779/51200000000000000) (14175552989637515959/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2562883/1048576) (2677949/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2559/1024) (57533/1048576) (by norm_num) hx8
  have hc8r : (-208359629/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3832370157/5000000000) := cos_encl2 _ (2559/1024) (isub (-208359629/250000000) (-3832370157/5000000000) (imul_py (-4002793941/5000000000) (-999192199/1250000000) pt129.1 hd8.1 (by norm_num)) (imul_px (-164398639/5000000000) (164398639/5000000000) pt129.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (69303419/125000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3215895403/5000000000) := sin_encl2 _ (2559/1024) (iadd (69303419/125000000) (3215895403/5000000000) (imul_nn (5983522071/10000000000) (1198508451/2000000000) pt129.2 hd8.1 (by norm_num)) (imul_nx (-439248551/10000000000) (439248551/10000000000) pt129.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-208359629/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3832370157/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (69303419/125000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3215895403/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-736662831/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-507879521/2000000000) := imul_px (-736662831/2500000000) (-507879521/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (1836867829/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2273982367/10000000000) := imul_nn (1836867829/10000000000) (2273982367/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1192854711/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (235489267/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (253627803/400000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (8979924693/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp91 rp92 h1 h2
  have hx9r : (372978872002664459/12800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (14978479943707085687/512000000000000000) := imul_nn (372978872002664459/12800000000000000) (14978479943707085687/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (525051/131072) (540293/131072) hx9r (by norm_num)
  have hd9 := dtrig _ (8323/2048) (7621/131072) (by norm_num) hx9
  have hc9r : (-6502737197/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-173927407/312500000) := cos_encl2 _ (8323/2048) (isub (-6502737197/10000000000) (-173927407/312500000) (imul_py (-1509827839/2500000000) (-1205820573/2000000000) pt130.1 hd9.1 (by norm_num)) (imul_nx (-463425841/10000000000) (463425841/10000000000) pt130.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8321512407/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7605744981/10000000000) := sin_encl2 _ (8323/2048) (iadd (-8321512407/10000000000) (-7605744981/10000000000) (imul_py (-498147813/625000000) (-397844619/500000000) pt130.2 hd9.1 (by norm_num)) (imul_nx (-351147399/10000000000) (351147399/10000000000) pt130.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-6502737197/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-173927407/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8321512407/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7605744981/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-21675801/100000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1732113789/10000000000) := imul_px (-21675801/100000000) (-1732113789/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-346729849/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-473402093/2000000000) := imul_px (-346729849/1250000000) (-473402093/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (-974725389/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2035714483/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3566856283/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1653228557/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp132 rp133 h1 h2
  have hx10r : (156345527814232169/5120000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (7848361289473246173/256000000000000000) := imul_nn (156345527814232169/5120000000000000) (7848361289473246173/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (5665971/1048576) (5793613/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (11191/2048) (63821/1048576) (by norm_num) hx10
  have hc10r : (6373589083/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (291011387/400000000) := cos_encl2 _ (11191/2048) (isub (6373589083/10000000000) (291011387/400000000) (imul_nn (681811077/1000000000) (1707690747/2500000000) pt131.1 hd10.1 (by norm_num)) (imul_nx (-444521687/10000000000) (444521687/10000000000) pt131.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-3859610413/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1374838359/2000000000) := sin_encl2 _ (11191/2048) (iadd (-3859610413/5000000000) (-1374838359/2000000000) (imul_py (-7303470203/10000000000) (-3644971209/5000000000) pt131.2 hd10.1 (by norm_num)) (imul_px (-415750623/10000000000) (415750623/10000000000) pt131.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6373589083/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (291011387/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-3859610413/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1374838359/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1875572261/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2300648089/10000000000) := imul_nn (1875572261/10000000000) (2300648089/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-610258273/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-2022885893/10000000000) := imul_px (-610258273/2500000000) (-2022885893/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (112605859/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1084090643/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1125823191/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (918005667/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-1084090643/5000000000) (-422271971/10000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (14930350521/10000000000) (61113717109/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (1875572261/1000000000) (2300648089/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (6303578369/2000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (20924481507/2500000000) := iadd (6303578369/2000000000) (20924481507/2500000000) (iadd (2552433847/2000000000) (30345722569/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (11946777853/10000000000) (28868148099/5000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-286876771/1250000000) (-26386481/500000000) hM hI10 (by norm_num)
  have f3 := icmul (-610258273/250000000) (-2022885893/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (32703366403/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (42220820643/5000000000) := isub (32703366403/10000000000) (42220820643/5000000000) (isub (12474507473/10000000000) (30015655183/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-230064809/2000000000) (-879174497/10000000000) hM hr10 (by norm_num)
  have u2 := imul_px (-32501020681/10000000000) (-838341993/312500000) hT hi10 (by norm_num)
  have hY := iadd (-16825672363/5000000000) (-27706118273/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1243665591/500000000) (30631871139/10000000000) hT hr10 (by norm_num)
  have v2 := imul_nx (474113881/5000000000) (610258273/5000000000) hM hi10 (by norm_num)
  have hYI := isub (11826397637/5000000000) (29683643377/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1775402870179/10000000000) (-1761075592041/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (2080383301/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-408457722049/10000000000) (-66060490599/2000000000) hw hr10 (by norm_num)
  have g2 := imul_px (-2031313793/10000000000) (0) hwi hi10 (by norm_num)
  have hZ := iadd (-205244517921/5000000000) (-66060490599/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (1914491947/10000000000) hwi hr10 (by norm_num)
  have g4 := imul_nx (89061374291/2500000000) (216690857887/5000000000) hw hi10 (by norm_num)
  have hZI := isub (-216690857887/5000000000) (-354331005217/10000000000) g3 g4 (by norm_num)
  have hPR2 : (8390041803/2000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (1955421559/200000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2850006083/2000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (69662485273/10000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8390041803/2000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2850006083/2000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (1/2) (17/32) (6817/512) (331589/1048576) (8390041803/2000000000) (2850006083/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

end RB2_H_c5
end EM

#print axioms EM.RB2_H_c5.tile0
#print axioms EM.RB2_H_c5.tile1
#print axioms EM.RB2_H_c5.tile2
#print axioms EM.RB2_H_c5.tile3
#print axioms EM.RB2_H_c5.tile4
#print axioms EM.RB2_H_c5.tile5
#print axioms EM.RB2_H_c5.tile6
#print axioms EM.RB2_H_c5.tile7
#print axioms EM.RB2_H_c5.tile8
#print axioms EM.RB2_H_c5.tile9
