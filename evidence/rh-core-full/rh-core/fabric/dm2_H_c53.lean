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
namespace RB2_H_c53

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

theorem logb38 : (909396539931359/250000000000000) ≤ Real.log (((38:ℕ)):ℝ) ∧ Real.log (((38:ℕ)):ℝ) ≤ (909396539931823/250000000000000) :=
  log_next 37 (by norm_num) 40 (144436716505731/40000000000000) (361091791264513/100000000000000) (909396539931359/250000000000000) (909396539931823/250000000000000) logb37.1 logb37.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb39 : (457945205766087/125000000000000) ≤ Real.log (((39:ℕ)):ℝ) ∧ Real.log (((39:ℕ)):ℝ) ≤ (3663561646130553/1000000000000000) :=
  log_next 38 (by norm_num) 40 (909396539931359/250000000000000) (909396539931823/250000000000000) (457945205766087/125000000000000) (3663561646130553/1000000000000000) logb38.1 logb38.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((-9627139331/10000000000) ≤ Real.cos (6995/2048) ∧ Real.cos (6995/2048) ≤ (-962713933/1000000000)) ∧ ((-2705215021/10000000000) ≤ Real.sin (6995/2048) ∧ Real.sin (6995/2048) ≤ (-135260751/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (129/256) 129 256 (11831203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 128 256 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-4721327289/5000000000) ≤ Real.cos (5747/2048) ∧ Real.cos (5747/2048) ≤ (-9442654577/10000000000)) ∧ ((3291849711/10000000000) ≤ Real.sin (5747/2048) ∧ Real.sin (5747/2048) ≤ (205740607/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (129/256) 129 256 (602803/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 128 256 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((8533910893/10000000000) ≤ Real.cos (1123/2048) ∧ Real.cos (1123/2048) ≤ (4266955447/5000000000)) ∧ ((5212711853/10000000000) ≤ Real.sin (1123/2048) ∧ Real.sin (1123/2048) ≤ (2606355927/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (129/256) 129 256 (4171651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 128 256 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-863404259/1000000000) ≤ Real.cos (7517/2048) ∧ Real.cos (7517/2048) ≤ (-8634042589/10000000000)) ∧ ((-504512721/1000000000) ≤ Real.sin (7517/2048) ∧ Real.sin (7517/2048) ≤ (-5045127209/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (129/256) 129 256 (3727987/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 128 256 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((1996218251/2000000000) ≤ Real.cos (6371/1024) ∧ Real.cos (6371/1024) ≤ (1247636407/1250000000)) ∧ ((-153667121/2500000000) ≤ Real.sin (6371/1024) ∧ Real.sin (6371/1024) ≤ (-614668483/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (129/256) 129 256 (850187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 128 256 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-626415441/1250000000) ≤ Real.cos (1073/512) ∧ Real.cos (1073/512) ≤ (-5011323527/10000000000)) ∧ ((4326853259/5000000000) ≤ Real.sin (1073/512) ∧ Real.sin (1073/512) ≤ (8653706519/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (129/256) 129 256 (6293171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 128 256 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-6805564281/10000000000) ≤ Real.cos (4059/1024) ∧ Real.cos (4059/1024) ≤ (-170139107/250000000)) ∧ ((-1831739181/2500000000) ≤ Real.sin (4059/1024) ∧ Real.sin (4059/1024) ≤ (-7326956723/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (129/256) 129 256 (5883653/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 128 256 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((1566549019/2000000000) ≤ Real.cos (5747/1024) ∧ Real.cos (5747/1024) ≤ (979093137/1250000000)) ∧ ((-124335199/200000000) ≤ Real.sin (5747/1024) ∧ Real.sin (5747/1024) ≤ (-6216759949/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (129/256) 129 256 (5544609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 128 256 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((3471956517/5000000000) ≤ Real.cos (1645/2048) ∧ Real.cos (1645/2048) ≤ (1388782607/2000000000)) ∧ ((7195976081/10000000000) ≤ Real.sin (1645/2048) ∧ Real.sin (1645/2048) ≤ (3597988041/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (129/256) 129 256 (2628957/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 128 256 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-5361946563/10000000000) ≤ Real.cos (547/256) ∧ Real.cos (547/256) ≤ (-2680973281/5000000000)) ∧ ((2110235903/2500000000) ≤ Real.sin (547/256) ∧ Real.sin (547/256) ≤ (8440943613/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (129/256) 129 256 (2505679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 128 256 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4887111839/5000000000) ≤ Real.cos (3435/1024) ∧ Real.cos (3435/1024) ≤ (-9774223677/10000000000)) ∧ ((-1056474267/5000000000) ≤ Real.sin (3435/1024) ∧ Real.sin (3435/1024) ≤ (-2112948533/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (129/256) 129 256 (4796379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 128 256 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-2360198033/10000000000) ≤ Real.cos (9163/2048) ∧ Real.cos (9163/2048) ≤ (-147512377/625000000)) ∧ ((-1943496491/2000000000) ≤ Real.sin (9163/2048) ∧ Real.sin (9163/2048) ≤ (-4858741227/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (129/256) 129 256 (4606771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 128 256 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((1791371167/2500000000) ≤ Real.cos (11287/2048) ∧ Real.cos (11287/2048) ≤ (7165484669/10000000000)) ∧ ((-697537307/1000000000) ≤ Real.sin (11287/2048) ∧ Real.sin (11287/2048) ≤ (-6975373069/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (129/256) 129 256 (4437911/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 128 256 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((9813642473/10000000000) ≤ Real.cos (99/512) ∧ Real.cos (99/512) ≤ (4906821237/5000000000)) ∧ ((384313487/2000000000) ≤ Real.sin (99/512) ∧ Real.sin (99/512) ≤ (480391859/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (129/256) 129 256 (2143137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 128 256 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((182621081/400000000) ≤ Real.cos (1123/1024) ∧ Real.cos (1123/1024) ≤ (2282763513/5000000000)) ∧ ((4448481847/5000000000) ≤ Real.sin (1123/1024) ∧ Real.sin (1123/1024) ≤ (1779392739/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (129/256) 129 256 (4149121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 128 256 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-3653678023/10000000000) ≤ Real.cos (3983/2048) ∧ Real.cos (3983/2048) ≤ (-1826839011/5000000000)) ∧ ((4654316193/5000000000) ≤ Real.sin (3983/2048) ∧ Real.sin (3983/2048) ≤ (9308632387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (129/256) 129 256 (4024285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 128 256 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-1152798899/1250000000) ≤ Real.cos (5621/2048) ∧ Real.cos (5621/2048) ≤ (-9222391191/10000000000)) ∧ ((3866199777/10000000000) ≤ Real.sin (5621/2048) ∧ Real.sin (5621/2048) ≤ (1933099889/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (129/256) 129 256 (3910029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 128 256 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9361136791/10000000000) ≤ Real.cos (3585/1024) ∧ Real.cos (3585/1024) ≤ (-936113679/1000000000)) ∧ ((-439621961/1250000000) ≤ Real.sin (3585/1024) ∧ Real.sin (3585/1024) ≤ (-3516975687/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (129/256) 129 256 (3804939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (15035/65536) :=
  rpow_hi 19 (by norm_num) (1/2) 128 256 (15035/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-473833557/1000000000) ≤ Real.cos (135/32) ∧ Real.cos (135/32) ≤ (-4738335569/10000000000)) ∧ ((-8806144221/10000000000) ≤ Real.sin (135/32) ∧ Real.sin (135/32) ≤ (-440307211/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (129/256) 129 256 (3707853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1875751/8388608) :=
  rpow_hi 20 (by norm_num) (1/2) 128 256 (1875751/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((941674787/5000000000) ≤ Real.cos (10039/2048) ∧ Real.cos (10039/2048) ≤ (75333983/400000000)) ∧ ((-4910524269/5000000000) ≤ Real.sin (10039/2048) ∧ Real.sin (10039/2048) ≤ (-9821048537/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (129/256) 129 256 (904451/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3661091/16777216) :=
  rpow_hi 21 (by norm_num) (1/2) 128 256 (3661091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((931092017/1250000000) ≤ Real.cos (2843/512) ∧ Real.cos (2843/512) ≤ (7448736137/10000000000)) ∧ ((-208501747/312500000) ≤ Real.sin (2843/512) ∧ Real.sin (2843/512) ≤ (-6672055903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (129/256) 129 256 (3533983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3576917/16777216) :=
  rpow_hi 22 (by norm_num) (1/2) 128 256 (3576917/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((4970398161/5000000000) ≤ Real.cos (12645/2048) ∧ Real.cos (12645/2048) ≤ (9940796323/10000000000)) ∧ ((-1086539681/10000000000) ≤ Real.sin (12645/2048) ∧ Real.sin (12645/2048) ≤ (-6790873/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (129/256) 129 256 (3455703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1749147/8388608) :=
  rpow_hi 23 (by norm_num) (1/2) 128 256 (1749147/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((8838266663/10000000000) ≤ Real.cos (997/2048) ∧ Real.cos (997/2048) ≤ (1104783333/1250000000)) ∧ ((935629037/2000000000) ≤ Real.sin (997/2048) ∧ Real.sin (997/2048) ≤ (2339072593/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (129/256) 129 256 (3382381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3424637/16777216) :=
  rpow_hi 24 (by norm_num) (1/2) 128 256 (3424637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((2452619541/5000000000) ≤ Real.cos (2167/2048) ∧ Real.cos (2167/2048) ≤ (4905239083/10000000000)) ∧ ((8714277339/10000000000) ≤ Real.sin (2167/2048) ∧ Real.sin (2167/2048) ≤ (435713867/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (129/256) 129 256 (1656757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1677723/8388608) :=
  rpow_hi 25 (by norm_num) (1/2) 128 256 (1677723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-180647011/5000000000) ≤ Real.cos (3291/2048) ∧ Real.cos (3291/2048) ≤ (-361294021/10000000000)) ∧ ((12491839/12500000) ≤ Real.sin (3291/2048) ∧ Real.sin (3291/2048) ≤ (9993471201/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (129/256) 129 256 (1624335/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3290285/16777216) :=
  rpow_hi 26 (by norm_num) (1/2) 128 256 (3290285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-334090633/625000000) ≤ Real.cos (1093/512) ∧ Real.cos (1093/512) ≤ (-5345450127/10000000000)) ∧ ((8451400057/10000000000) ≤ Real.sin (1093/512) ∧ Real.sin (1093/512) ≤ (4225700029/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (129/256) 129 256 (199217/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((27:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 27 (by norm_num) (1/2) 128 256 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-8787546699/10000000000) ≤ Real.cos (5415/2048) ∧ Real.cos (5415/2048) ≤ (-4393773349/5000000000)) ∧ ((1193184369/2500000000) ≤ Real.sin (5415/2048) ∧ Real.sin (5415/2048) ≤ (4772737477/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (129/256) 129 256 (3129591/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((28:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1585299/8388608) :=
  rpow_hi 28 (by norm_num) (1/2) 128 256 (1585299/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-124997087/125000000) ≤ Real.cos (1605/512) ∧ Real.cos (1605/512) ≤ (-9999766959/10000000000)) ∧ ((13653951/2000000000) ≤ Real.sin (1605/512) ∧ Real.sin (1605/512) ≤ (17067439/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (129/256) 129 256 (1537369/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((29:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3115453/16777216) :=
  rpow_hi 29 (by norm_num) (1/2) 128 256 (3115453/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-22314261/25000000) ≤ Real.cos (231/64) ∧ Real.cos (231/64) ≤ (-8925704399/10000000000)) ∧ ((-2254539919/5000000000) ≤ Real.sin (231/64) ∧ Real.sin (231/64) ≤ (-4509079837/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (129/256) 129 256 (3022657/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((30:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3063089/16777216) :=
  rpow_hi 30 (by norm_num) (1/2) 128 256 (3063089/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-4816857581/5000000000) ≤ Real.cos (3495/1024) ∧ Real.cos (3495/1024) ≤ (-9633715161/10000000000)) ∧ ((-335212903/1250000000) ≤ Real.sin (3495/1024) ∧ Real.sin (3495/1024) ≤ (-2681703223/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 130 256 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((2:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1478901/2097152) :=
  rpow_hi 2 (by norm_num) (129/256) 129 256 (1478901/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-9428097311/10000000000) ≤ Real.cos (2869/1024) ∧ Real.cos (2869/1024) ≤ (-942809731/1000000000)) ∧ ((416664229/1250000000) ≤ Real.sin (2869/1024) ∧ Real.sin (2869/1024) ≤ (3333313833/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 130 256 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((3:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (9644853/16777216) :=
  rpow_hi 3 (by norm_num) (129/256) 129 256 (9644853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((8564307457/10000000000) ≤ Real.cos (1111/2048) ∧ Real.cos (1111/2048) ≤ (4282153729/5000000000)) ∧ ((5162619273/10000000000) ≤ Real.sin (1111/2048) ∧ Real.sin (1111/2048) ≤ (2581309637/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 130 256 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((4:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (8343307/16777216) :=
  rpow_hi 4 (by norm_num) (129/256) 129 256 (8343307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-2166473291/2500000000) ≤ Real.cos (469/128) ∧ Real.cos (469/128) ≤ (-8665893163/10000000000)) ∧ ((-4990220003/10000000000) ≤ Real.sin (469/128) ∧ Real.sin (469/128) ≤ (-2495110001/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 130 256 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((5:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (7455979/16777216) :=
  rpow_hi 5 (by norm_num) (129/256) 129 256 (7455979/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((9976321617/10000000000) ≤ Real.cos (12727/2048) ∧ Real.cos (12727/2048) ≤ (4988160809/5000000000)) ∧ ((-687755039/10000000000) ≤ Real.sin (12727/2048) ∧ Real.sin (12727/2048) ≤ (-343877519/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 130 256 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((6:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (6801501/16777216) :=
  rpow_hi 6 (by norm_num) (129/256) 129 256 (6801501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-2469659591/5000000000) ≤ Real.cos (4275/2048) ∧ Real.cos (4275/2048) ≤ (-4939319181/10000000000)) ∧ ((8695005809/10000000000) ≤ Real.sin (4275/2048) ∧ Real.sin (4275/2048) ≤ (869500581/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 130 256 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((7:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (786647/2097152) :=
  rpow_hi 7 (by norm_num) (129/256) 129 256 (786647/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-6866148587/10000000000) ≤ Real.cos (8101/2048) ∧ Real.cos (8101/2048) ≤ (-3433074293/5000000000)) ∧ ((-7270213449/10000000000) ≤ Real.sin (8101/2048) ∧ Real.sin (8101/2048) ≤ (-908776681/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 130 256 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((8:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2941829/8388608) :=
  rpow_hi 8 (by norm_num) (129/256) 129 256 (2941829/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((7774733827/10000000000) ≤ Real.cos (11475/2048) ∧ Real.cos (11475/2048) ≤ (1943683457/2500000000)) ∧ ((-6289158443/10000000000) ≤ Real.sin (11475/2048) ∧ Real.sin (11475/2048) ≤ (-3144579221/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 130 256 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((9:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2772307/8388608) :=
  rpow_hi 9 (by norm_num) (129/256) 129 256 (2772307/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((3505186397/5000000000) ≤ Real.cos (813/1024) ∧ Real.cos (813/1024) ≤ (1402074559/2000000000)) ∧ ((891405783/1250000000) ≤ Real.sin (813/1024) ∧ Real.sin (813/1024) ≤ (1426249253/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 130 256 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((10:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5257919/16777216) :=
  rpow_hi 10 (by norm_num) (129/256) 129 256 (5257919/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((-1319815277/2500000000) ≤ Real.cos (1089/512) ∧ Real.cos (1089/512) ≤ (-5279261107/10000000000)) ∧ ((4246451523/5000000000) ≤ Real.sin (1089/512) ∧ Real.sin (1089/512) ≤ (8492903047/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 130 256 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((11:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5011363/16777216) :=
  rpow_hi 11 (by norm_num) (129/256) 129 256 (5011363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((-1959075087/2000000000) ≤ Real.cos (6849/2048) ∧ Real.cos (6849/2048) ≤ (-4897687717/5000000000)) ∧ ((-1006307619/5000000000) ≤ Real.sin (6849/2048) ∧ Real.sin (6849/2048) ≤ (-2012615237/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 130 256 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((12:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (149887/524288) :=
  rpow_hi 12 (by norm_num) (129/256) 129 256 (149887/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-2459714363/10000000000) ≤ Real.cos (4571/1024) ∧ Real.cos (4571/1024) ≤ (-1229857181/5000000000)) ∧ ((-9692770773/10000000000) ≤ Real.sin (4571/1024) ∧ Real.sin (4571/1024) ≤ (-2423192693/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 130 256 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((13:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (575847/2097152) :=
  rpow_hi 13 (by norm_num) (129/256) 129 256 (575847/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((7090141919/10000000000) ≤ Real.cos (11265/2048) ∧ Real.cos (11265/2048) ≤ (44313387/62500000)) ∧ ((-3525971057/5000000000) ≤ Real.sin (11265/2048) ∧ Real.sin (11265/2048) ≤ (-7051942113/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 130 256 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((14:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1109479/4194304) :=
  rpow_hi 14 (by norm_num) (129/256) 129 256 (1109479/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((9834603263/10000000000) ≤ Real.cos (373/2048) ∧ Real.cos (373/2048) ≤ (38416419/39062500)) ∧ ((1811236771/10000000000) ≤ Real.sin (373/2048) ∧ Real.sin (373/2048) ≤ (452809193/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 130 256 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((15:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (4286279/16777216) :=
  rpow_hi 15 (by norm_num) (129/256) 129 256 (4286279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((2334736223/5000000000) ≤ Real.cos (1111/1024) ∧ Real.cos (1111/1024) ≤ (4669472447/10000000000)) ∧ ((8842851749/10000000000) ≤ Real.sin (1111/1024) ∧ Real.sin (1111/1024) ≤ (35371407/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 130 256 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((16:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2074563/8388608) :=
  rpow_hi 16 (by norm_num) (129/256) 129 256 (2074563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((-886086027/2500000000) ≤ Real.cos (3959/2048) ∧ Real.cos (3959/2048) ≤ (-3544344107/10000000000)) ∧ ((467540439/500000000) ≤ Real.sin (3959/2048) ∧ Real.sin (3959/2048) ≤ (9350808781/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (65/128) 130 256 (3979993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((17:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2012145/8388608) :=
  rpow_hi 17 (by norm_num) (129/256) 129 256 (2012145/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((-2294112989/2500000000) ≤ Real.cos (5597/2048) ∧ Real.cos (5597/2048) ≤ (-1835290391/2000000000)) ∧ ((993501683/2500000000) ≤ Real.sin (5597/2048) ∧ Real.sin (5597/2048) ≤ (3974006733/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (65/128) 130 256 (3866131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((18:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1955017/8388608) :=
  rpow_hi 18 (by norm_num) (129/256) 129 256 (1955017/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((-2350426909/2500000000) ≤ Real.cos (3573/1024) ∧ Real.cos (3573/1024) ≤ (-1880341527/2000000000)) ∧ ((-212939743/625000000) ≤ Real.sin (3573/1024) ∧ Real.sin (3573/1024) ≤ (-3407035887/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (65/128) 130 256 (1880713/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((19:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (237809/1048576) :=
  rpow_hi 19 (by norm_num) (129/256) 129 256 (237809/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((-4845476749/10000000000) ≤ Real.cos (8615/2048) ∧ Real.cos (8615/2048) ≤ (-1211369187/2500000000)) ∧ ((-4373824273/5000000000) ≤ Real.sin (8615/2048) ∧ Real.sin (8615/2048) ≤ (-1749529709/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (65/128) 130 256 (916179/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((20:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1853929/8388608) :=
  rpow_hi 20 (by norm_num) (129/256) 129 256 (1853929/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((879259937/5000000000) ≤ Real.cos (10013/2048) ∧ Real.cos (10013/2048) ≤ (14068159/80000000)) ∧ ((-1230520773/1250000000) ≤ Real.sin (10013/2048) ∧ Real.sin (10013/2048) ≤ (-9844166183/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (65/128) 130 256 (3575033/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((21:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3617809/16777216) :=
  rpow_hi 21 (by norm_num) (129/256) 129 256 (3617809/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((1840858581/2500000000) ≤ Real.cos (5673/1024) ∧ Real.cos (5673/1024) ≤ (294537373/400000000)) ∧ ((-6766079733/10000000000) ≤ Real.sin (5673/1024) ∧ Real.sin (5673/1024) ≤ (-1691519933/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (65/128) 130 256 (3491569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((22:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (883497/4194304) :=
  rpow_hi 22 (by norm_num) (129/256) 129 256 (883497/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((9926201659/10000000000) ≤ Real.cos (12619/2048) ∧ Real.cos (12619/2048) ≤ (496310083/500000000)) ∧ ((-1212650249/10000000000) ≤ Real.sin (12619/2048) ∧ Real.sin (12619/2048) ≤ (-151581281/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp151 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (65/128) 130 256 (853409/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((23:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (863927/4194304) :=
  rpow_hi 23 (by norm_num) (129/256) 129 256 (863927/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt153 : ((8899171577/10000000000) ≤ Real.cos (485/1024) ∧ Real.cos (485/1024) ≤ (4449585789/5000000000)) ∧ ((2280610951/5000000000) ≤ Real.sin (485/1024) ∧ Real.sin (485/1024) ≤ (4561221903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp154 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (65/128) 130 256 (3340651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((24:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1691193/8388608) :=
  rpow_hi 24 (by norm_num) (129/256) 129 256 (1691193/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt156 : ((501969497/1000000000) ≤ Real.cos (535/512) ∧ Real.cos (535/512) ≤ (5019694971/10000000000)) ∧ ((4324426621/5000000000) ≤ Real.sin (535/512) ∧ Real.sin (535/512) ≤ (8648853243/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp157 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (65/128) 130 256 (204507/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((25:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3313519/16777216) :=
  rpow_hi 25 (by norm_num) (129/256) 129 256 (3313519/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt159 : ((-14039689/625000000) ≤ Real.cos (3263/2048) ∧ Real.cos (3263/2048) ≤ (-224635023/10000000000)) ∧ ((2499369159/2500000000) ≤ Real.sin (3263/2048) ∧ Real.sin (3263/2048) ≤ (9997476637/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp160 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (65/128) 130 256 (3207587/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((26:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3248675/16777216) :=
  rpow_hi 26 (by norm_num) (129/256) 129 256 (3248675/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt162 : ((-5233568999/10000000000) ≤ Real.cos (4345/2048) ∧ Real.cos (4345/2048) ≤ (-2616784499/5000000000)) ∧ ((2130283953/2500000000) ≤ Real.sin (4345/2048) ∧ Real.sin (4345/2048) ≤ (8521135813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp163 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 27 (by norm_num) (65/128) 130 256 (3146699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((27:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3187477/16777216) :=
  rpow_hi 27 (by norm_num) (129/256) 129 256 (3187477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt165 : ((-872147519/1000000000) ≤ Real.cos (5387/2048) ∧ Real.cos (5387/2048) ≤ (-8721475189/10000000000)) ∧ ((30577687/62500000) ≤ Real.sin (5387/2048) ∧ Real.sin (5387/2048) ≤ (4892429921/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp166 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 28 (by norm_num) (65/128) 130 256 (3089119/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((28:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (782399/4194304) :=
  rpow_hi 28 (by norm_num) (129/256) 129 256 (782399/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt168 : ((-9997899049/10000000000) ≤ Real.cos (799/256) ∧ Real.cos (799/256) ≤ (-1249737381/1250000000)) ∧ ((204974679/10000000000) ≤ Real.sin (799/256) ∧ Real.sin (799/256) ≤ (5124367/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp169 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 29 (by norm_num) (65/128) 130 256 (3034559/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((29:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3074743/16777216) :=
  rpow_hi 29 (by norm_num) (129/256) 129 256 (3074743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt171 : ((-8988656709/10000000000) ≤ Real.cos (7363/2048) ∧ Real.cos (7363/2048) ≤ (-2247164177/2500000000)) ∧ ((-2191121321/5000000000) ≤ Real.sin (7363/2048) ∧ Real.sin (7363/2048) ≤ (-4382242641/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp172 : (745691/4194304) ≤ (((30:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 30 (by norm_num) (65/128) 130 256 (745691/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((30:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1511331/8388608) :=
  rpow_hi 30 (by norm_num) (129/256) 129 256 (1511331/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt174 : ((-6120719807/10000000000) ≤ Real.cos (4151/1024) ∧ Real.cos (4151/1024) ≤ (-3060359903/5000000000)) ∧ ((-988502569/1250000000) ≤ Real.sin (4151/1024) ∧ Real.sin (4151/1024) ≤ (-7908020551/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp175 : (2933509/16777216) ≤ (((31:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 31 (by norm_num) (65/128) 130 256 (2933509/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((31:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2973129/16777216) :=
  rpow_hi 31 (by norm_num) (129/256) 129 256 (2973129/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt177 : ((-2127046347/10000000000) ≤ Real.cos (2303/512) ∧ Real.cos (2303/512) ≤ (-1063523173/5000000000)) ∧ ((-9771165429/10000000000) ≤ Real.sin (2303/512) ∧ Real.sin (2303/512) ≤ (-2442791357/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp178 : (2886593/16777216) ≤ (((32:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 32 (by norm_num) (65/128) 130 256 (2886593/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((32:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1462971/8388608) :=
  rpow_hi 32 (by norm_num) (129/256) 129 256 (1462971/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt180 : ((268298453/1250000000) ≤ Real.cos (5047/1024) ∧ Real.cos (5047/1024) ≤ (17171101/80000000)) ∧ ((-1953387009/2000000000) ≤ Real.sin (5047/1024) ∧ Real.sin (5047/1024) ≤ (-2441733761/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp181 : (2841837/16777216) ≤ (((33:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 33 (by norm_num) (65/128) 130 256 (2841837/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((33:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2880923/16777216) :=
  rpow_hi 33 (by norm_num) (129/256) 129 256 (2880923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt183 : ((5922129561/10000000000) ≤ Real.cos (10949/2048) ∧ Real.cos (10949/2048) ≤ (2961064781/5000000000)) ∧ ((-8057814931/10000000000) ≤ Real.sin (10949/2048) ∧ Real.sin (10949/2048) ≤ (-805781493/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp184 : (349885/2097152) ≤ (((34:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 34 (by norm_num) (65/128) 130 256 (349885/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((34:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2837909/16777216) :=
  rpow_hi 34 (by norm_num) (129/256) 129 256 (2837909/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt186 : ((8619360423/10000000000) ≤ Real.cos (11779/2048) ∧ Real.cos (11779/2048) ≤ (1077420053/1250000000)) ∧ ((-5070170203/10000000000) ≤ Real.sin (11779/2048) ∧ Real.sin (11779/2048) ≤ (-2535085101/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp187 : (2758179/16777216) ≤ (((35:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 35 (by norm_num) (65/128) 130 256 (2758179/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((35:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2796757/16777216) :=
  rpow_hi 35 (by norm_num) (129/256) 129 256 (2796757/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt189 : ((9905374149/10000000000) ≤ Real.cos (6293/1024) ∧ Real.cos (6293/1024) ≤ (198107483/200000000)) ∧ ((-274485917/2000000000) ≤ Real.sin (6293/1024) ∧ Real.sin (6293/1024) ≤ (-85776849/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp190 : (2719003/16777216) ≤ (((36:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 36 (by norm_num) (65/128) 130 256 (2719003/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((36:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (344667/2097152) :=
  rpow_hi 36 (by norm_num) (129/256) 129 256 (344667/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt192 : ((2424975717/2500000000) ≤ Real.cos (503/2048) ∧ Real.cos (503/2048) ≤ (9699902869/10000000000)) ∧ ((2431436681/10000000000) ≤ Real.sin (503/2048) ∧ Real.sin (503/2048) ≤ (1215718341/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp193 : (1340717/8388608) ≤ (((37:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 37 (by norm_num) (65/128) 130 256 (1340717/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((37:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2719529/16777216) :=
  rpow_hi 37 (by norm_num) (129/256) 129 256 (2719529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt195 : ((814660753/1000000000) ≤ Real.cos (1267/2048) ∧ Real.cos (1267/2048) ≤ (8146607531/10000000000)) ∧ ((45307641/78125000) ≤ Real.sin (1267/2048) ∧ Real.sin (1267/2048) ≤ (5799378049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp196 : (2645365/16777216) ≤ (((38:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 38 (by norm_num) (65/128) 130 256 (2645365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (((38:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2683227/16777216) :=
  rpow_hi 38 (by norm_num) (129/256) 129 256 (2683227/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt198 : ((5554156619/10000000000) ≤ Real.cos (2011/2048) ∧ Real.cos (2011/2048) ≤ (277707831/500000000)) ∧ ((4157864363/5000000000) ≤ Real.sin (2011/2048) ∧ Real.sin (2011/2048) ≤ (8315728727/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp199 : (652675/4194304) ≤ (((39:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 39 (by norm_num) (65/128) 130 256 (652675/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (((39:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2648335/16777216) :=
  rpow_hi 39 (by norm_num) (129/256) 129 256 (2648335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt201 : ((-1203722069/1250000000) ≤ Real.cos (6993/2048) ∧ Real.cos (6993/2048) ≤ (-9629776551/10000000000)) ∧ ((-2695812229/10000000000) ≤ Real.sin (6993/2048) ∧ Real.sin (6993/2048) ≤ (-673953057/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt202 : ((-4718103589/5000000000) ≤ Real.cos (5743/2048) ∧ Real.cos (5743/2048) ≤ (-9436207177/10000000000)) ∧ ((662057221/2000000000) ≤ Real.sin (5743/2048) ∧ Real.sin (5743/2048) ≤ (1655143053/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt203 : ((4273305897/5000000000) ≤ Real.cos (559/1024) ∧ Real.cos (559/1024) ≤ (1709322359/2000000000)) ∧ ((1038372319/2000000000) ≤ Real.sin (559/1024) ∧ Real.sin (559/1024) ≤ (1297965399/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt204 : ((-2161583513/2500000000) ≤ Real.cos (939/256) ∧ Real.cos (939/256) ≤ (-8646334051/10000000000)) ∧ ((-502403299/1000000000) ≤ Real.sin (939/256) ∧ Real.sin (939/256) ≤ (-5024032989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt205 : ((9979247637/10000000000) ≤ Real.cos (199/32) ∧ Real.cos (199/32) ≤ (4989623819/5000000000)) ∧ ((-321953641/5000000000) ≤ Real.sin (199/32) ∧ Real.sin (199/32) ≤ (-643907281/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt206 : ((-996343243/2000000000) ≤ Real.cos (4285/2048) ∧ Real.cos (4285/2048) ≤ (-2490858107/5000000000)) ∧ ((8670784483/10000000000) ≤ Real.sin (4285/2048) ∧ Real.sin (4285/2048) ≤ (2167696121/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt207 : ((-1707641947/2500000000) ≤ Real.cos (8111/2048) ∧ Real.cos (8111/2048) ≤ (-6830567787/10000000000)) ∧ ((-1460730553/2000000000) ≤ Real.sin (8111/2048) ∧ Real.sin (8111/2048) ≤ (-1825913191/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt208 : ((7808401179/10000000000) ≤ Real.cos (5743/1024) ∧ Real.cos (5743/1024) ≤ (390420059/500000000)) ∧ ((-6247309103/10000000000) ≤ Real.sin (5743/1024) ∧ Real.sin (5743/1024) ≤ (-3123654551/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt209 : ((3485984633/5000000000) ≤ Real.cos (1637/2048) ∧ Real.cos (1637/2048) ≤ (6971969267/10000000000)) ∧ ((7168796589/10000000000) ≤ Real.sin (1637/2048) ∧ Real.sin (1637/2048) ≤ (716879659/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt210 : ((-2664466651/5000000000) ≤ Real.cos (273/128) ∧ Real.cos (273/128) ≤ (-5328933301/10000000000)) ∧ ((8461824263/10000000000) ≤ Real.sin (273/128) ∧ Real.sin (273/128) ≤ (1057728033/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt211 : ((-9783414687/10000000000) ≤ Real.cos (6861/2048) ∧ Real.cos (6861/2048) ≤ (-4891707343/5000000000)) ∧ ((-2069975139/10000000000) ≤ Real.sin (6861/2048) ∧ Real.sin (6861/2048) ≤ (-1034987569/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt212 : ((-479627769/2000000000) ≤ Real.cos (9155/2048) ∧ Real.cos (9155/2048) ≤ (-599534711/2500000000)) ∧ ((-606761801/625000000) ≤ Real.sin (9155/2048) ∧ Real.sin (9155/2048) ≤ (-1941637763/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt213 : ((3567381041/5000000000) ≤ Real.cos (5639/1024) ∧ Real.cos (5639/1024) ≤ (7134762083/10000000000)) ∧ ((-3503397281/5000000000) ≤ Real.sin (5639/1024) ∧ Real.sin (5639/1024) ≤ (-7006794561/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt214 : ((4910996037/5000000000) ≤ Real.cos (387/2048) ∧ Real.cos (387/2048) ≤ (392879683/400000000)) ∧ ((1878422661/10000000000) ≤ Real.sin (387/2048) ∧ Real.sin (387/2048) ≤ (939211331/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt215 : ((4608914633/10000000000) ≤ Real.cos (559/512) ∧ Real.cos (559/512) ≤ (2304457317/5000000000)) ∧ ((887456511/1000000000) ≤ Real.sin (559/512) ∧ Real.sin (559/512) ≤ (8874565111/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt216 : ((-3612735799/10000000000) ≤ Real.cos (1987/1024) ∧ Real.cos (1987/1024) ≤ (-1806367899/5000000000)) ∧ ((9324598653/10000000000) ≤ Real.sin (1987/1024) ∧ Real.sin (1987/1024) ≤ (4662299327/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt217 : ((-9203403399/10000000000) ≤ Real.cos (5611/2048) ∧ Real.cos (5611/2048) ≤ (-4601701699/5000000000)) ∧ ((977796179/2500000000) ≤ Real.sin (5611/2048) ∧ Real.sin (5611/2048) ≤ (3911184717/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt218 : ((-937650181/1000000000) ≤ Real.cos (7161/2048) ∧ Real.cos (7161/2048) ≤ (-9376501809/10000000000)) ∧ ((-3475804053/10000000000) ≤ Real.sin (7161/2048) ∧ Real.sin (7161/2048) ≤ (-868951013/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt219 : ((-956255533/2000000000) ≤ Real.cos (4315/1024) ∧ Real.cos (4315/1024) ≤ (-149414927/312500000)) ∧ ((-8782902931/10000000000) ≤ Real.sin (4315/1024) ∧ Real.sin (4315/1024) ≤ (-878290293/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt220 : ((1830572889/10000000000) ≤ Real.cos (2507/512) ∧ Real.cos (2507/512) ≤ (183057289/1000000000)) ∧ ((-393240899/400000000) ≤ Real.sin (2507/512) ∧ Real.sin (2507/512) ≤ (-4915511237/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt221 : ((7412792627/10000000000) ≤ Real.cos (11361/2048) ∧ Real.cos (11361/2048) ≤ (1853198157/2500000000)) ∧ ((-1677991833/2500000000) ≤ Real.sin (11361/2048) ∧ Real.sin (11361/2048) ≤ (-6711967331/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt222 : ((993537247/1000000000) ≤ Real.cos (12635/2048) ∧ Real.cos (12635/2048) ≤ (9935372471/10000000000)) ∧ ((-56753279/500000000) ≤ Real.sin (12635/2048) ∧ Real.sin (12635/2048) ≤ (-1135065579/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt223 : ((8863265813/10000000000) ≤ Real.cos (493/1024) ∧ Real.cos (493/1024) ≤ (4431632907/5000000000)) ∧ ((578825847/1250000000) ≤ Real.sin (493/1024) ∧ Real.sin (493/1024) ≤ (4630606777/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt224 : ((4951973303/10000000000) ≤ Real.cos (539/512) ∧ Real.cos (539/512) ≤ (618996663/1250000000)) ∧ ((8687805269/10000000000) ≤ Real.sin (539/512) ∧ Real.sin (539/512) ≤ (868780527/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt225 : ((-153806599/5000000000) ≤ Real.cos (205/128) ∧ Real.cos (205/128) ≤ (-307613197/10000000000)) ∧ ((4997633793/5000000000) ≤ Real.sin (205/128) ∧ Real.sin (205/128) ≤ (9995267587/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt226 : ((-264998999/500000000) ≤ Real.cos (4361/2048) ∧ Real.cos (4361/2048) ≤ (-5299979979/10000000000)) ∧ ((8479988927/10000000000) ≤ Real.sin (4361/2048) ∧ Real.sin (4361/2048) ≤ (132499827/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt227 : ((-8759430753/10000000000) ≤ Real.cos (5403/2048) ∧ Real.cos (5403/2048) ≤ (-273732211/312500000)) ∧ ((301509049/625000000) ≤ Real.sin (5403/2048) ∧ Real.sin (5403/2048) ≤ (964828957/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt228 : ((-9999256039/10000000000) ≤ Real.cos (6409/2048) ∧ Real.cos (6409/2048) ≤ (-4999628019/5000000000)) ∧ ((60989099/5000000000) ≤ Real.sin (6409/2048) ∧ Real.sin (6409/2048) ≤ (121978199/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt229 : ((-9623166287/10000000000) ≤ Real.cos (3499/1024) ∧ Real.cos (3499/1024) ≤ (-4811583143/5000000000)) ∧ ((-42489287/156250000) ≤ Real.sin (3499/1024) ∧ Real.sin (3499/1024) ≤ (-2719314367/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt230 : ((-4724532979/5000000000) ≤ Real.cos (5751/2048) ∧ Real.cos (5751/2048) ≤ (-9449065957/10000000000)) ∧ ((3273400759/10000000000) ≤ Real.sin (5751/2048) ∧ Real.sin (5751/2048) ≤ (81835019/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt231 : ((68169273/80000000) ≤ Real.cos (141/256) ∧ Real.cos (141/256) ≤ (4260579563/5000000000)) ∧ ((5233531041/10000000000) ≤ Real.sin (141/256) ∧ Real.sin (141/256) ≤ (2616765521/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt232 : ((-538701557/625000000) ≤ Real.cos (7523/2048) ∧ Real.cos (7523/2048) ≤ (-8619224911/10000000000)) ∧ ((-5070400569/10000000000) ≤ Real.sin (7523/2048) ∧ Real.sin (7523/2048) ≤ (-633800071/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt233 : ((1996569841/2000000000) ≤ Real.cos (3187/512) ∧ Real.cos (3187/512) ≤ (4991424603/5000000000)) ∧ ((-585424409/10000000000) ≤ Real.sin (3187/512) ∧ Real.sin (3187/512) ≤ (-73178051/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt234 : ((-5036654641/10000000000) ≤ Real.cos (2149/1024) ∧ Real.cos (2149/1024) ≤ (-62958183/125000000)) ∧ ((8638987789/10000000000) ≤ Real.sin (2149/1024) ∧ Real.sin (2149/1024) ≤ (863898779/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt235 : ((-6780481267/10000000000) ≤ Real.cos (8125/2048) ∧ Real.cos (8125/2048) ≤ (-3390240633/5000000000)) ∧ ((-3675087543/5000000000) ≤ Real.sin (8125/2048) ∧ Real.sin (8125/2048) ≤ (-1470035017/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt236 : ((981743499/1250000000) ≤ Real.cos (11501/2048) ∧ Real.cos (11501/2048) ≤ (7853947993/10000000000)) ∧ ((-618995161/1000000000) ≤ Real.sin (11501/2048) ∧ Real.sin (11501/2048) ≤ (-6189951609/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt237 : ((3457875423/5000000000) ≤ Real.cos (1653/2048) ∧ Real.cos (1653/2048) ≤ (6915750847/10000000000)) ∧ ((1805761443/2500000000) ≤ Real.sin (1653/2048) ∧ Real.sin (1653/2048) ≤ (7223045773/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt238 : ((-5394878007/10000000000) ≤ Real.cos (137/64) ∧ Real.cos (137/64) ≤ (-2697439003/5000000000)) ∧ ((4209967081/5000000000) ≤ Real.sin (137/64) ∧ Real.sin (137/64) ≤ (8419934163/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt239 : ((-4882947711/5000000000) ≤ Real.cos (3439/1024) ∧ Real.cos (3439/1024) ≤ (-9765895421/10000000000)) ∧ ((-1075556439/5000000000) ≤ Real.sin (3439/1024) ∧ Real.sin (3439/1024) ≤ (-2151112877/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt240 : ((-5793679/25000000) ≤ Real.cos (2293/512) ∧ Real.cos (2293/512) ≤ (-2317471599/10000000000)) ∧ ((-4863880277/5000000000) ≤ Real.sin (2293/512) ∧ Real.sin (2293/512) ≤ (-9727760553/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt241 : ((57568551/80000000) ≤ Real.cos (353/64) ∧ Real.cos (353/64) ≤ (1799017219/2500000000)) ∧ ((-867977109/1250000000) ≤ Real.sin (353/64) ∧ Real.sin (353/64) ≤ (-6943816871/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt242 : ((1225637919/1250000000) ≤ Real.cos (405/2048) ∧ Real.cos (405/2048) ≤ (9805103353/10000000000)) ∧ ((19646751/100000000) ≤ Real.sin (405/2048) ∧ Real.sin (405/2048) ≤ (1964675101/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt243 : ((2263192541/5000000000) ≤ Real.cos (2255/2048) ∧ Real.cos (2255/2048) ≤ (4526385083/10000000000)) ∧ ((557308817/625000000) ≤ Real.sin (2255/2048) ∧ Real.sin (2255/2048) ≤ (8916941073/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt244 : ((-1849543297/5000000000) ≤ Real.cos (3993/2048) ∧ Real.cos (3993/2048) ≤ (-3699086593/10000000000)) ∧ ((1858136253/2000000000) ≤ Real.sin (3993/2048) ∧ Real.sin (3993/2048) ≤ (4645340633/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt245 : ((-4620579553/5000000000) ≤ Real.cos (5631/2048) ∧ Real.cos (5631/2048) ≤ (-1848231821/2000000000)) ∧ ((191056133/500000000) ≤ Real.sin (5631/2048) ∧ Real.sin (5631/2048) ≤ (3821122661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt246 : ((-9343852533/10000000000) ≤ Real.cos (1795/512) ∧ Real.cos (1795/512) ≤ (-2335963133/2500000000)) ∧ ((-3562642257/10000000000) ≤ Real.sin (1795/512) ∧ Real.sin (1795/512) ≤ (-222665141/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt247 : ((-939056101/2000000000) ≤ Real.cos (4325/1024) ∧ Real.cos (4325/1024) ≤ (-586910063/1250000000)) ∧ ((-2207293889/2500000000) ≤ Real.sin (4325/1024) ∧ Real.sin (4325/1024) ≤ (-1765835111/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt248 : ((1931281271/10000000000) ≤ Real.cos (10049/2048) ∧ Real.cos (10049/2048) ≤ (241410159/1250000000)) ∧ ((-306616733/312500000) ≤ Real.sin (10049/2048) ∧ Real.sin (10049/2048) ≤ (-1962347091/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt249 : ((935153201/1250000000) ≤ Real.cos (5691/1024) ∧ Real.cos (5691/1024) ≤ (7481225609/10000000000)) ∧ ((-6635605729/10000000000) ≤ Real.sin (5691/1024) ∧ Real.sin (5691/1024) ≤ (-207362679/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt250 : ((9946488811/10000000000) ≤ Real.cos (791/128) ∧ Real.cos (791/128) ≤ (2486622203/2500000000)) ∧ ((-258282829/2500000000) ≤ Real.sin (791/128) ∧ Real.sin (791/128) ≤ (-206626263/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt251 : ((4406506271/5000000000) ≤ Real.cos (63/128) ∧ Real.cos (63/128) ≤ (8813012543/10000000000)) ∧ ((4725548637/10000000000) ≤ Real.sin (63/128) ∧ Real.sin (63/128) ≤ (2362774319/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt252 : ((607295419/1250000000) ≤ Real.cos (1089/1024) ∧ Real.cos (1089/1024) ≤ (4858363353/10000000000)) ∧ ((4370249007/5000000000) ≤ Real.sin (1089/1024) ∧ Real.sin (1089/1024) ≤ (1748099603/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt253 : ((-51870553/1250000000) ≤ Real.cos (1651/1024) ∧ Real.cos (1651/1024) ≤ (-414964423/10000000000)) ∧ ((2497846629/2500000000) ≤ Real.sin (1651/1024) ∧ Real.sin (1651/1024) ≤ (9991386517/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt254 : ((-4406527321/5000000000) ≤ Real.cos (2713/1024) ∧ Real.cos (2713/1024) ≤ (-8813054641/10000000000)) ∧ ((2362735061/5000000000) ≤ Real.sin (2713/1024) ∧ Real.sin (2713/1024) ≤ (4725470123/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt255 : ((-9999995319/10000000000) ≤ Real.cos (201/64) ∧ Real.cos (201/64) ≤ (-4999997659/5000000000)) ∧ ((4838267/5000000000) ≤ Real.sin (201/64) ∧ Real.sin (201/64) ≤ (1935307/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt256 : ((-8901357079/10000000000) ≤ Real.cos (7403/2048) ∧ Real.cos (7403/2048) ≤ (-4450678539/5000000000)) ∧ ((-2278477681/5000000000) ≤ Real.sin (7403/2048) ∧ Real.sin (7403/2048) ≤ (-4556955361/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt257 : ((-4810253059/5000000000) ≤ Real.cos (875/256) ∧ Real.cos (875/256) ≤ (-9620506117/10000000000)) ∧ ((-2728710693/10000000000) ≤ Real.sin (875/256) ∧ Real.sin (875/256) ≤ (-682177673/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt258 : ((-9453850839/10000000000) ≤ Real.cos (2877/1024) ∧ Real.cos (2877/1024) ≤ (-4726925419/5000000000)) ∧ ((3259555847/10000000000) ≤ Real.sin (2877/1024) ∧ Real.sin (2877/1024) ≤ (407444481/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt259 : ((4255460569/5000000000) ≤ Real.cos (283/512) ∧ Real.cos (283/512) ≤ (8510921139/10000000000)) ∧ ((5250163937/10000000000) ≤ Real.sin (283/512) ∧ Real.sin (283/512) ≤ (2625081969/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt260 : ((-8606820329/10000000000) ≤ Real.cos (941/256) ∧ Real.cos (941/256) ≤ (-1075852541/1250000000)) ∧ ((-5091428467/10000000000) ≤ Real.sin (941/256) ∧ Real.sin (941/256) ≤ (-2545714233/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt261 : ((9984521471/10000000000) ≤ Real.cos (6377/1024) ∧ Real.cos (6377/1024) ≤ (39002037/39062500)) ∧ ((-55617531/1000000000) ≤ Real.sin (6377/1024) ∧ Real.sin (6377/1024) ≤ (-556175309/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt262 : ((-2533076477/5000000000) ≤ Real.cos (4305/2048) ∧ Real.cos (4305/2048) ≤ (-5066152953/10000000000)) ∧ ((1077715279/1250000000) ≤ Real.sin (4305/2048) ∧ Real.sin (4305/2048) ≤ (8621722233/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt263 : ((-6755319041/10000000000) ≤ Real.cos (2033/512) ∧ Real.cos (2033/512) ≤ (-5277593/7812500)) ∧ ((-368665379/500000000) ≤ Real.sin (2033/512) ∧ Real.sin (2033/512) ≤ (-7373307579/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt264 : ((1575011827/2000000000) ≤ Real.cos (2877/512) ∧ Real.cos (2877/512) ≤ (123047799/156250000)) ∧ ((-6163070957/10000000000) ≤ Real.sin (2877/512) ∧ Real.sin (2877/512) ≤ (-1540767739/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt265 : ((6891022353/10000000000) ≤ Real.cos (415/512) ∧ Real.cos (415/512) ≤ (3445511177/5000000000)) ∧ ((3623320677/5000000000) ≤ Real.sin (415/512) ∧ Real.sin (415/512) ≤ (1449328271/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt266 : ((-5427727131/10000000000) ≤ Real.cos (549/256) ∧ Real.cos (549/256) ≤ (-542772713/1000000000)) ∧ ((4199398117/5000000000) ≤ Real.sin (549/256) ∧ Real.sin (549/256) ≤ (1679759247/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt267 : ((-9757418151/10000000000) ≤ Real.cos (3443/1024) ∧ Real.cos (3443/1024) ≤ (-195148363/200000000)) ∧ ((-1094622199/5000000000) ≤ Real.sin (3443/1024) ∧ Real.sin (3443/1024) ≤ (-2189244397/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt268 : ((-568675103/2500000000) ≤ Real.cos (9181/2048) ∧ Real.cos (9181/2048) ≤ (-2274700411/10000000000)) ∧ ((-1217231349/1250000000) ≤ Real.sin (9181/2048) ∧ Real.sin (9181/2048) ≤ (-9737850791/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt269 : ((112914283/156250000) ≤ Real.cos (11305/2048) ∧ Real.cos (11305/2048) ≤ (7226514113/10000000000)) ∧ ((-276485063/400000000) ≤ Real.sin (11305/2048) ∧ Real.sin (11305/2048) ≤ (-3456063287/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt270 : ((2448848341/2500000000) ≤ Real.cos (415/2048) ∧ Real.cos (415/2048) ≤ (1959078673/2000000000)) ∧ ((2012527971/10000000000) ≤ Real.sin (415/2048) ∧ Real.sin (415/2048) ≤ (503131993/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt271 : ((179486229/400000000) ≤ Real.cos (283/256) ∧ Real.cos (283/256) ≤ (2243577863/5000000000)) ∧ ((8936746247/10000000000) ≤ Real.sin (283/256) ∧ Real.sin (283/256) ≤ (1117093281/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt272 : ((-3739878933/10000000000) ≤ Real.cos (2001/1024) ∧ Real.cos (2001/1024) ≤ (-934969733/2500000000)) ∧ ((1854867171/2000000000) ≤ Real.sin (2001/1024) ∧ Real.sin (2001/1024) ≤ (579645991/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt273 : ((-4629853347/5000000000) ≤ Real.cos (5641/2048) ∧ Real.cos (5641/2048) ≤ (-9259706693/10000000000)) ∧ ((3775954441/10000000000) ≤ Real.sin (5641/2048) ∧ Real.sin (5641/2048) ≤ (1887977221/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt274 : ((-9326345501/10000000000) ≤ Real.cos (3595/1024) ∧ Real.cos (3595/1024) ≤ (-18652691/20000000)) ∧ ((-721644777/2000000000) ≤ Real.sin (3595/1024) ∧ Real.sin (3595/1024) ≤ (-902055971/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt275 : ((-4647790677/10000000000) ≤ Real.cos (8661/2048) ∧ Real.cos (8661/2048) ≤ (-1161947669/2500000000)) ∧ ((-1106783359/1250000000) ≤ Real.sin (8661/2048) ∧ Real.sin (8661/2048) ≤ (-8854266871/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt276 : ((989583461/5000000000) ≤ Real.cos (10059/2048) ∧ Real.cos (10059/2048) ≤ (1979166923/10000000000)) ∧ ((-1960437689/2000000000) ≤ Real.sin (10059/2048) ∧ Real.sin (10059/2048) ≤ (-2450547111/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt277 : ((3758378993/5000000000) ≤ Real.cos (11393/2048) ∧ Real.cos (11393/2048) ≤ (7516757987/10000000000)) ∧ ((-1648831961/2500000000) ≤ Real.sin (11393/2048) ∧ Real.sin (11393/2048) ≤ (-6595327843/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt278 : ((9951894359/10000000000) ≤ Real.cos (12667/2048) ∧ Real.cos (12667/2048) ≤ (248797359/250000000)) ∧ ((-979693147/10000000000) ≤ Real.sin (12667/2048) ∧ Real.sin (12667/2048) ≤ (-489846573/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt279 : ((4393752089/5000000000) ≤ Real.cos (1019/2048) ∧ Real.cos (1019/2048) ≤ (8787504179/10000000000)) ∧ ((4772815763/10000000000) ≤ Real.sin (1019/2048) ∧ Real.sin (1019/2048) ≤ (1193203941/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt280 : ((962269493/2000000000) ≤ Real.cos (2189/2048) ∧ Real.cos (2189/2048) ≤ (2405673733/5000000000)) ∧ ((4383233269/5000000000) ≤ Real.sin (2189/2048) ∧ Real.sin (2189/2048) ≤ (8766466539/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt281 : ((-234311427/5000000000) ≤ Real.cos (3313/2048) ∧ Real.cos (3313/2048) ≤ (-468622853/10000000000)) ∧ ((2497253399/2500000000) ≤ Real.sin (3313/2048) ∧ Real.sin (3313/2048) ≤ (9989013597/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt282 : ((-1360006057/2500000000) ≤ Real.cos (4395/2048) ∧ Real.cos (4395/2048) ≤ (-5440024227/10000000000)) ∧ ((4195418227/5000000000) ≤ Real.sin (4395/2048) ∧ Real.sin (4395/2048) ≤ (1678167291/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt283 : ((-8838308341/10000000000) ≤ Real.cos (5437/2048) ∧ Real.cos (5437/2048) ≤ (-441915417/500000000)) ∧ ((2339033223/5000000000) ≤ Real.sin (5437/2048) ∧ Real.sin (5437/2048) ≤ (4678066447/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt284 : ((-9999903049/10000000000) ≤ Real.cos (6443/2048) ∧ Real.cos (6443/2048) ≤ (-1249987881/1250000000)) ∧ ((-2201713/500000000) ≤ Real.sin (6443/2048) ∧ Real.sin (6443/2048) ≤ (-44034259/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt285 : ((-55465647/62500000) ≤ Real.cos (7415/2048) ∧ Real.cos (7415/2048) ≤ (-8874503519/10000000000)) ∧ ((-1152258307/2500000000) ≤ Real.sin (7415/2048) ∧ Real.sin (7415/2048) ≤ (-4609033227/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt286 : ((-739255283/1250000000) ≤ Real.cos (8355/2048) ∧ Real.cos (8355/2048) ≤ (-5914042263/10000000000)) ∧ ((-8063752483/10000000000) ≤ Real.sin (8355/2048) ∧ Real.sin (8355/2048) ≤ (-4031876241/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp287 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (129/256) 129 256 (743281/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp288 : (((31:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3013279/16777216) :=
  rpow_hi 31 (by norm_num) (1/2) 128 256 (3013279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt289 : ((-4808918387/5000000000) ≤ Real.cos (3501/1024) ∧ Real.cos (3501/1024) ≤ (-9617836773/10000000000)) ∧ ((-85565763/312500000) ≤ Real.sin (3501/1024) ∧ Real.sin (3501/1024) ≤ (-547620883/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt290 : ((-9460199123/10000000000) ≤ Real.cos (2879/1024) ∧ Real.cos (2879/1024) ≤ (-4730099561/5000000000)) ∧ ((3241085089/10000000000) ≤ Real.sin (2879/1024) ∧ Real.sin (2879/1024) ≤ (324108509/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt291 : ((8498078003/10000000000) ≤ Real.cos (1137/2048) ∧ Real.cos (1137/2048) ≤ (2124519501/2500000000)) ∧ ((2635463443/5000000000) ≤ Real.sin (1137/2048) ∧ Real.sin (1137/2048) ≤ (5270926887/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt292 : ((-107398339/125000000) ≤ Real.cos (3767/1024) ∧ Real.cos (3767/1024) ≤ (-8591867119/10000000000)) ∧ ((-1637319/3200000) ≤ Real.sin (3767/1024) ∧ Real.sin (3767/1024) ≤ (-2558310937/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt293 : ((249652701/250000000) ≤ Real.cos (1595/256) ∧ Real.cos (1595/256) ≤ (9986108041/10000000000)) ∧ ((-263460719/5000000000) ≤ Real.sin (1595/256) ∧ Real.sin (1595/256) ≤ (-526921437/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt294 : ((-318211883/625000000) ≤ Real.cos (4311/2048) ∧ Real.cos (4311/2048) ≤ (-5091390127/10000000000)) ∧ ((67240961/78125000) ≤ Real.sin (4311/2048) ∧ Real.sin (4311/2048) ≤ (8606843009/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt295 : ((-841259737/1250000000) ≤ Real.cos (8139/2048) ∧ Real.cos (8139/2048) ≤ (-1346015579/2000000000)) ∧ ((-1479270787/2000000000) ≤ Real.sin (8139/2048) ∧ Real.sin (8139/2048) ≤ (-3698176967/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt296 : ((493692093/625000000) ≤ Real.cos (2879/512) ∧ Real.cos (2879/512) ≤ (7899073489/10000000000)) ∧ ((-1226452413/2000000000) ≤ Real.sin (2879/512) ∧ Real.sin (2879/512) ≤ (-383266379/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt297 : ((3431331329/5000000000) ≤ Real.cos (417/512) ∧ Real.cos (417/512) ≤ (6862662659/10000000000)) ∧ ((1454700811/2000000000) ≤ Real.sin (417/512) ∧ Real.sin (417/512) ≤ (909188007/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt298 : ((-1092098687/2000000000) ≤ Real.cos (275/128) ∧ Real.cos (275/128) ≤ (-2730246717/5000000000)) ∧ ((8377530151/10000000000) ≤ Real.sin (275/128) ∧ Real.sin (275/128) ≤ (1047191269/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt299 : ((-4873851631/5000000000) ≤ Real.cos (6895/2048) ∧ Real.cos (6895/2048) ≤ (-9747703261/10000000000)) ∧ ((-174383/781250) ≤ Real.sin (6895/2048) ∧ Real.sin (6895/2048) ≤ (-2232102399/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt300 : ((-89465787/400000000) ≤ Real.cos (9189/2048) ∧ Real.cos (9189/2048) ≤ (-1118322337/5000000000)) ∧ ((-1218332753/1250000000) ≤ Real.sin (9189/2048) ∧ Real.sin (9189/2048) ≤ (-9746662023/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt301 : ((453551237/625000000) ≤ Real.cos (5657/1024) ∧ Real.cos (5657/1024) ≤ (7256819793/10000000000)) ∧ ((-860037849/1250000000) ≤ Real.sin (5657/1024) ∧ Real.sin (5657/1024) ≤ (-6880302791/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt302 : ((2446613673/2500000000) ≤ Real.cos (53/256) ∧ Real.cos (53/256) ≤ (9786454693/10000000000)) ∧ ((1027777281/5000000000) ≤ Real.sin (53/256) ∧ Real.sin (53/256) ≤ (2055554563/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt303 : ((4443465951/10000000000) ≤ Real.cos (1137/1024) ∧ Real.cos (1137/1024) ≤ (138858311/312500000)) ∧ ((4479274783/5000000000) ≤ Real.sin (1137/1024) ∧ Real.sin (1137/1024) ≤ (8958549567/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt304 : ((-3785119013/10000000000) ≤ Real.cos (1003/512) ∧ Real.cos (1003/512) ≤ (-946279753/2500000000)) ∧ ((4627982121/5000000000) ≤ Real.sin (1003/512) ∧ Real.sin (1003/512) ≤ (9255964243/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt305 : ((-463810539/500000000) ≤ Real.cos (2825/1024) ∧ Real.cos (2825/1024) ≤ (-9276210779/10000000000)) ∧ ((3735226041/10000000000) ≤ Real.sin (2825/1024) ∧ Real.sin (2825/1024) ≤ (1867613021/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt306 : ((-581788507/625000000) ≤ Real.cos (225/64) ∧ Real.cos (225/64) ≤ (-9308616111/10000000000)) ∧ ((-57089367/156250000) ≤ Real.sin (225/64) ∧ Real.sin (225/64) ≤ (-3653719487/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt307 : ((-2302250859/5000000000) ≤ Real.cos (8671/2048) ∧ Real.cos (8671/2048) ≤ (-4604501717/10000000000)) ∧ ((-8876855521/10000000000) ≤ Real.sin (8671/2048) ∧ Real.sin (8671/2048) ≤ (-55480347/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt308 : ((2027005387/10000000000) ≤ Real.cos (10069/2048) ∧ Real.cos (10069/2048) ≤ (506751347/2500000000)) ∧ ((-9792407731/10000000000) ≤ Real.sin (10069/2048) ∧ Real.sin (10069/2048) ≤ (-979240773/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt309 : ((7548872001/10000000000) ≤ Real.cos (11403/2048) ∧ Real.cos (11403/2048) ≤ (3774436001/5000000000)) ∧ ((-409909153/625000000) ≤ Real.sin (11403/2048) ∧ Real.sin (11403/2048) ≤ (-6558546447/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt310 : ((4978279681/5000000000) ≤ Real.cos (12677/2048) ∧ Real.cos (12677/2048) ≤ (9956559363/10000000000)) ∧ ((-931088427/10000000000) ≤ Real.sin (12677/2048) ∧ Real.sin (12677/2048) ≤ (-465544213/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt311 : ((8764094751/10000000000) ≤ Real.cos (1029/2048) ∧ Real.cos (1029/2048) ≤ (273877961/312500000)) ∧ ((18811197/39062500) ≤ Real.sin (1029/2048) ∧ Real.sin (1029/2048) ≤ (4815666433/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt312 : ((4764192777/10000000000) ≤ Real.cos (275/256) ∧ Real.cos (275/256) ≤ (2382096389/5000000000)) ∧ ((4396091081/5000000000) ≤ Real.sin (275/256) ∧ Real.sin (275/256) ≤ (8792182163/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt313 : ((-104453553/2000000000) ≤ Real.cos (831/512) ∧ Real.cos (831/512) ≤ (-130566941/2500000000)) ∧ ((4993176253/5000000000) ≤ Real.sin (831/512) ∧ Real.sin (831/512) ≤ (9986352507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt314 : ((-685626689/1250000000) ≤ Real.cos (2203/1024) ∧ Real.cos (2203/1024) ≤ (-5485013511/10000000000)) ∧ ((8361496683/10000000000) ≤ Real.sin (2203/1024) ∧ Real.sin (2203/1024) ≤ (2090374171/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt315 : ((-8863307067/10000000000) ≤ Real.cos (681/256) ∧ Real.cos (681/256) ≤ (-4431653533/5000000000)) ∧ ((2315263907/5000000000) ≤ Real.sin (681/256) ∧ Real.sin (681/256) ≤ (926105563/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt316 : ((-9999522297/10000000000) ≤ Real.cos (3227/1024) ∧ Real.cos (3227/1024) ≤ (-1249940287/1250000000)) ∧ ((-97743783/10000000000) ≤ Real.sin (3227/1024) ∧ Real.sin (3227/1024) ≤ (-48871891/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt317 : ((-8849620081/10000000000) ≤ Real.cos (3713/1024) ∧ Real.cos (3713/1024) ≤ (-110620251/125000000)) ∧ ((-4656632307/10000000000) ≤ Real.sin (3713/1024) ∧ Real.sin (3713/1024) ≤ (-2328316153/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt318 : ((-1467661499/2500000000) ≤ Real.cos (4183/1024) ∧ Real.cos (4183/1024) ≤ (-1174129199/2000000000)) ∧ ((-2023850223/2500000000) ≤ Real.sin (4183/1024) ∧ Real.sin (4183/1024) ≤ (-8095400891/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt319 : ((-4806907781/5000000000) ≤ Real.cos (7005/2048) ∧ Real.cos (7005/2048) ≤ (-9613815561/10000000000)) ∧ ((-1376095051/5000000000) ≤ Real.sin (7005/2048) ∧ Real.sin (7005/2048) ≤ (-2752190101/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt320 : ((-236662783/250000000) ≤ Real.cos (2881/1024) ∧ Real.cos (2881/1024) ≤ (-9466511319/10000000000)) ∧ ((201412623/625000000) ≤ Real.sin (2881/1024) ∧ Real.sin (2881/1024) ≤ (3222601969/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt321 : ((1060648027/1250000000) ≤ Real.cos (571/1024) ∧ Real.cos (571/1024) ≤ (8485184217/10000000000)) ∧ ((5291658417/10000000000) ≤ Real.sin (571/1024) ∧ Real.sin (571/1024) ≤ (2645829209/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt322 : ((-4289674887/5000000000) ≤ Real.cos (7539/2048) ∧ Real.cos (7539/2048) ≤ (-8579349773/10000000000)) ∧ ((-5137582843/10000000000) ≤ Real.sin (7539/2048) ∧ Real.sin (7539/2048) ≤ (-2568791421/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt323 : ((9987608897/10000000000) ≤ Real.cos (6383/1024) ∧ Real.cos (6383/1024) ≤ (4993804449/5000000000)) ∧ ((-248831521/5000000000) ≤ Real.sin (6383/1024) ∧ Real.sin (6383/1024) ≤ (-497663041/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt324 : ((-5120778251/10000000000) ≤ Real.cos (2159/1024) ∧ Real.cos (2159/1024) ≤ (-20483113/40000000)) ∧ ((1717878111/2000000000) ≤ Real.sin (2159/1024) ∧ Real.sin (2159/1024) ≤ (2147347639/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt325 : ((-3352379063/5000000000) ≤ Real.cos (4073/1024) ∧ Real.cos (4073/1024) ≤ (-10727613/16000000)) ∧ ((-3709656941/5000000000) ≤ Real.sin (4073/1024) ∧ Real.sin (4073/1024) ≤ (-7419313881/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt326 : ((7919987187/10000000000) ≤ Real.cos (11523/2048) ∧ Real.cos (11523/2048) ≤ (1979996797/2500000000)) ∧ ((-6105227511/10000000000) ≤ Real.sin (11523/2048) ∧ Real.sin (11523/2048) ≤ (-610522751/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt327 : ((6834198247/10000000000) ≤ Real.cos (419/512) ∧ Real.cos (419/512) ≤ (854274781/1250000000)) ∧ ((730025577/1000000000) ≤ Real.sin (419/512) ∧ Real.sin (419/512) ≤ (7300255771/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt328 : ((-5497255909/10000000000) ≤ Real.cos (4409/2048) ∧ Real.cos (4409/2048) ≤ (-1374313977/2500000000)) ∧ ((8353453027/10000000000) ≤ Real.sin (4409/2048) ∧ Real.sin (4409/2048) ≤ (2088363257/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt329 : ((-1947781953/2000000000) ≤ Real.cos (6903/2048) ∧ Real.cos (6903/2048) ≤ (-2434727441/2500000000)) ∧ ((-7094257/31250000) ≤ Real.sin (6903/2048) ∧ Real.sin (6903/2048) ≤ (-2270162239/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt330 : ((-438758241/2000000000) ≤ Real.cos (4599/1024) ∧ Real.cos (4599/1024) ≤ (-548447801/2500000000)) ∧ ((-2439099221/2500000000) ≤ Real.sin (4599/1024) ∧ Real.sin (4599/1024) ≤ (-9756396883/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt331 : ((7286985329/10000000000) ≤ Real.cos (11323/2048) ∧ Real.cos (11323/2048) ≤ (728698533/1000000000)) ∧ ((-3424173069/5000000000) ≤ Real.sin (11323/2048) ∧ Real.sin (11323/2048) ≤ (-6848346137/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt332 : ((391093081/400000000) ≤ Real.cos (433/2048) ∧ Real.cos (433/2048) ≤ (4888663513/5000000000)) ∧ ((131158841/625000000) ≤ Real.sin (433/2048) ∧ Real.sin (433/2048) ≤ (2098541457/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt333 : ((2202027273/5000000000) ≤ Real.cos (2283/2048) ∧ Real.cos (2283/2048) ≤ (4404054547/10000000000)) ∧ ((179559799/200000000) ≤ Real.sin (2283/2048) ∧ Real.sin (2283/2048) ≤ (8977989951/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt334 : ((-1912878979/5000000000) ≤ Real.cos (4021/2048) ∧ Real.cos (4021/2048) ≤ (-3825757957/10000000000)) ∧ ((9239241097/10000000000) ≤ Real.sin (4021/2048) ∧ Real.sin (4021/2048) ≤ (4619620549/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt335 : ((-1858867707/2000000000) ≤ Real.cos (1415/512) ∧ Real.cos (1415/512) ≤ (-4647169267/5000000000)) ∧ ((230617981/625000000) ≤ Real.sin (1415/512) ∧ Real.sin (1415/512) ≤ (3689887697/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt336 : ((-9290664789/10000000000) ≤ Real.cos (3605/1024) ∧ Real.cos (3605/1024) ≤ (-2322666197/2500000000)) ∧ ((-1849563989/5000000000) ≤ Real.sin (3605/1024) ∧ Real.sin (3605/1024) ≤ (-3699127977/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt337 : ((-228055149/500000000) ≤ Real.cos (8681/2048) ∧ Real.cos (8681/2048) ≤ (-4561102979/10000000000)) ∧ ((-889923253/1000000000) ≤ Real.sin (8681/2048) ∧ Real.sin (8681/2048) ≤ (-8899232529/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt338 : ((519892959/2500000000) ≤ Real.cos (315/64) ∧ Real.cos (315/64) ≤ (2079571837/10000000000)) ∧ ((-9781379299/10000000000) ≤ Real.sin (315/64) ∧ Real.sin (315/64) ≤ (-4890689649/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt339 : ((7580806037/10000000000) ≤ Real.cos (11413/2048) ∧ Real.cos (11413/2048) ≤ (3790403019/5000000000)) ∧ ((-1630402171/2500000000) ≤ Real.sin (11413/2048) ∧ Real.sin (11413/2048) ≤ (-6521608683/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt340 : ((1992283337/2000000000) ≤ Real.cos (793/128) ∧ Real.cos (793/128) ≤ (4980708343/5000000000)) ∧ ((-21939941/250000000) ≤ Real.sin (793/128) ∧ Real.sin (793/128) ≤ (-877597639/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt341 : ((1092262883/1250000000) ≤ Real.cos (65/128) ∧ Real.cos (65/128) ≤ (1747620613/2000000000)) ∧ ((4862669517/10000000000) ≤ Real.sin (65/128) ∧ Real.sin (65/128) ≤ (2431334759/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt342 : ((2360602789/5000000000) ≤ Real.cos (1105/1024) ∧ Real.cos (1105/1024) ≤ (4721205579/10000000000)) ∧ ((8815339919/10000000000) ≤ Real.sin (1105/1024) ∧ Real.sin (1105/1024) ≤ (110191749/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt343 : ((-575897609/10000000000) ≤ Real.cos (3335/2048) ∧ Real.cos (3335/2048) ≤ (-71987201/1250000000)) ∧ ((2495850831/2500000000) ≤ Real.sin (3335/2048) ∧ Real.sin (3335/2048) ≤ (399336133/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt344 : ((-5529844561/10000000000) ≤ Real.cos (4417/2048) ∧ Real.cos (4417/2048) ≤ (-69123057/125000000)) ∧ ((4165957847/5000000000) ≤ Real.sin (4417/2048) ∧ Real.sin (4417/2048) ≤ (1666383139/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt345 : ((-8890286763/10000000000) ≤ Real.cos (1365/512) ∧ Real.cos (1365/512) ≤ (-4445143381/5000000000)) ∧ ((4578515183/10000000000) ≤ Real.sin (1365/512) ∧ Real.sin (1365/512) ≤ (286157199/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt346 : ((-999877793/1000000000) ≤ Real.cos (3233/1024) ∧ Real.cos (3233/1024) ≤ (-9998777929/10000000000)) ∧ ((-156332721/10000000000) ≤ Real.sin (3233/1024) ∧ Real.sin (3233/1024) ≤ (-1954159/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt347 : ((-1102772921/1250000000) ≤ Real.cos (3719/1024) ∧ Real.cos (3719/1024) ≤ (-8822183367/10000000000)) ∧ ((-4708405317/10000000000) ≤ Real.sin (3719/1024) ∧ Real.sin (3719/1024) ≤ (-1177101329/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt348 : ((-2911555751/5000000000) ≤ Real.cos (4189/1024) ∧ Real.cos (4189/1024) ≤ (-5823111501/10000000000)) ∧ ((-1625932009/2000000000) ≤ Real.sin (4189/1024) ∧ Real.sin (4189/1024) ≤ (-2032415011/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt349 : ((-1763063307/10000000000) ≤ Real.cos (1161/256) ∧ Real.cos (1161/256) ≤ (-881531653/5000000000)) ∧ ((-9843353483/10000000000) ≤ Real.sin (1161/256) ∧ Real.sin (1161/256) ≤ (-4921676741/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp350 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 32 (by norm_num) (129/256) 129 256 (2925937/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp351 : (((32:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2965823/16777216) :=
  rpow_hi 32 (by norm_num) (1/2) 128 256 (2965823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (229241/16384) ≤ t) (h4 : t ≤ (57317/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (229241/16384) ≤ t ∧ t ≤ (57317/4096) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (79448876409264464187/8192000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19864558474102661189/2048000000000000000) := imul_nn (79448876409264464187/8192000000000000000) (19864558474102661189/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1790311/524288) (1791129/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6995/2048) (409/524288) (by norm_num) hx2
  have hc2r : (-1925849937/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4812513023/5000000000) := cos_encl2 _ (6995/2048) (isub (-1925849937/2000000000) (-4812513023/5000000000) (imul_py (-9627139331/10000000000) (-24067841/25000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1055177/5000000000) (1055177/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2712725207/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-269770401/1000000000) := sin_encl2 _ (6995/2048) (iadd (-2712725207/10000000000) (-269770401/1000000000) (imul_py (-2705215021/10000000000) (-676303549/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-3755093/5000000000) (3755093/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1925849937/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4812513023/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2712725207/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-269770401/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1702227339/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6787516893/10000000000) := imul_px (-1702227339/2500000000) (-6787516893/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-959093421/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-47560161/250000000) := imul_px (-959093421/5000000000) (-47560161/250000000) hp2 hs2 (by norm_num)
  have hS2 : (797772661/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3212483107/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-959093421/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-47560161/250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (125923489833176275949/8192000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62969160549641015683/4096000000000000000) := imul_nn (125923489833176275949/8192000000000000000) (62969160549641015683/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1470705/524288) (1471759/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5747/2048) (527/524288) (by norm_num) hx3
  have hc3r : (-147593179/156250000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-73744851/78125000) := cos_encl2 _ (5747/2048) (isub (-147593179/156250000) (-73744851/78125000) (imul_py (-4721327289/5000000000) (-4721324903/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-1654439/5000000000) (1654439/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3282356549/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3301341211/10000000000) := sin_encl2 _ (5747/2048) (iadd (3282356549/10000000000) (3301341211/10000000000) (imul_nn (205740503/625000000) (205740607/625000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-9491499/10000000000) (9491499/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-147593179/156250000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-73744851/78125000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3282356549/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3301341211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-170425973/312500000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5426466969/10000000000) := imul_px (-170425973/312500000) (-5426466969/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1886953711/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1906030793/10000000000) := imul_nn (1886953711/10000000000) (1906030793/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-565635123/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1106991931/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-31233131/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3624353/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (158897752818635525439/8192000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3972911694817987363/204800000000000000) := imul_nn (158897752818635525439/8192000000000000000) (3972911694817987363/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (286859/524288) (288117/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1123/2048) (629/524288) (by norm_num) hx4
  have hc4r : (66622273/78125000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8540164701/10000000000) := cos_encl2 _ (1123/2048) (isub (66622273/78125000) (8540164701/10000000000) (imul_nn (8533904751/10000000000) (4266955447/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-6253807/10000000000) (6253807/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5202469777/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2611475089/5000000000) := sin_encl2 _ (1123/2048) (iadd (5202469777/10000000000) (2611475089/5000000000) (imul_nn (5212708101/10000000000) (2606355927/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2559581/2500000000) (2559581/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (66622273/78125000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8540164701/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5202469777/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2611475089/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4240796993/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4270083369/10000000000) := imul_nn (4240796993/10000000000) (4270083369/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2587185889/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (10201077/39062500) := imul_nn (2587185889/10000000000) (10201077/39062500) hp4 hs4 (by norm_num)
  have hS4 : (1978256501/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2056099507/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1277976379/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (523020013/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (368949156484091636247/16384000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9224815282703632183/409600000000000000) := imul_nn (368949156484091636247/16384000000000000000) (9224815282703632183/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (961767/262144) (962585/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7517/2048) (409/262144) (by norm_num) hx5
  have hc5r : (-4320957027/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1078270077/1250000000) := cos_encl2 _ (7517/2048) (isub (-4320957027/5000000000) (-1078270077/1250000000) (imul_py (-863404259/1000000000) (-107925401/125000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-983933/1250000000) (983933/1250000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-252929907/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2515825069/5000000000) := sin_encl2 _ (7517/2048) (iadd (-252929907/500000000) (-2515825069/5000000000) (imul_py (-504512721/1000000000) (-1261280267/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-1347093/1000000000) (1347093/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4320957027/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1078270077/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-252929907/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2515825069/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-966195739/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-23959737/62500000) := imul_px (-966195739/2500000000) (-23959737/62500000) hp5 hc5 (by norm_num)
  have hi5 : (-113113737/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-559029767/2500000000) := imul_px (-113113737/500000000) (-559029767/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-377305291/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1777458413/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (146839009/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (378980997/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (410744732485094445161/16384000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20539655499559088113/819200000000000000) := imul_nn (410744732485094445161/16384000000000000000) (20539655499559088113/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1630559/262144) (1631393/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (6371/1024) (417/262144) (by norm_num) hx6
  have hc6r : (1996020171/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9982069027/10000000000) := cos_encl2 _ (6371/1024) (isub (1996020171/2000000000) (9982069027/10000000000) (imul_nn (4990539313/5000000000) (1247636407/1250000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-977771/10000000000) (977771/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-630545693/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18712203/312500000) := sin_encl2 _ (6371/1024) (iadd (-630545693/10000000000) (-18712203/312500000) (imul_py (-153667121/2500000000) (-122933541/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-15877209/10000000000) (15877209/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1996020171/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9982069027/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-630545693/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-18712203/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (4045940401/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2037581977/5000000000) := imul_nn (4045940401/10000000000) (2037581977/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-128709643/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-242750117/10000000000) := imul_px (-128709643/5000000000) (-242750117/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1079706973/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2297705541/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (9064683/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (851443/62500000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (446082388479374896339/16384000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27883433003363611167/1024000000000000000) := imul_nn (446082388479374896339/16384000000000000000) (27883433003363611167/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (68615/32768) (68729/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (1073/512) (57/32768) (by norm_num) hx7
  have hc7r : (-1256594167/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-999252561/2000000000) := cos_encl2 _ (1073/512) (isub (-1256594167/2500000000) (-999252561/2000000000) (imul_py (-626415441/1250000000) (-1002263189/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-752657/500000000) (752657/500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8644976217/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8662423727/10000000000) := sin_encl2 _ (1073/512) (iadd (8644976217/10000000000) (8662423727/10000000000) (imul_nn (346147737/400000000) (8653706519/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-1089651/1250000000) (1089651/1250000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1256594167/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-999252561/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8644976217/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8662423727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1899792527/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1874109279/10000000000) := imul_px (-1899792527/10000000000) (-1874109279/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3242749787/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3274089657/10000000000) := imul_nn (3242749787/10000000000) (3274089657/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (259621419/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (211798131/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3279008519/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3410320537/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (476693258456012944141/16384000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119187350844514229459/4096000000000000000) := imul_nn (476693258456012944141/16384000000000000000) (119187350844514229459/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4154453/1048576) (4158379/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (4059/1024) (1963/1048576) (by norm_num) hx8
  have hc8r : (-1704820201/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6791835831/10000000000) := cos_encl2 _ (4059/1024) (isub (-1704820201/2500000000) (-6791835831/10000000000) (imul_py (-6805564281/10000000000) (-3402776177/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-13716523/10000000000) (13716523/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7339697167/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-91427543/125000000) := sin_encl2 _ (4059/1024) (iadd (-7339697167/10000000000) (-91427543/125000000) (imul_py (-1831739181/2500000000) (-7326943883/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-12740443/10000000000) (12740443/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1704820201/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6791835831/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7339697167/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-91427543/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-96439233/400000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1190924801/5000000000) := imul_px (-96439233/400000000) (-1190924801/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2594975869/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2565040291/10000000000) := imul_px (-2594975869/10000000000) (-2565040291/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1075679703/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-97912667/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13680653/200000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (422640123/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (125923489833229459861/4096000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125938321099231191187/4096000000000000000) := imul_nn (125923489833229459861/4096000000000000000) (125938321099231191187/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5882821/1048576) (5887035/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5747/1024) (2107/1048576) (by norm_num) hx9
  have hc9r : (62561899/80000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7845237003/10000000000) := cos_encl2 _ (5747/1024) (isub (62561899/80000000) (7845237003/10000000000) (imul_nn (3916364641/5000000000) (979093137/1250000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-12491907/10000000000) (12491907/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1558124751/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-775126043/1250000000) := sin_encl2 _ (5747/1024) (iadd (-1558124751/2500000000) (-775126043/1250000000) (imul_py (-124335199/200000000) (-3108373699/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-7869527/5000000000) (7869527/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (62561899/80000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7845237003/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1558124751/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-775126043/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1292233423/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (326885031/1250000000) := imul_nn (1292233423/5000000000) (326885031/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-2077500659/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2049336831/10000000000) := imul_px (-2077500659/10000000000) (-2049336831/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (5413843/125000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (164206727/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1393468009/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-240811317/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (52784690930283352951/1638400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65988634887595430673/2048000000000000000) := imul_nn (52784690930283352951/1638400000000000000) (65988634887595430673/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (840211/1048576) (844269/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1645/2048) (2029/1048576) (by norm_num) hx10
  have hc10r : (3464987891/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6957837287/10000000000) := cos_encl2 _ (1645/2048) (isub (3464987891/5000000000) (6957837287/10000000000) (imul_nn (3471950017/5000000000) (1388782607/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-3481063/2500000000) (3481063/2500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7182526101/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (720941259/1000000000) := sin_encl2 _ (1645/2048) (iadd (7182526101/10000000000) (720941259/1000000000) (imul_nn (7195962609/10000000000) (3597988041/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-3359127/2500000000) (3359127/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3464987891/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (6957837287/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7182526101/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (720941259/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2171827357/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (550065591/2500000000) := imul_nn (2171827357/10000000000) (550065591/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (2250975641/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2279817497/10000000000) := imul_nn (2250975641/10000000000) (2279817497/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2604934797/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (357136159/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (53594227/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (67235057/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (274847955115678283797/8192000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137440163351035357371/4096000000000000000) := imul_nn (274847955115678283797/8192000000000000000) (137440163351035357371/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2238321/1048576) (2242703/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (547/256) (2191/1048576) (by norm_num) hx11
  have hc11r : (-5379583919/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2137719/4000000) := cos_encl2 _ (547/256) (isub (-5379583919/10000000000) (-2137719/4000000) (imul_py (-5361946563/10000000000) (-670241857/1250000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-4409339/2500000000) (4409339/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1685944279/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8452147403/10000000000) := sin_encl2 _ (547/256) (iadd (1685944279/2000000000) (8452147403/10000000000) (imul_nn (1688185037/2000000000) (8440943613/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-1120379/1000000000) (1120379/1000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5379583919/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2137719/4000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1685944279/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8452147403/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1622006237/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1596342803/10000000000) := imul_px (-1622006237/10000000000) (-1596342803/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2517959579/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2548419359/10000000000) := imul_nn (2517959579/10000000000) (2548419359/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (12286607/125000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1260746469/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3375467211/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3624180271/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (569642485303836109183/16384000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142427394445949980081/4096000000000000000) := imul_nn (569642485303836109183/16384000000000000000) (142427394445949980081/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (439391/131072) (439969/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (3435/1024) (289/131072) (by norm_num) hx12
  have hc12r : (-2444720627/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-305298159/312500000) := cos_encl2 _ (3435/1024) (isub (-2444720627/2500000000) (-305298159/312500000) (imul_py (-4887111839/5000000000) (-4887099959/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-465883/1000000000) (465883/1000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-266812459/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1045696129/5000000000) := sin_encl2 _ (3435/1024) (iadd (-266812459/1250000000) (-1045696129/5000000000) (imul_py (-1056474267/5000000000) (-528235849/2500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-10775569/5000000000) (10775569/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2444720627/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-305298159/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-266812459/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1045696129/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2822921923/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2792979581/10000000000) := imul_px (-2822921923/10000000000) (-2792979581/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-616177351/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-298950371/5000000000) := imul_px (-616177351/10000000000) (-298950371/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1839993363/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-191529139/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (137964493/500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3026279529/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (587991555653625175359/16384000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14701520232167410031/409600000000000000) := imul_nn (587991555653625175359/16384000000000000000) (14701520232167410031/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4688999/1048576) (4693913/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9163/2048) (2457/1048576) (by norm_num) hx13
  have hc13r : (-2382967823/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1168710881/5000000000) := cos_encl2 _ (9163/2048) (isub (-2382967823/10000000000) (-1168710881/5000000000) (imul_py (-2360198033/10000000000) (-36877993/156250000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-2276979/1000000000) (2276979/1000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9723012819/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9711925413/10000000000) := sin_encl2 _ (9163/2048) (iadd (-9723012819/10000000000) (-9711925413/10000000000) (imul_py (-1943496491/2000000000) (-9717455777/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-1382591/2500000000) (1382591/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2382967823/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1168710881/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9723012819/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9711925413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-132183343/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-128364167/2000000000) := imul_px (-132183343/2000000000) (-128364167/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2696680007/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-20833973/78125000) := imul_px (-2696680007/10000000000) (-20833973/78125000) hp13 hs13 (by norm_num)
  have hS13 : (-1250455039/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2174053947/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (62609853/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (71906197/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (7562251766226454139/204800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18907856120201123023/512000000000000000) := imul_nn (7562251766226454139/204800000000000000) (18907856120201123023/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2888289/524288) (2890655/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (11287/2048) (1183/524288) (by norm_num) hx14
  have hc14r : (7149727241/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1436244771/2000000000) := cos_encl2 _ (11287/2048) (isub (7149727241/10000000000) (1436244771/2000000000) (imul_nn (7165466427/10000000000) (7165484669/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-7869593/5000000000) (7869593/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-6991541223/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6959187159/10000000000) := sin_encl2 _ (11287/2048) (iadd (-6991541223/10000000000) (-6959187159/10000000000) (imul_py (-697537307/1000000000) (-435959707/625000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-16168153/10000000000) (16168153/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7149727241/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1436244771/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-6991541223/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-6959187159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (945623313/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1919263841/10000000000) := imul_nn (945623313/5000000000) (1919263841/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1868568997/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1840844943/10000000000) := imul_px (-1868568997/10000000000) (-1840844943/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-152415863/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-127395053/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-225744893/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-740656979/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (620796136150656465311/16384000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (606317630377447703/16000000000000000) := imul_nn (620796136150656465311/16384000000000000000) (606317630377447703/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (200247/1048576) (205257/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (99/512) (2505/1048576) (by norm_num) hx15
  have hc15r : (2452255983/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9818233011/10000000000) := cos_encl2 _ (99/512) (isub (2452255983/2500000000) (9818233011/10000000000) (imul_nn (9813614469/10000000000) (4906821237/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-4590537/10000000000) (4590537/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (237264701/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1945011779/10000000000) := sin_encl2 _ (99/512) (iadd (237264701/1250000000) (1945011779/10000000000) (imul_nn (1921561951/10000000000) (480391859/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-23444343/10000000000) (23444343/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2452255983/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9818233011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (237264701/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1945011779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1253013737/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (25350583/100000000) := imul_nn (1253013737/5000000000) (25350583/100000000) hp15 hc15 (by norm_num)
  have hi15 : (484934577/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (502200167/10000000000) := imul_nn (484934577/10000000000) (502200167/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (948182011/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1140134097/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1321024567/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-979113791/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (317795505637377189461/8192000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39729116948167206573/1024000000000000000) := imul_nn (317795505637377189461/8192000000000000000) (39729116948167206573/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (286859/262144) (288117/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1123/1024) (629/262144) (by norm_num) hx16
  have hc16r : (454416611/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2293437399/5000000000) := cos_encl2 _ (1123/1024) (isub (454416611/1000000000) (2293437399/5000000000) (imul_nn (2282756941/5000000000) (2282763513/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-5336943/2500000000) (5336943/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1110747919/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (356316737/400000000) := sin_encl2 _ (1123/1024) (iadd (1110747919/1250000000) (356316737/400000000) (imul_nn (4448469041/5000000000) (1779392739/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-1095473/1000000000) (1095473/1000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (454416611/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2293437399/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1110747919/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (356316737/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (561901779/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1146719247/10000000000) := imul_nn (561901779/5000000000) (1146719247/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (137347803/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2226980669/10000000000) := imul_nn (137347803/625000000) (2226980669/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (151008379/500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3426987441/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (876540281/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (623933439/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (162372165051143881379/4096000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162391289241321431187/4096000000000000000) := imul_nn (162372165051143881379/4096000000000000000) (162391289241321431187/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2036797/1048576) (2041795/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3983/2048) (2499/1048576) (by norm_num) hx17
  have hc17r : (-735172531/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3631483013/10000000000) := cos_encl2 _ (3983/2048) (isub (-735172531/2000000000) (-3631483013/10000000000) (imul_py (-3653678023/10000000000) (-730733529/2000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-2773079/1250000000) (2773079/1250000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9299898387/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (186346799/200000000) := sin_encl2 _ (3983/2048) (iadd (9299898387/10000000000) (186346799/200000000) (imul_nn (186172119/200000000) (9308632387/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-8707563/10000000000) (8707563/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-735172531/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3631483013/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9299898387/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (186346799/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-44576409/500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-871069587/10000000000) := imul_px (-44576409/500000000) (-871069587/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (44614603/200000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2259788219/10000000000) := imul_nn (44614603/200000000) (2259788219/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (10643197/50000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1277958927/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (3107270431/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3507655097/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (82823964018957380623/2048000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8283371902369289401/204800000000000000) := imul_nn (82823964018957380623/2048000000000000000) (8283371902369289401/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2875415/1048576) (2880489/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5621/2048) (2537/1048576) (by norm_num) hx18
  have hc18r : (-4615872677/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1842602007/2000000000) := cos_encl2 _ (5621/2048) (isub (-4615872677/5000000000) (-1842602007/2000000000) (imul_py (-1152798899/1250000000) (-9222364197/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-4677081/5000000000) (4677081/5000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (768775029/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3888513093/10000000000) := sin_encl2 _ (5621/2048) (iadd (768775029/2000000000) (3888513093/10000000000) (imul_nn (193309423/500000000) (1933099889/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-4462663/2000000000) (4462663/2000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4615872677/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1842602007/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (768775029/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3888513093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-435188899/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2147146249/10000000000) := imul_px (-435188899/2000000000) (-2147146249/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (895837741/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (916531851/10000000000) := imul_nn (895837741/10000000000) (916531851/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-9461019/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (81754321/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1000777043/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1106046737/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (674986136022878156259/16384000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21095801121116774689/512000000000000000) := imul_nn (674986136022878156259/16384000000000000000) (21095801121116774689/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1834127/524288) (1836913/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3585/1024) (1393/524288) (by norm_num) hx19
  have hc19r : (-9370481173/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4675879683/5000000000) := cos_encl2 _ (3585/1024) (isub (-9370481173/10000000000) (-4675879683/5000000000) (imul_py (-9361136791/10000000000) (-2340275937/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-4672191/5000000000) (4672191/5000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-885461909/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-139683653/400000000) := sin_encl2 _ (3585/1024) (iadd (-885461909/2500000000) (-139683653/400000000) (imul_py (-439621961/1250000000) (-3516963273/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-6217987/2500000000) (6217987/2500000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9370481173/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4675879683/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-885461909/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-139683653/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-67179291/312500000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-26511307/125000000) := imul_px (-67179291/312500000) (-26511307/125000000) hp19 hc19 (by norm_num)
  have hi19 : (-812556141/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-395989253/5000000000) := imul_px (-812556141/10000000000) (-395989253/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-2197042407/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-342426591/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3190552031/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1816104221/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (686744662121574505809/16384000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171706386723345458179/4096000000000000000) := imul_nn (686744662121574505809/16384000000000000000) (171706386723345458179/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1105225/262144) (1106615/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (135/32) (695/262144) (by norm_num) hx20
  have hc20r : (-4761682549/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714971937/10000000000) := cos_encl2 _ (135/32) (isub (-4761682549/10000000000) (-4714971937/10000000000) (imul_py (-473833557/1000000000) (-1184579729/2500000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-23346979/10000000000) (23346979/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4409353283/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4396775463/5000000000) := sin_encl2 _ (135/32) (iadd (-4409353283/5000000000) (-4396775463/5000000000) (imul_py (-8806144221/10000000000) (-8806113271/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-2512469/2000000000) (2512469/2000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4761682549/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4714971937/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4409353283/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4396775463/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-266186321/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1042033603/10000000000) := imul_px (-266186321/2500000000) (-1042033603/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-985962013/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1943421017/10000000000) := imul_px (-985962013/5000000000) (-1943421017/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-3261787691/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1377083279/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (243725601/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (67551497/400000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (697929368145939266921/16384000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1090643078519030309/25600000000000000) := imul_nn (697929368145939266921/16384000000000000000) (1090643078519030309/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5137091/1048576) (5142845/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (10039/2048) (2877/1048576) (by norm_num) hx21
  have hc21r : (1856396267/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1910295793/10000000000) := cos_encl2 _ (10039/2048) (isub (1856396267/10000000000) (1910295793/10000000000) (imul_nn (376668497/2000000000) (75333983/400000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-13473109/5000000000) (13473109/5000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2456553981/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1226980523/1250000000) := sin_encl2 _ (10039/2048) (iadd (-2456553981/2500000000) (-1226980523/1250000000) (imul_py (-4910524269/5000000000) (-982101157/1000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-2583693/5000000000) (2583693/5000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1856396267/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1910295793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2456553981/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1226980523/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (400309433/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (208430491/5000000000) := imul_nn (400309433/10000000000) (208430491/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2144257467/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-423333649/2000000000) := imul_px (-2144257467/10000000000) (-423333649/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1430739129/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-292163197/1250000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-462814731/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-21394041/500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (708593663050097543893/16384000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177169280299190011521/4096000000000000000) := imul_nn (708593663050097543893/16384000000000000000) (177169280299190011521/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2909803/524288) (2912661/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (2843/512) (1429/524288) (by norm_num) hx22
  have hc22r : (232203847/312500000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7466921501/10000000000) := cos_encl2 _ (2843/512) (isub (232203847/312500000) (7466921501/10000000000) (imul_nn (1862177117/2500000000) (7448736137/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-4546341/2500000000) (4546341/2500000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6692358189/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3325864417/5000000000) := sin_encl2 _ (2843/512) (iadd (-6692358189/10000000000) (-3325864417/5000000000) (imul_py (-208501747/312500000) (-6672031119/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-4060457/2000000000) (4060457/2000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (232203847/312500000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7466921501/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6692358189/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3325864417/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1565178771/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (79597707/500000000) := imul_nn (1565178771/10000000000) (79597707/500000000) hp22 hc22 (by norm_num)
  have hi22 : (-142681657/1000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1401132143/10000000000) := imul_px (-142681657/1000000000) (-1401132143/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1296299487/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-186337859/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-147027877/625000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1829012963/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (359391914776798935823/8192000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179717121974462503899/4096000000000000000) := imul_nn (359391914776798935823/8192000000000000000) (179717121974462503899/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (808909/131072) (809651/131072) hx23r (by norm_num)
  have hd23 := dtrig _ (12645/2048) (371/131072) (by norm_num) hx23
  have hc23r : (9937681043/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (497193589/500000000) := cos_encl2 _ (12645/2048) (isub (9937681043/10000000000) (497193589/500000000) (imul_nn (19881513/20000000) (9940796323/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-3075457/10000000000) (3075457/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1114677159/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1058397849/10000000000) := sin_encl2 _ (12645/2048) (iadd (-1114677159/10000000000) (-1058397849/10000000000) (imul_py (-1086539681/10000000000) (-1086535327/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-14068739/5000000000) (14068739/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9937681043/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (497193589/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1114677159/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1058397849/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (2046923291/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (2073442161/10000000000) := imul_nn (2046923291/10000000000) (2073442161/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-23242643/1000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-109002251/5000000000) := imul_px (-23242643/1000000000) (-109002251/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (187655951/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (53123629/400000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1292436231/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-409403493/2000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (728540238122576856241/16384000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (182156511394104634231/4096000000000000000) := imul_nn (728540238122576856241/16384000000000000000) (182156511394104634231/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (31727/65536) (32081/65536) hx24r (by norm_num)
  have hd24 := dtrig _ (997/2048) (177/65536) (by norm_num) hx24
  have hc24r : (4412799833/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4425450713/5000000000) := cos_encl2 _ (997/2048) (isub (4412799833/5000000000) (4425450713/5000000000) (imul_nn (2209558607/2500000000) (1104783333/1250000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-6317381/5000000000) (6317381/5000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4654257681/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4702015627/10000000000) := sin_encl2 _ (997/2048) (iadd (4654257681/10000000000) (4702015627/10000000000) (imul_nn (2339064061/5000000000) (2339072593/5000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-23870441/10000000000) (23870441/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4412799833/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4425450713/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4654257681/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4702015627/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (889645237/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1806683809/10000000000) := imul_nn (889645237/5000000000) (1806683809/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (58645281/625000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (959795517/10000000000) := imul_nn (58645281/625000000) (959795517/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (1264957139/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1567387267/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-823273983/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-271805487/2500000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (92237289121049329087/2048000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (184496305654022147383/4096000000000000000) := imul_nn (92237289121049329087/2048000000000000000) (184496305654022147383/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1106705/1048576) (1112303/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (2167/2048) (2799/1048576) (by norm_num) hx25
  have hc25r : (976392057/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1232125101/2500000000) := cos_encl2 _ (2167/2048) (isub (976392057/2000000000) (1232125101/2500000000) (imul_nn (2452610803/5000000000) (4905239083/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-23261321/10000000000) (23261321/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1087644071/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1090921383/1250000000) := sin_encl2 _ (2167/2048) (iadd (1087644071/1250000000) (1090921383/1250000000) (imul_nn (2178561573/2500000000) (435713867/500000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-3273431/2500000000) (3273431/2500000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (976392057/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (1232125101/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1087644071/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (1090921383/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (964191183/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (123212613/1250000000) := imul_nn (964191183/10000000000) (123212613/1250000000) hp25 hc25 (by norm_num)
  have hi25 : (171848481/1000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (174547567/1000000000) := imul_nn (171848481/1000000000) (174547567/1000000000) hp25 hs25 (by norm_num)
  have hS25 : (3494105461/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (2060237719/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (17984211/2500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (329126861/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26r : (746889308472365922417/16384000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (186744319269828811777/4096000000000000000) := imul_nn (746889308472365922417/16384000000000000000) (186744319269828811777/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1682129/1048576) (1687855/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3291/2048) (2863/1048576) (by norm_num) hx26
  have hc26r : (-97144973/2500000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-83501701/2500000000) := cos_encl2 _ (3291/2048) (isub (-97144973/2500000000) (-83501701/2500000000) (imul_py (-180647011/5000000000) (-180646337/5000000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-2728587/1000000000) (2728587/1000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4996223741/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2498614417/2500000000) := sin_encl2 _ (3291/2048) (iadd (4996223741/5000000000) (2498614417/2500000000) (imul_nn (9993433949/10000000000) (9993471201/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-986467/10000000000) (986467/10000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-97144973/2500000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-83501701/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4996223741/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (2498614417/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-76206839/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-64675681/10000000000) := imul_px (-76206839/10000000000) (-64675681/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (77395831/400000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (392015149/2000000000) := imul_nn (77395831/400000000) (392015149/2000000000) hp26 hs26 (by norm_num)
  have hS26 : (1708949311/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4055799757/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (2006832619/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2618329467/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27r : (94442617374935218943/2048000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (188907481648821710593/4096000000000000000) := imul_nn (94442617374935218943/2048000000000000000) (188907481648821710593/4096000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (279423/131072) (280193/131072) hx27r (by norm_num)
  have hd27 := dtrig _ (1093/512) (385/131072) (by norm_num) hx27
  have hc27r : (-5370274569/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2660301313/5000000000) := cos_encl2 _ (1093/512) (isub (-5370274569/10000000000) (-2660301313/5000000000) (imul_py (-334090633/625000000) (-5345427067/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_px (-24824441/10000000000) (24824441/10000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8435662317/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8467101339/10000000000) := sin_encl2 _ (1093/512) (iadd (8435662317/10000000000) (8467101339/10000000000) (imul_nn (4225681799/5000000000) (4225700029/5000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-15701281/10000000000) (15701281/10000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-5370274569/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-2660301313/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8435662317/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (8467101339/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-129188819/1250000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-63178211/625000000) := imul_px (-129188819/1250000000) (-63178211/625000000) hp27 hc27 (by norm_num)
  have hi27 : (1602675761/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1629495561/10000000000) := imul_nn (1602675761/10000000000) (1629495561/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (238438807/1000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3044948381/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (180475419/500000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (1061956257/2500000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28r : (381938947058428539089/8192000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (23873995738720469121/512000000000000000) := imul_nn (381938947058428539089/8192000000000000000) (23873995738720469121/512000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (1384699/524288) (1387781/524288) hx28r (by norm_num)
  have hd28 := dtrig _ (5415/2048) (1541/524288) (by norm_num) hx28
  have hc28r : (-1760314969/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4386740297/5000000000) := cos_encl2 _ (5415/2048) (isub (-1760314969/2000000000) (-4386740297/5000000000) (imul_py (-8787546699/10000000000) (-439375437/500000000) pt78.1 hd28.1 (by norm_num)) (imul_px (-7014073/5000000000) (7014073/5000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (4746888289/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (149955189/312500000) := sin_encl2 _ (5415/2048) (iadd (4746888289/10000000000) (149955189/312500000) (imul_nn (238635843/500000000) (4772737477/10000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-25828571/10000000000) (25828571/10000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-1760314969/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-4386740297/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (4746888289/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (149955189/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-1663342453/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-65463557/400000000) := imul_px (-1663342453/10000000000) (-65463557/400000000) hp28 hc28 (by norm_num)
  have hi28 : (442737903/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (906844373/10000000000) := imul_nn (442737903/5000000000) (906844373/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (721045617/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (44011233/312500000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (2247492093/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (5154669401/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3115453/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29r : (96490282920214053031/2048000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (1544026360699090983/32768000000000000) := imul_nn (96490282920214053031/2048000000000000000) (1544026360699090983/32768000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (410501/131072) (411259/131072) hx29r (by norm_num)
  have hd29 := dtrig _ (1605/512) (379/131072) (by norm_num) hx29
  have hc29r : (-1999992873/2000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9999527749/10000000000) := cos_encl2 _ (1605/512) (isub (-1999992873/2000000000) (-9999527749/10000000000) (imul_py (-124997087/125000000) (-4999862577/5000000000) pt81.1 hd29.1 (by norm_num)) (imul_px (-39481/2000000000) (39481/2000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (39354737/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (12148061/1250000000) := sin_encl2 _ (1605/512) (iadd (39354737/10000000000) (12148061/1250000000) (imul_nn (68269469/10000000000) (17067439/2500000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-7228683/2500000000) (7228683/2500000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-1999992873/2000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9999527749/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (39354737/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (12148061/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-1856948077/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1832600113/10000000000) := imul_px (-1856948077/10000000000) (-1832600113/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (721249/1000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (14099/7812500) := imul_nn (721249/1000000000) (14099/7812500) hp29 hs29 (by norm_num)
  have hS29 : (-56795123/500000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-424240657/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (1125549169/2500000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (5172716121/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (3063089/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30r : (779693888969397212369/16384000000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (194946430324781438069/4096000000000000000) := imul_nn (779693888969397212369/16384000000000000000) (194946430324781438069/4096000000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (1890811/524288) (1893893/524288) hx30r (by norm_num)
  have hd30 := dtrig _ (231/64) (1541/524288) (by norm_num) hx30
  have hc30r : (-8938957597/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8912412647/10000000000) := cos_encl2 _ (231/64) (isub (-8938957597/10000000000) (-8912412647/10000000000) (imul_py (-22314261/25000000) (-2231416461/2500000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-13253197/10000000000) (13253197/10000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-907062897/2000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-280176607/625000000) := sin_encl2 _ (231/64) (iadd (-907062897/2000000000) (-280176607/625000000) (imul_py (-2254539919/5000000000) (-4509060359/10000000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-26234647/10000000000) (26234647/10000000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-8938957597/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-8912412647/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-907062897/2000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-280176607/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-163202421/1000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-200712431/1250000000) := imul_px (-163202421/1000000000) (-200712431/1250000000) hp30 hc30 (by norm_num)
  have hi30 : (-207008003/2500000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-80764559/1000000000) := imul_px (-207008003/2500000000) (-80764559/1000000000) hp30 hs30 (by norm_num)
  have hS30 : (-276792667/1000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-405988021/2000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (459270583/1250000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (4365070531/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have e1 := imul_nx (503520299/5000000000) (276792667/2000000000) hM hS30 (by norm_num)
  have e2 := imul_nn (6426003889/1250000000) (3817638361/625000000) hT hI30 (by norm_num)
  have e3 := icmul (-489607263/100000000) (-602137293/125000000) (((30:ℕ)):ℝ) (by positivity) hr30 (by norm_num)
  have hPR : (345434541/1000000000) ≤ PRe 30 σ t ∧ PRe 30 σ t ≤ (14295193671/10000000000) := iadd (345434541/1000000000) (14295193671/10000000000) (iadd (5241507171/1000000000) (62466177111/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3873272777/1000000000) (-14201217639/5000000000) hT hS30 (by norm_num)
  have f2 := imul_py (-1091267633/5000000000) (-911365063/5000000000) hM hI30 (by norm_num)
  have f3 := icmul (-621024009/250000000) (-242293677/100000000) (((30:ℕ)):ℝ) (by positivity) hi30 (by norm_num)
  have hPI : (-1585078743/1250000000) ≤ PIm 30 σ t ∧ PIm 30 σ t ≤ (-344734913/2500000000) := isub (-1585078743/1250000000) (-344734913/2500000000) (isub (-9227499411/2500000000) (-6554975003/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (129/256) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (39828873/500000000) (163202421/2000000000) hM hr30 (by norm_num)
  have u2 := imul_px (-231739799/200000000) (-2260076693/2000000000) hT hi30 (by norm_num)
  have hY := iadd (-1079041249/1000000000) (-65527321/62500000) u1 u2 (by norm_num)
  have v1 := imul_px (-2854697621/1250000000) (-5616640429/2500000000) hT hr30 (by norm_num)
  have v2 := imul_nx (400667929/10000000000) (207008003/5000000000) hM hi30 (by norm_num)
  have hYI := isub (-11625798487/5000000000) (-4573445929/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-129/512) (-127/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1960674262643/10000000000) (-1960174018777/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (136654377/1250000000) hT h2s (by norm_num)
  have g1 := imul_nx (314745033993/10000000000) (39998348307/1250000000) hw hr30 (by norm_num)
  have g2 := imul_px (-90523359/10000000000) (0) hwi hi30 (by norm_num)
  have hZ := iadd (157327255317/5000000000) (39998348307/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-89209301/5000000000) (0) hwi hr30 (by norm_num)
  have g4 := imul_nx (158312590189/10000000000) (81175052729/5000000000) hw hi30 (by norm_num)
  have hZI := isub (-8126426203/500000000) (-158312590189/10000000000) g3 g4 (by norm_num)
  have hPR2 : (9570571397/10000000000) ≤ PRe2 30 σ t ∧ PRe2 30 σ t ≤ (20579252101/10000000000) := PRe2_encl 30 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-339696649/2000000000) ≤ PIm2 30 σ t ∧ PIm2 30 σ t ≤ (9807101641/10000000000) := PIm2_encl 30 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9570571397/10000000000)^2 ≤ PRe2 30 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 30 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 30 σ t (1/2) (129/256) (57317/4096) (3063089/16777216) (9570571397/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp30.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (28645/2048) ≤ t) (h4 : t ≤ (114607/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28645/2048) ≤ t ∧ t ≤ (114607/8192) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp88 rp89 h1 h2
  have hx2r : (1985520098711295603/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39719759461267751119/4096000000000000000) := imul_nn (1985520098711295603/204800000000000000) (39719759461267751119/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (447183/131072) (447537/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (3495/1024) (177/131072) (by norm_num) hx2
  have hc2r : (-4818668271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9630084997/10000000000) := cos_encl2 _ (3495/1024) (isub (-4818668271/5000000000) (-9630084997/10000000000) (imul_py (-4816857581/5000000000) (-9633706377/10000000000) pt87.1 hd2.1 (by norm_num)) (imul_nx (-181069/500000000) (181069/500000000) pt87.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2694712621/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133434569/500000000) := sin_encl2 _ (3495/1024) (iadd (-2694712621/10000000000) (-133434569/500000000) (imul_py (-335212903/1250000000) (-2681700777/10000000000) pt87.2 hd2.1 (by norm_num)) (imul_nx (-13009397/10000000000) (13009397/10000000000) pt87.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4818668271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9630084997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2694712621/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-133434569/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3398100531/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-270908867/400000000) := imul_px (-3398100531/5000000000) (-270908867/400000000) hp2 hc2 (by norm_num)
  have hi2 : (-1900297733/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-375371639/2000000000) := imul_px (-1900297733/10000000000) (-375371639/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (1601899469/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (129091133/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1900297733/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-375371639/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp91 rp92 h1 h2
  have hx3r : (3146974900887131381/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125908658567487968393/8192000000000000000) := imul_nn (3146974900887131381/204800000000000000) (125908658567487968393/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2935715/1048576) (2939997/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2869/1024) (2141/1048576) (by norm_num) hx3
  have hc3r : (-9434903327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9421271641/10000000000) := cos_encl2 _ (2869/1024) (isub (-9434903327/10000000000) (-9421271641/10000000000) (imul_py (-9428097311/10000000000) (-9428077657/10000000000) pt90.1 hd3.1 (by norm_num)) (imul_px (-13293/19531250) (13293/19531250) pt90.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (828514109/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (83814107/250000000) := sin_encl2 _ (2869/1024) (iadd (828514109/2500000000) (83814107/250000000) (imul_nn (3333306883/10000000000) (3333313833/10000000000) pt90.2 hd3.1 (by norm_num)) (imul_nx (-19250447/10000000000) (19250447/10000000000) pt90.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9434903327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9421271641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (828514109/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (83814107/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-338994919/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2696443349/5000000000) := imul_px (-338994919/625000000) (-2696443349/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1897018953/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1927315573/10000000000) := imul_nn (1897018953/10000000000) (1927315573/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1110059883/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-2165608373/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-163939/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (25228689/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp94 rp95 h1 h2
  have hx4r : (3971040197425255191/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7943951892248461673/409600000000000000) := imul_nn (3971040197425255191/204800000000000000) (7943951892248461673/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (283167/524288) (285665/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1111/2048) (1249/524288) (by norm_num) hx4
  have hc4r : (8551984357/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1715321251/2000000000) := cos_encl2 _ (1111/2048) (isub (8551984357/10000000000) (1715321251/2000000000) (imul_nn (4282141577/5000000000) (4282153729/5000000000) pt93.1 hd4.1 (by norm_num)) (imul_px (-12298797/10000000000) (12298797/10000000000) pt93.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5142202057/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (64787773/125000000) := sin_encl2 _ (1111/2048) (iadd (5142202057/10000000000) (64787773/125000000) (imul_nn (5162604623/10000000000) (2581309637/5000000000) pt93.2 hd4.1 (by norm_num)) (imul_px (-10201283/5000000000) (10201283/5000000000) pt93.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8551984357/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1715321251/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5142202057/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (64787773/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2114965107/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (853029001/2000000000) := imul_nn (2114965107/5000000000) (853029001/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (2543404541/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (161094749/625000000) := imul_nn (2543404541/10000000000) (161094749/625000000) hp4 hs4 (by norm_num)
  have hS4 : (125613153/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (262442079/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2540125761/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1313986681/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp97 rp98 h1 h2
  have hx5r : (9220469800329613743/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18445285083043689893/819200000000000000) := imul_nn (9220469800329613743/409600000000000000) (18445285083043689893/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (479901/131072) (480611/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (469/128) (355/131072) (by norm_num) hx5
  have hc5r : (-8679408851/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8652345691/10000000000) := cos_encl2 _ (469/128) (isub (-8679408851/10000000000) (-8652345691/10000000000) (imul_py (-2166473291/2500000000) (-4332930689/5000000000) pt96.1 hd5.1 (by norm_num)) (imul_nx (-13515687/10000000000) (13515687/10000000000) pt96.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1253422753/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4966730689/10000000000) := sin_encl2 _ (469/128) (iadd (-1253422753/2500000000) (-4966730689/10000000000) (imul_py (-4990220003/10000000000) (-2495100849/5000000000) pt96.2 hd5.1 (by norm_num)) (imul_nx (-23471009/10000000000) (23471009/10000000000) pt96.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8679408851/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8652345691/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1253422753/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4966730689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-241076537/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3821096799/10000000000) := imul_px (-241076537/625000000) (-3821096799/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-445627867/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-21934351/100000000) := imul_px (-445627867/2000000000) (-21934351/100000000) hp5 hs5 (by norm_num)
  have hS5 : (-14432923/78125000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1721560167/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (155993213/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (217269131/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp100 rp101 h1 h2
  have hx6r : (10264989999202176209/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41069635497984339923/1638400000000000000) := imul_nn (10264989999202176209/409600000000000000) (41069635497984339923/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6513069/1048576) (6519379/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12727/2048) (3155/1048576) (by norm_num) hx6
  have hc6r : (9974207111/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1995678193/2000000000) := cos_encl2 _ (12727/2048) (isub (9974207111/10000000000) (1995678193/2000000000) (imul_nn (4988138229/5000000000) (4988160809/5000000000) pt99.1 hd6.1 (by norm_num)) (imul_nx (-2069347/10000000000) (2069347/10000000000) pt99.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-35888611/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-657734743/10000000000) := sin_encl2 _ (12727/2048) (iadd (-35888611/500000000) (-657734743/10000000000) (imul_py (-687755039/10000000000) (-171937981/2500000000) pt99.2 hd6.1 (by norm_num)) (imul_px (-30017181/10000000000) (30017181/10000000000) pt99.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9974207111/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1995678193/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-35888611/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-657734743/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (250959297/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (809050037/2000000000) := imul_nn (250959297/625000000) (809050037/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-290985613/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-132393199/5000000000) := imul_px (-290985613/10000000000) (-132393199/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (135495913/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1161845009/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21000813/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21218983/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp103 rp104 h1 h2
  have hx7r : (11148119243932537291/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55753731113221092957/2048000000000000000) := imul_nn (11148119243932537291/409600000000000000) (55753731113221092957/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2185273/1048576) (2192327/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4275/2048) (3527/1048576) (by norm_num) hx7
  have hc7r : (-993713157/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1227511159/2500000000) := cos_encl2 _ (4275/2048) (isub (-993713157/2000000000) (-1227511159/2500000000) (imul_py (-2469659591/5000000000) (-4939291239/10000000000) pt102.1 hd7.1 (by norm_num)) (imul_px (-29246603/10000000000) (29246603/10000000000) pt102.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (216958567/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8711619751/10000000000) := sin_encl2 _ (4275/2048) (iadd (216958567/250000000) (8711619751/10000000000) (imul_nn (8694956621/10000000000) (869500581/1000000000) pt102.2 hd7.1 (by norm_num)) (imul_nx (-16613941/10000000000) (16613941/10000000000) pt102.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-993713157/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1227511159/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (216958567/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8711619751/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1863721547/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1827822163/10000000000) := imul_px (-1863721547/10000000000) (-1827822163/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3230615659/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1633875261/5000000000) := imul_nn (3230615659/10000000000) (1633875261/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (304213061/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (99173571/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (406452059/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1718751193/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp106 rp107 h1 h2
  have hx8r : (11913120592278423829/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238318556767403079289/8192000000000000000) := imul_nn (11913120592278423829/409600000000000000) (238318556767403079289/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1035999/262144) (1037857/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8101/2048) (929/262144) (by norm_num) hx8
  have hc8r : (-6891913161/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-213760653/312500000) := cos_encl2 _ (8101/2048) (isub (-6891913161/10000000000) (-213760653/312500000) (imul_py (-6866148587/10000000000) (-686610547/1000000000) pt105.1 hd8.1 (by norm_num)) (imul_nx (-12882287/5000000000) (12882287/5000000000) pt105.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1823636519/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-226432349/312500000) := sin_encl2 _ (8101/2048) (iadd (-1823636519/2500000000) (-226432349/312500000) (imul_py (-7270213449/10000000000) (-1454033559/2000000000) pt105.2 hd8.1 (by norm_num)) (imul_nx (-24332627/10000000000) (24332627/10000000000) pt105.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6891913161/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-213760653/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1823636519/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-226432349/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2416948081/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2379453113/10000000000) := imul_px (-2416948081/10000000000) (-2379453113/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-511629753/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1260253349/5000000000) := imul_px (-511629753/2000000000) (-1260253349/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-105636751/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-941792629/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (693467707/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (114624461/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp109 rp110 h1 h2
  have hx9r : (3146974900888460509/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251817317134874280377/8192000000000000000) := imul_nn (3146974900888460509/102400000000000000) (251817317134874280377/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5871367/1048576) (5879033/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11475/2048) (3833/1048576) (by norm_num) hx9
  have hc9r : (7751692281/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (779772343/1000000000) := cos_encl2 _ (11475/2048) (isub (7751692281/10000000000) (779772343/1000000000) (imul_nn (7774681883/10000000000) (1943683457/2500000000) pt108.1 hd9.1 (by norm_num)) (imul_nx (-11494801/5000000000) (11494801/5000000000) pt108.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6317578467/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6260696399/10000000000) := sin_encl2 _ (11475/2048) (iadd (-6317578467/10000000000) (-6260696399/10000000000) (imul_py (-6289158443/10000000000) (-6289116423/10000000000) pt108.2 hd9.1 (by norm_num)) (imul_px (-3552503/1250000000) (3552503/1250000000) pt108.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7751692281/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (779772343/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6317578467/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6260696399/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1269960071/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1288514331/5000000000) := imul_nn (1269960071/5000000000) (1288514331/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2087863327/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1025690153/5000000000) := imul_px (-2087863327/10000000000) (-1025690153/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (213592561/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (173360851/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-69719781/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-567192309/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp112 rp113 h1 h2
  have hx10r : (1319150999775752719/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131946184876435429683/4096000000000000000) := imul_nn (1319150999775752719/40960000000000000) (131946184876435429683/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (828275/1048576) (836749/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (813/1024) (4237/1048576) (by norm_num) hx10
  have hc10r : (6981500207/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7039188151/10000000000) := cos_encl2 _ (813/1024) (isub (6981500207/10000000000) (7039188151/10000000000) (imul_nn (7010315563/10000000000) (1402074559/2000000000) pt111.1 hd10.1 (by norm_num)) (imul_px (-7203839/2500000000) (7203839/2500000000) pt111.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1420572221/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3579786603/5000000000) := sin_encl2 _ (813/1024) (iadd (1420572221/2000000000) (3579786603/5000000000) (imul_nn (3565594023/5000000000) (1426249253/2000000000) pt111.2 hd10.1 (by norm_num)) (imul_px (-28326941/10000000000) (28326941/10000000000) pt111.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6981500207/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7039188151/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1420572221/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3579786603/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2168383101/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (441211237/2000000000) := imul_nn (2168383101/10000000000) (441211237/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (551519141/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (560946107/2500000000) := imul_nn (551519141/2500000000) (560946107/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2595568223/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2899499589/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (50730059/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (110939981/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp115 rp116 h1 h2
  have hx11r : (6868771008928249693/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274815583529705134641/8192000000000000000) := imul_nn (6868771008928249693/204800000000000000) (274815583529705134641/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2226117/1048576) (2234427/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1089/512) (4155/1048576) (by norm_num) hx11
  have hc11r : (-5312914379/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5245566389/10000000000) := cos_encl2 _ (1089/512) (isub (-5312914379/10000000000) (-5245566389/10000000000) (imul_py (-1319815277/2500000000) (-263960983/500000000) pt114.1 hd11.1 (by norm_num)) (imul_px (-33653271/10000000000) (33653271/10000000000) pt114.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8471917209/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (16628559/19531250) := sin_encl2 _ (1089/512) (iadd (8471917209/10000000000) (16628559/19531250) (imul_nn (849283637/1000000000) (8492903047/10000000000) pt114.2 hd11.1 (by norm_num)) (imul_nx (-20919161/10000000000) (20919161/10000000000) pt114.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5312914379/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5245566389/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8471917209/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (16628559/19531250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1586970243/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1552243693/10000000000) := imul_px (-1586970243/10000000000) (-1552243693/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (100278819/400000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (317885381/1250000000) := imul_nn (100278819/400000000) (317885381/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (50429899/500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (168406987/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3318651419/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1826241429/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp118 rp119 h1 h2
  have hx12r : (14236030196630083927/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284787696412355660051/8192000000000000000) := imul_nn (14236030196630083927/409600000000000000) (284787696412355660051/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3502247/1048576) (3511129/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6849/2048) (4441/1048576) (by norm_num) hx12
  have hc12r : (-49019497/50000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-305836363/312500000) := cos_encl2 _ (6849/2048) (isub (-49019497/50000000) (-305836363/312500000) (imul_py (-1959075087/2000000000) (-9795287581/10000000000) pt117.1 hd12.1 (by norm_num)) (imul_nx (-1704793/2000000000) (1704793/2000000000) pt117.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-82164051/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1971111149/10000000000) := sin_encl2 _ (6849/2048) (iadd (-82164051/400000000) (-1971111149/10000000000) (imul_py (-1006307619/5000000000) (-1006298593/5000000000) pt117.2 hd12.1 (by norm_num)) (imul_nx (-41486037/10000000000) (41486037/10000000000) pt117.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-49019497/50000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-305836363/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-82164051/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1971111149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-70070127/250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1385438059/5000000000) := imul_px (-70070127/250000000) (-1385438059/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-36702523/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-34879411/625000000) := imul_px (-36702523/625000000) (-34879411/625000000) hp12 hs12 (by norm_num)
  have hS12 : (-17942071/100000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-711810111/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2731411051/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1547206141/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp121 rp122 h1 h2
  have hx13r : (14694594868891771671/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29396115101069671501/819200000000000000) := imul_nn (14694594868891771671/409600000000000000) (29396115101069671501/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1169043/262144) (1171309/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (4571/1024) (1133/262144) (by norm_num) hx13
  have hc13r : (-2501607023/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-302224841/1250000000) := cos_encl2 _ (4571/1024) (isub (-2501607023/10000000000) (-302224841/1250000000) (imul_py (-2459714363/10000000000) (-614922847/2500000000) pt120.1 hd13.1 (by norm_num)) (imul_nx (-2094633/500000000) (2094633/500000000) pt120.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9703401787/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4841024613/5000000000) := sin_encl2 _ (4571/1024) (iadd (-9703401787/10000000000) (-4841024613/5000000000) (imul_py (-9692770773/10000000000) (-121158503/125000000) pt120.2 hd13.1 (by norm_num)) (imul_nx (-5315507/5000000000) (5315507/5000000000) pt120.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2501607023/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-302224841/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9703401787/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4841024613/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-686904383/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-657272651/10000000000) := imul_px (-686904383/10000000000) (-657272651/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2664410977/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2632041323/10000000000) := imul_px (-2664410977/10000000000) (-2632041323/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2481111483/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2080892873/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (33500037/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (462370959/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp124 rp125 h1 h2
  have hx14r : (188989493017005491/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37806805421914791533/1024000000000000000) := imul_nn (188989493017005491/5120000000000000) (37806805421914791533/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5763057/1048576) (5772303/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11265/2048) (4623/1048576) (by norm_num) hx14
  have hc14r : (7058982151/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7121232779/10000000000) := cos_encl2 _ (11265/2048) (isub (7058982151/10000000000) (7121232779/10000000000) (imul_nn (709007301/1000000000) (44313387/62500000) pt123.1 hd14.1 (by norm_num)) (imul_nx (-31090859/10000000000) (31090859/10000000000) pt123.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-708320139/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7020614299/10000000000) := sin_encl2 _ (11265/2048) (iadd (-708320139/1000000000) (-7020614299/10000000000) (imul_py (-3525971057/5000000000) (-282074943/400000000) pt123.2 hd14.1 (by norm_num)) (imul_px (-7814819/2500000000) (7814819/2500000000) pt123.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7058982151/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7121232779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-708320139/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7020614299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (14784739/80000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (58865981/312500000) := imul_nn (14784739/80000000) (58865981/312500000) hp14 hc14 (by norm_num)
  have hi14 : (-1873651313/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-367609479/2000000000) := imul_px (-1873651313/10000000000) (-367609479/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-158254777/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-197181481/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1806651239/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-343919109/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp127 rp128 h1 h2
  have hx15r : (15514419602109181559/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1212349646085247813/32000000000000000) := imul_nn (15514419602109181559/409600000000000000) (1212349646085247813/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (93027/524288) (97949/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (373/2048) (2461/524288) (by norm_num) hx15
  have hc15r : (4912996499/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9843105183/10000000000) := cos_encl2 _ (373/2048) (isub (4912996499/5000000000) (9843105183/10000000000) (imul_nn (9834494917/10000000000) (38416419/39062500) pt126.1 hd15.1 (by norm_num)) (imul_px (-8501919/10000000000) (8501919/10000000000) pt126.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (220631667/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1857400253/10000000000) := sin_encl2 _ (373/2048) (iadd (220631667/1250000000) (1857400253/10000000000) (imul_nn (1811216817/10000000000) (452809193/2500000000) pt126.2 hd15.1 (by norm_num)) (imul_px (-46163481/10000000000) (46163481/10000000000) pt126.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4912996499/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9843105183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (220631667/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1857400253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2483947071/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2514737549/10000000000) := imul_nn (2483947071/10000000000) (2514737549/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (223096997/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (474532587/10000000000) := imul_nn (223096997/5000000000) (474532587/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1850927963/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (579389017/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-272091449/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-901143849/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp130 rp131 h1 h2
  have hx16r : (7942080394853162909/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79439518922459288583/2048000000000000000) := imul_nn (7942080394853162909/204800000000000000) (79439518922459288583/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1132669/1048576) (1142659/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1111/1024) (4995/1048576) (by norm_num) hx16
  have hc16r : (4627295629/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1177899071/2500000000) := cos_encl2 _ (1111/1024) (isub (4627295629/10000000000) (1177899071/2500000000) (imul_nn (2334709733/5000000000) (4669472447/10000000000) pt129.1 hd16.1 (by norm_num)) (imul_px (-42123837/10000000000) (42123837/10000000000) pt129.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (34455109/39062500) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (277034227/312500000) := sin_encl2 _ (1111/1024) (iadd (34455109/39062500) (277034227/312500000) (imul_nn (4421375709/5000000000) (35371407/40000000) pt129.2 hd16.1 (by norm_num)) (imul_px (-11121757/5000000000) (11121757/5000000000) pt129.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4627295629/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1177899071/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (34455109/39062500) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (277034227/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1132034807/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1165211597/10000000000) := imul_nn (1132034807/10000000000) (1165211597/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (86314969/400000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2192401723/10000000000) := imul_nn (86314969/400000000) (2192401723/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (298296277/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (696553533/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (39870849/500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (645628937/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp133 rp134 h1 h2
  have hx17r : (4057869812023169051/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324706081722353320377/8192000000000000000) := imul_nn (4057869812023169051/102400000000000000) (324706081722353320377/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2022013/1048576) (2032003/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3959/2048) (4995/1048576) (by norm_num) hx17
  have hc17r : (-3588887651/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-69995207/200000000) := cos_encl2 _ (3959/2048) (isub (-3588887651/10000000000) (-69995207/200000000) (imul_py (-886086027/2500000000) (-3544303893/10000000000) pt132.1 hd17.1 (by norm_num)) (imul_px (-44543543/10000000000) (44543543/10000000000) pt132.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9333818837/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (936769263/1000000000) := sin_encl2 _ (3959/2048) (iadd (9333818837/10000000000) (936769263/1000000000) (imul_nn (4675351343/5000000000) (9350808781/10000000000) pt132.2 hd17.1 (by norm_num)) (imul_nx (-16883849/10000000000) (16883849/10000000000) pt132.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3588887651/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-69995207/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9333818837/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (936769263/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-34434139/400000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-83023439/1000000000) := imul_px (-34434139/400000000) (-83023439/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (2214225151/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1123497241/5000000000) := imul_nn (2214225151/10000000000) (1123497241/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (424421859/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (106101331/400000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (3011642131/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (884563089/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp136 rp137 h1 h2
  have hx18r : (2069867475122717287/51200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16562841802865417771/409600000000000000) := imul_nn (2069867475122717287/51200000000000000) (16562841802865417771/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2860497/1048576) (2870831/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5597/2048) (5167/1048576) (by norm_num) hx18
  have hc18r : (-2299008603/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9156758089/10000000000) := cos_encl2 _ (5597/2048) (isub (-2299008603/2500000000) (-9156758089/10000000000) (imul_py (-2294112989/2500000000) (-1835268109/2000000000) pt135.1 hd18.1 (by norm_num)) (imul_px (-2447807/1250000000) (2447807/1250000000) pt135.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (982185069/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4019224941/10000000000) := sin_encl2 _ (5597/2048) (iadd (982185069/2500000000) (4019224941/10000000000) (imul_nn (993489621/2500000000) (3974006733/10000000000) pt135.2 hd18.1 (by norm_num)) (imul_nx (-1413069/312500000) (1413069/312500000) pt135.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2299008603/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9156758089/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (982185069/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4019224941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1071596361/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1055038759/5000000000) := imul_px (-1071596361/5000000000) (-1055038759/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (452668207/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (468352621/5000000000) := imul_nn (452668207/5000000000) (468352621/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (-21083427/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (542455757/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (783395709/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2237478799/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp139 rp140 h1 h2
  have hx19r : (16868690911639143771/409600000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42181664760678859619/1024000000000000000) := imul_nn (16868690911639143771/409600000000000000) (42181664760678859619/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (913365/262144) (916011/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3573/1024) (1323/262144) (by norm_num) hx19
  have hc19r : (-9418902417/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-58652457/62500000) := cos_encl2 _ (3573/1024) (isub (-9418902417/10000000000) (-58652457/62500000) (imul_py (-2350426909/2500000000) (-9401587901/10000000000) pt138.1 hd19.1 (by norm_num)) (imul_nx (-17194781/10000000000) (17194781/10000000000) pt138.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-690896969/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-167977177/500000000) := sin_encl2 _ (3573/1024) (iadd (-690896969/2000000000) (-167977177/500000000) (imul_py (-212939743/625000000) (-3406992497/10000000000) pt138.2 hd19.1 (by norm_num)) (imul_nx (-47448957/10000000000) (47448957/10000000000) pt138.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9418902417/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-58652457/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-690896969/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-167977177/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1068067439/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-210396649/1000000000) := imul_px (-1068067439/5000000000) (-210396649/1000000000) hp19 hc19 (by norm_num)
  have hi19 : (-391725343/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-753204489/10000000000) := imul_px (-391725343/5000000000) (-753204489/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-431443661/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1561510733/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3133527859/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3721753109/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp142 rp143 h1 h2
  have hx20r : (17162550195185417721/409600000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343331888675304934409/8192000000000000000) := imul_nn (17162550195185417721/409600000000000000) (343331888675304934409/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4405653/1048576) (4416107/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8615/2048) (5227/1048576) (by norm_num) hx20
  have hc20r : (-977816503/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4801810779/10000000000) := cos_encl2 _ (8615/2048) (isub (-977816503/2000000000) (-4801810779/10000000000) (imul_py (-4845476749/10000000000) (-969083309/2000000000) pt141.1 hd20.1 (by norm_num)) (imul_nx (-21802883/5000000000) (21802883/5000000000) pt141.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8771802549/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8723385857/10000000000) := sin_encl2 _ (8615/2048) (iadd (-8771802549/10000000000) (-8723385857/10000000000) (imul_py (-4373824273/5000000000) (-437376993/500000000) pt141.2 hd20.1 (by norm_num)) (imul_nx (-24154003/10000000000) (24154003/10000000000) pt141.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-977816503/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4801810779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8771802549/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8723385857/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-216102883/2000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1048879193/10000000000) := imul_px (-216102883/2000000000) (-1048879193/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-969308563/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-952742449/5000000000) := imul_px (-969308563/5000000000) (-952742449/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-40471659/125000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1305194963/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1194910733/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1816268211/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp145 rp146 h1 h2
  have hx21r : (17442069045712093649/409600000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2180772393876694639/51200000000000000) := imul_nn (17442069045712093649/409600000000000000) (2180772393876694639/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1280327/262144) (1283001/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (10013/2048) (1337/262144) (by norm_num) hx21
  have hc21r : (1708289291/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (904363793/5000000000) := cos_encl2 _ (10013/2048) (isub (1708289291/10000000000) (904363793/5000000000) (imul_nn (879248501/5000000000) (14068159/80000000) pt144.1 hd21.1 (by norm_num)) (imul_nx (-50207711/10000000000) (50207711/10000000000) pt144.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2463283769/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1967013851/2000000000) := sin_encl2 _ (10013/2048) (iadd (-2463283769/2500000000) (-1967013851/2000000000) (imul_py (-1230520773/1250000000) (-9844038147/10000000000) pt144.2 hd21.1 (by norm_num)) (imul_px (-2242223/2500000000) (2242223/2500000000) pt144.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1708289291/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (904363793/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2463283769/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1967013851/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (14560677/400000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (195015399/5000000000) := imul_nn (14560677/400000000) (195015399/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2124712513/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2095740863/10000000000) := imul_px (-2124712513/10000000000) (-2095740863/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-574743159/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-277544891/1250000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-46490089/500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-69868163/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp148 rp149 h1 h2
  have hx22r : (17708582215284389917/409600000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354255102452139324291/8192000000000000000) := imul_nn (17708582215284389917/409600000000000000) (354255102452139324291/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2901791/524288) (2907361/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5673/1024) (2785/524288) (by norm_num) hx22
  have hc22r : (7327389251/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7399375511/10000000000) := cos_encl2 _ (5673/1024) (isub (7327389251/10000000000) (7399375511/10000000000) (imul_nn (7363330437/10000000000) (294537373/400000000) pt147.1 hd22.1 (by norm_num)) (imul_nx (-17970593/5000000000) (17970593/5000000000) pt147.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3402597023/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6726869959/10000000000) := sin_encl2 _ (5673/1024) (iadd (-3402597023/5000000000) (-6726869959/10000000000) (imul_py (-6766079733/10000000000) (-422874017/625000000) pt147.2 hd22.1 (by norm_num)) (imul_px (-39114313/10000000000) (39114313/10000000000) pt147.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7327389251/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7399375511/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3402597023/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6726869959/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1524930307/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (194827499/1250000000) := imul_nn (1524930307/10000000000) (194827499/1250000000) hp22 hc22 (by norm_num)
  have hi22 : (-1433460361/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-699976999/5000000000) := imul_px (-1433460361/10000000000) (-699976999/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-84299093/625000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-5169837/78125000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2363262141/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-33588533/200000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (863927/4194304) := rpow_mid 23 (by norm_num) rp151 rp152 h1 h2
  have hx23r : (8981623181526346087/204800000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359349585605094896529/8192000000000000000) := imul_nn (8981623181526346087/204800000000000000) (359349585605094896529/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1613871/262144) (1616593/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12619/2048) (1361/262144) (by norm_num) hx23
  have hc23r : (9919772037/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4966248751/5000000000) := cos_encl2 _ (12619/2048) (isub (9919772037/10000000000) (4966248751/5000000000) (imul_nn (9926067879/10000000000) (496310083/500000000) pt150.1 hd23.1 (by norm_num)) (imul_nx (-3147921/5000000000) (3147921/5000000000) pt150.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1264185133/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-58054951/500000000) := sin_encl2 _ (12619/2048) (iadd (-1264185133/10000000000) (-58054951/500000000) (imul_py (-1212650249/10000000000) (-75789619/625000000) pt150.2 hd23.1 (by norm_num)) (imul_px (-12883721/2500000000) (12883721/2500000000) pt150.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9919772037/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4966248751/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1264185133/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-58054951/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (2018361743/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (2045858567/10000000000) := imul_nn (2018361743/10000000000) (2045858567/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-260392111/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-118123573/5000000000) := imul_px (-260392111/10000000000) (-118123573/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (133915251/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1384119431/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-655913563/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-478918449/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1691193/8388608) := rpow_mid 24 (by norm_num) rp154 rp155 h1 h2
  have hx24r : (18207070394057968729/409600000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (364227215334789849701/8192000000000000000) := imul_nn (18207070394057968729/409600000000000000) (364227215334789849701/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (61371/131072) (62789/131072) hx24r (by norm_num)
  have hd24 := dtrig _ (485/1024) (709/131072) (by norm_num) hx24
  have hc24r : (4437184317/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4461922163/5000000000) := cos_encl2 _ (485/1024) (isub (4437184317/5000000000) (4461922163/5000000000) (imul_nn (4449520691/5000000000) (4449585789/5000000000) pt153.1 hd24.1 (by norm_num)) (imul_px (-6168187/2500000000) (6168187/2500000000) pt153.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4513017409/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (921871933/2000000000) := sin_encl2 _ (485/1024) (iadd (4513017409/10000000000) (921871933/2000000000) (imul_nn (4561155171/10000000000) (4561221903/10000000000) pt153.2 hd24.1 (by norm_num)) (imul_px (-24068881/5000000000) (24068881/5000000000) pt153.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4437184317/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4461922163/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4513017409/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (921871933/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1767049339/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (179909981/1000000000) := imul_nn (1767049339/10000000000) (179909981/1000000000) hp24 hc24 (by norm_num)
  have hi24 : (898624427/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (464637089/5000000000) := imul_nn (898624427/10000000000) (464637089/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (1218312797/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3183219241/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-69001193/400000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-493199809/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3313519/16777216) := rpow_mid 25 (by norm_num) rp157 rp158 h1 h2
  have hx25r : (2305117450083063703/51200000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368905701660772829093/8192000000000000000) := imul_nn (2305117450083063703/51200000000000000) (368905701660772829093/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1090019/1048576) (1101341/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (535/512) (5661/1048576) (by norm_num) hx25
  have hc25r : (310808051/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5066387971/10000000000) := cos_encl2 _ (535/512) (isub (310808051/625000000) (5066387971/10000000000) (imul_nn (627452727/1250000000) (5019694971/10000000000) pt156.1 hd25.1 (by norm_num)) (imul_px (-46693/10000000) (46693/10000000) pt156.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (107770339/125000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8675953323/10000000000) := sin_encl2 _ (535/512) (iadd (107770339/125000000) (8675953323/10000000000) (imul_nn (10810909/12500000) (8648853243/10000000000) pt156.2 hd25.1 (by norm_num)) (imul_px (-338751/125000000) (338751/125000000) pt156.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (310808051/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5066387971/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (107770339/125000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8675953323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (96988559/1000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (500308657/5000000000) := imul_nn (96988559/1000000000) (500308657/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (336300487/2000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (428377631/2500000000) := imul_nn (336300487/2000000000) (428377631/2500000000) hp25 hs25 (by norm_num)
  have hS25 : (212906949/625000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (836767311/2000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-4352739/1000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (363555453/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3248675/16777216) := rpow_mid 26 (by norm_num) rp160 rp161 h1 h2
  have hx26r : (18665635066319656473/409600000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373400669933131019267/8192000000000000000) := imul_nn (18665635066319656473/409600000000000000) (373400669933131019267/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1664797/1048576) (1676515/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3263/2048) (5859/1048576) (by norm_num) hx26
  have hc26r : (-280496703/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-168769837/10000000000) := cos_encl2 _ (3263/2048) (isub (-280496703/10000000000) (-168769837/10000000000) (imul_py (-14039689/625000000) (-56157879/2500000000) pt159.1 hd26.1 (by norm_num)) (imul_px (-55861679/10000000000) (55861679/10000000000) pt159.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (2499016351/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9998731803/10000000000) := sin_encl2 _ (3263/2048) (iadd (2499016351/2500000000) (9998731803/10000000000) (imul_nn (999732057/1000000000) (9997476637/10000000000) pt159.2 hd26.1 (by norm_num)) (imul_nx (-627583/5000000000) (627583/5000000000) pt159.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-280496703/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-168769837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (2499016351/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9998731803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-27157147/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-8066653/2500000000) := imul_px (-27157147/5000000000) (-8066653/2500000000) hp26 hc26 (by norm_num)
  have hi26 : (1911118593/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (619557/3200000) := imul_nn (1911118593/10000000000) (619557/3200000) hp26 hs26 (by norm_num)
  have hS26 : (335219689/1000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4151569943/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1867591203/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2663226531/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3187477/16777216) := rpow_mid 27 (by norm_num) rp163 rp164 h1 h2
  have hx27r : (2360231175666673367/51200000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (377725975702261280003/8192000000000000000) := imul_nn (2360231175666673367/51200000000000000) (377725975702261280003/8192000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (554687/262144) (557633/262144) hx27r (by norm_num)
  have hd27 := dtrig _ (4345/2048) (1473/262144) (by norm_num) hx27
  have hc27r : (-66018121/125000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1037121139/2000000000) := cos_encl2 _ (4345/2048) (isub (-66018121/125000000) (-1037121139/2000000000) (imul_py (-5233568999/10000000000) (-654185797/1250000000) pt162.1 hd27.1 (by norm_num)) (imul_px (-47880681/10000000000) (47880681/10000000000) pt162.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (1061449201/1250000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1710108699/2000000000) := sin_encl2 _ (4345/2048) (iadd (1061449201/1250000000) (1710108699/2000000000) (imul_nn (852100129/1000000000) (8521135813/10000000000) pt162.2 hd27.1 (by norm_num)) (imul_nx (-14703841/5000000000) (14703841/5000000000) pt162.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-66018121/125000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1037121139/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (1061449201/1250000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (1710108699/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-250853589/2500000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-97260119/1000000000) := imul_px (-250853589/2500000000) (-97260119/1000000000) hp27 hc27 (by norm_num)
  have hi27 : (1592665261/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (406126093/2500000000) := imul_nn (1592665261/10000000000) (406126093/2500000000) hp27 hs27 (by norm_num)
  have hS27 : (1174391267/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3178968753/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (216266029/625000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4287730903/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (782399/4194304) := rpow_mid 28 (by norm_num) rp166 rp167 h1 h2
  have hx28r : (9545099819394162041/204800000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (47736745287219093891/1024000000000000000) := imul_nn (9545099819394162041/204800000000000000) (47736745287219093891/1024000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (688031/262144) (691041/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (5387/2048) (1505/262144) (by norm_num) hx28
  have hc28r : (-1749912643/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1086655429/1250000000) := cos_encl2 _ (5387/2048) (isub (-1749912643/2000000000) (-1086655429/1250000000) (imul_py (-872147519/1000000000) (-8721331457/10000000000) pt165.1 hd28.1 (by norm_num)) (imul_px (-1123521/400000000) (1123521/400000000) pt165.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (242113913/500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (617812619/1250000000) := sin_encl2 _ (5387/2048) (iadd (242113913/500000000) (617812619/1250000000) (imul_nn (4892349291/10000000000) (4892429921/10000000000) pt165.2 hd28.1 (by norm_num)) (imul_nx (-50071031/10000000000) (50071031/10000000000) pt165.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-1749912643/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1086655429/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (242113913/500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (617812619/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-163213003/1000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-320130151/2000000000) := imul_px (-163213003/1000000000) (-320130151/2000000000) hp28 hc28 (by norm_num)
  have hi28 : (178317711/2000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (460983253/5000000000) := imul_nn (178317711/2000000000) (460983253/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (89581563/1250000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (789158999/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (4351845019/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (5209697409/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3074743/16777216) := rpow_mid 29 (by norm_num) rp169 rp170 h1 h2
  have hx29r : (2411404726248386239/51200000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (3087325385498904693/65536000000000000) := imul_nn (2411404726248386239/51200000000000000) (3087325385498904693/65536000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (1633391/524288) (1639313/524288) hx29r (by norm_num)
  have hd29 := dtrig _ (799/256) (2961/524288) (by norm_num) hx29
  have hc29r : (-9999056677/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9996581973/10000000000) := cos_encl2 _ (799/256) (isub (-9999056677/10000000000) (-9996581973/10000000000) (imul_py (-9997899049/10000000000) (-9997739601/10000000000) pt168.1 hd29.1 (by norm_num)) (imul_px (-289407/2500000000) (289407/2500000000) pt168.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (74253341/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (16339963/625000000) := sin_encl2 _ (799/256) (iadd (74253341/5000000000) (16339963/625000000) (imul_nn (20497141/1000000000) (5124367/250000000) pt168.2 hd29.1 (by norm_num)) (imul_nx (-7058091/1250000000) (7058091/1250000000) pt168.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-9999056677/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9996581973/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (74253341/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (16339963/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-916258381/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-45202997/250000000) := imul_px (-916258381/5000000000) (-45202997/250000000) hp29 hc29 (by norm_num)
  have hi29 : (26860969/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (4791373/1000000000) := imul_nn (26860969/10000000000) (4791373/1000000000) hp29 hs29 (by norm_num)
  have hS29 : (-557932129/5000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-114900941/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (1094676497/2500000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (5257611139/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (745691/4194304) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1511331/8388608) := rpow_mid 30 (by norm_num) rp172 rp173 h1 h2
  have hx30r : (19485459799537066361/409600000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (389801028320257973599/8192000000000000000) := imul_nn (19485459799537066361/409600000000000000) (389801028320257973599/8192000000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (3763951/1048576) (3775761/1048576) hx30r (by norm_num)
  have hd30 := dtrig _ (7363/2048) (5905/1048576) (by norm_num) hx30
  have hc30r : (-2253333769/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8963835811/10000000000) := cos_encl2 _ (7363/2048) (isub (-2253333769/2500000000) (-8963835811/10000000000) (imul_py (-8988656709/10000000000) (-4494257089/5000000000) pt171.1 hd30.1 (by norm_num)) (imul_nx (-24678367/10000000000) (24678367/10000000000) pt171.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-886572357/2000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-433155401/1000000000) := sin_encl2 _ (7363/2048) (iadd (-886572357/2000000000) (-433155401/1000000000) (imul_py (-2191121321/5000000000) (-4382173153/10000000000) pt171.2 hd30.1 (by norm_num)) (imul_nx (-50619143/10000000000) (50619143/10000000000) pt171.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-2253333769/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-8963835811/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-886572357/2000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-433155401/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-1623884763/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-159364979/1000000000) := imul_px (-1623884763/10000000000) (-159364979/1000000000) hp30 hc30 (by norm_num)
  have hi30 : (-798645191/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-770092211/10000000000) := imul_px (-798645191/10000000000) (-770092211/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-2739749021/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-227931459/1250000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (3580060797/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (280469933/625000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2933509/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2973129/16777216) := rpow_mid 31 (by norm_num) rp175 rp176 h1 h2
  have hx31r : (19673312694489976071/409600000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (12298717860766640723/256000000000000000) := imul_nn (19673312694489976071/409600000000000000) (12298717860766640723/256000000000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (4244471/1048576) (4256777/1048576) hx31r (by norm_num)
  have hd31 := dtrig _ (4151/1024) (6153/1048576) (by norm_num) hx31
  have hc31r : (-6167123741/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3037105247/5000000000) := cos_encl2 _ (4151/1024) (isub (-6167123741/10000000000) (-3037105247/5000000000) (imul_py (-6120719807/10000000000) (-1530153607/2500000000) pt174.1 hd31.1 (by norm_num)) (imul_nx (-23201967/5000000000) (23201967/5000000000) pt174.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-198598417/250000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3935984137/5000000000) := sin_encl2 _ (4151/1024) (iadd (-198598417/250000000) (-3935984137/5000000000) (imul_py (-988502569/1250000000) (-3953942201/5000000000) pt174.2 hd31.1 (by norm_num)) (imul_nx (-1122379/312500000) (1122379/312500000) pt174.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-6167123741/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3037105247/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-198598417/250000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3935984137/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-109289017/1000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-265520083/2500000000) := imul_px (-109289017/1000000000) (-265520083/2500000000) hp31 hc31 (by norm_num)
  have hi31 : (-703881637/5000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-27528393/200000000) := imul_px (-703881637/5000000000) (-27528393/200000000) hp31 hs31 (by norm_num)
  have hS31 : (-3832639191/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-721383001/2500000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (2172297523/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (1555549639/5000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2886593/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1462971/8388608) := rpow_mid 32 (by norm_num) rp178 rp179 h1 h2
  have hx32r : (19855200987134204891/409600000000000000) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (397197594612271687803/8192000000000000000) := imul_nn (19855200987134204891/409600000000000000) (397197594612271687803/8192000000000000000) hT hL32 (by norm_num)
  have hx32 := ared 7 (36801/8192) (36895/8192) hx32r (by norm_num)
  have hd32 := dtrig _ (2303/512) (47/8192) (by norm_num) hx32
  have hc32r : (-2183106501/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-129434449/625000000) := cos_encl2 _ (2303/512) (isub (-2183106501/10000000000) (-129434449/625000000) (imul_py (-2127046347/10000000000) (-1063505669/5000000000) pt177.1 hd32.1 (by norm_num)) (imul_nx (-28030077/5000000000) (28030077/5000000000) pt177.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32r : (-4891684471/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9758801097/10000000000) := sin_encl2 _ (2303/512) (iadd (-4891684471/5000000000) (-9758801097/10000000000) (imul_py (-9771165429/10000000000) (-977100461/1000000000) pt177.2 hd32.1 (by norm_num)) (imul_nx (-12203513/10000000000) (12203513/10000000000) pt177.1 hd32.2 (by norm_num)) (by norm_num))
  have hc32 : (-2183106501/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-129434449/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc32r; exact hc32r
  have hs32 : (-4891684471/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-9758801097/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs32r; exact hs32r
  have hr32 : (-380733193/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-69593/1953125) := imul_px (-380733193/10000000000) (-69593/1953125) hp32 hc32 (by norm_num)
  have hi32 : (-1706216937/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1679044183/10000000000) := imul_px (-1706216937/10000000000) (-1679044183/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-131667887/312500000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-810462041/2500000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (233040293/5000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (286411019/2000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2841837/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2880923/16777216) := rpow_mid 33 (by norm_num) rp181 rp182 h1 h2
  have hx33r : (5007872954909008207/102400000000000000) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (400724242097092363481/8192000000000000000) := imul_nn (5007872954909008207/102400000000000000) (400724242097092363481/8192000000000000000) hT hL33 (by norm_num)
  have hx33 := ared 7 (645229/131072) (646803/131072) hx33r (by norm_num)
  have hd33 := dtrig _ (5047/1024) (787/131072) (by norm_num) hx33
  have hc33r : (2087704997/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2205031561/10000000000) := cos_encl2 _ (5047/1024) (isub (2087704997/10000000000) (2205031561/10000000000) (imul_nn (2146348933/10000000000) (17171101/80000000) pt180.1 hd33.1 (by norm_num)) (imul_nx (-1832623/312500000) (1832623/312500000) pt180.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33r : (-9779822673/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9753871357/10000000000) := sin_encl2 _ (5047/1024) (iadd (-9779822673/10000000000) (-9753871357/10000000000) (imul_py (-1953387009/2000000000) (-1953351797/2000000000) pt180.2 hd33.1 (by norm_num)) (imul_px (-3221907/2500000000) (3221907/2500000000) pt180.1 hd33.2 (by norm_num)) (by norm_num))
  have hc33 : (2087704997/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (2205031561/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc33r; exact hc33r
  have hs33 : (-9779822673/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-9753871357/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs33r; exact hs33r
  have hr33 : (88407357/2500000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (5916251/156250000) := imul_nn (88407357/2500000000) (5916251/156250000) hp33 hc33 (by norm_num)
  have hi33 : (-335871173/2000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-826087967/5000000000) := imul_px (-335871173/2000000000) (-826087967/5000000000) hp33 hs33 (by norm_num)
  have hS33 : (-964935739/2500000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-28632081/100000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (-1213275279/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (-220120839/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (349885/2097152) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2837909/16777216) := rpow_mid 34 (by norm_num) rp184 rp185 h1 h2
  have hx34r : (20202519445520555277/409600000000000000) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (80829120128957593691/1638400000000000000) := imul_nn (20202519445520555277/409600000000000000) (80829120128957593691/1638400000000000000) hT hL34 (by norm_num)
  have hx34 := ared 7 (5599663/1048576) (5612113/1048576) hx34r (by norm_num)
  have hd34 := dtrig _ (10949/2048) (6225/1048576) (by norm_num) hx34
  have hc34r : (1174837799/2000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5969965769/10000000000) := cos_encl2 _ (10949/2048) (isub (1174837799/2000000000) (5969965769/10000000000) (imul_nn (2961012601/5000000000) (2961064781/5000000000) pt183.1 hd34.1 (by norm_num)) (imul_nx (-47836207/10000000000) (47836207/10000000000) pt183.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34r : (-404648619/500000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-250703609/312500000) := sin_encl2 _ (10949/2048) (iadd (-404648619/500000000) (-250703609/312500000) (imul_py (-8057814931/10000000000) (-8057672937/10000000000) pt183.2 hd34.1 (by norm_num)) (imul_px (-35157449/10000000000) (35157449/10000000000) pt183.1 hd34.2 (by norm_num)) (by norm_num))
  have hc34 : (1174837799/2000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (5969965769/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc34r; exact hc34r
  have hs34 : (-404648619/500000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-250703609/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs34r; exact hs34r
  have hr34 : (122504867/1250000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (1009834981/10000000000) := imul_nn (122504867/1250000000) (1009834981/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-1368946979/10000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-267692359/2000000000) := imul_px (-1368946979/10000000000) (-267692359/2000000000) hp34 hs34 (by norm_num)
  have hS34 : (-143985201/500000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-1853373119/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (-1291111129/5000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (-779291317/5000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (2758179/16777216) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (2796757/16777216) := rpow_mid 35 (by norm_num) rp187 rp188 h1 h2
  have hx35r : (4073717808853483197/81920000000000000) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (203733887641610437513/4096000000000000000) := imul_nn (4073717808853483197/81920000000000000) (203733887641610437513/4096000000000000000) hT hL35 (by norm_num)
  have hx35 := ared 7 (376537/65536) (377319/65536) hx35r (by norm_num)
  have hd35 := dtrig _ (11779/2048) (391/65536) (by norm_num) hx35
  have hc35r : (2147239359/2500000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4324805003/5000000000) := cos_encl2 _ (11779/2048) (isub (2147239359/2500000000) (4324805003/5000000000) (imul_nn (4309603509/5000000000) (1077420053/1250000000) pt186.1 hd35.1 (by norm_num)) (imul_nx (-15124791/5000000000) (15124791/5000000000) pt186.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35r : (-1280398729/2500000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5018655251/10000000000) := sin_encl2 _ (11779/2048) (iadd (-1280398729/2500000000) (-5018655251/10000000000) (imul_py (-5070170203/10000000000) (-1267519991/2500000000) pt186.2 hd35.1 (by norm_num)) (imul_px (-51424713/10000000000) (51424713/10000000000) pt186.1 hd35.2 (by norm_num)) (by norm_num))
  have hc35 : (2147239359/2500000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (4324805003/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc35r; exact hc35r
  have hs35 : (-1280398729/2500000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-5018655251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs35r; exact hs35r
  have hr35 : (1412027003/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (1441887459/10000000000) := imul_nn (1412027003/10000000000) (1441887459/10000000000) hp35 hc35 (by norm_num)
  have hi35 : (-6830147/80000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-412534163/5000000000) := imul_px (-6830147/80000000) (-412534163/5000000000) hp35 hs35 (by norm_num)
  have hS35 : (-1467677017/10000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-20574283/500000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (-3435990633/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (-29795637/125000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2719003/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (344667/2097152) := rpow_mid 36 (by norm_num) rp190 rp191 h1 h2
  have hx36r : (20529979998409617369/409600000000000000) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (82139270995948623621/1638400000000000000) := imul_nn (20529979998409617369/409600000000000000) (82139270995948623621/1638400000000000000) hT hL36 (by norm_num)
  have hx36 := ared 7 (3218851/524288) (3225181/524288) hx36r (by norm_num)
  have hd36 := dtrig _ (6293/1024) (3165/524288) (by norm_num) hx36
  have hc36r : (4948454317/5000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1239207397/1250000000) := cos_encl2 _ (6293/1024) (isub (4948454317/5000000000) (1239207397/1250000000) (imul_nn (495259683/500000000) (198107483/200000000) pt189.1 hd36.1 (by norm_num)) (imul_nx (-4142513/5000000000) (4142513/5000000000) pt189.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36r : (-89514121/625000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-52504329/400000000) := sin_encl2 _ (6293/1024) (iadd (-89514121/625000000) (-52504329/400000000) (imul_py (-274485917/2000000000) (-42887643/312500000) pt189.2 hd36.1 (by norm_num)) (imul_px (-59796351/10000000000) (59796351/10000000000) pt189.1 hd36.2 (by norm_num)) (by norm_num))
  have hc36 : (4948454317/5000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (1239207397/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc36r; exact hc36r
  have hs36 : (-89514121/625000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-52504329/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs36r; exact hs36r
  have hr36 : (320788911/2000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (1629310211/10000000000) := imul_nn (320788911/2000000000) (1629310211/10000000000) hp36 hc36 (by norm_num)
  have hi36 : (-11769319/500000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-53182031/2500000000) := imul_px (-11769319/500000000) (-53182031/2500000000) hp36 hs36 (by norm_num)
  have hS36 : (68133769/5000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (1217824551/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (-3671377013/10000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (-649094771/2500000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (1340717/8388608) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (2719529/16777216) := rpow_mid 37 (by norm_num) rp193 rp194 h1 h2
  have hx37r : (827477948861332899/16384000000000000) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (41383646921452041391/819200000000000000) := imul_nn (827477948861332899/16384000000000000) (41383646921452041391/819200000000000000) hT hL37 (by norm_num)
  have hx37 := ared 8 (251171/1048576) (263901/1048576) hx37r (by norm_num)
  have hd37 := dtrig _ (503/2048) (6365/1048576) (by norm_num) hx37
  have hc37r : (9684965009/10000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (9714662023/10000000000) := cos_encl2 _ (503/2048) (isub (9684965009/10000000000) (9714662023/10000000000) (imul_nn (9699724163/10000000000) (9699902869/10000000000) pt192.1 hd37.1 (by norm_num)) (imul_px (-7379577/5000000000) (7379577/5000000000) pt192.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37r : (474502429/2000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1245158211/5000000000) := sin_encl2 _ (503/2048) (iadd (474502429/2000000000) (1245158211/5000000000) (imul_nn (486278377/2000000000) (1215718341/5000000000) pt192.2 hd37.1 (by norm_num)) (imul_px (-2943987/500000000) (2943987/500000000) pt192.1 hd37.2 (by norm_num)) (by norm_num))
  have hc37 : (9684965009/10000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (9714662023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc37r; exact hc37r
  have hs37 : (474502429/2000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (1245158211/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs37r; exact hs37r
  have hr37 : (386977113/2500000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (98419581/625000000) := imul_nn (386977113/2500000000) (98419581/625000000) hp37 hc37 (by norm_num)
  have hi37 : (189594469/5000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (201835863/5000000000) := imul_nn (189594469/5000000000) (201835863/5000000000) hp37 hs37 (by norm_num)
  have hS37 : (168417599/1000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (2792537847/10000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (-131687523/400000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (-1096353679/5000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (2645365/16777216) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (2683227/16777216) := rpow_mid 38 (by norm_num) rp196 rp197 h1 h2
  have hx38r : (5209932777266755711/102400000000000000) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (104223209251966438561/2048000000000000000) := imul_nn (5209932777266755711/102400000000000000) (104223209251966438561/2048000000000000000) hT hL38 (by norm_num)
  have hx38 := ared 8 (160573/262144) (163779/262144) hx38r (by norm_num)
  have hd38 := dtrig _ (1267/2048) (1603/262144) (by norm_num) hx38
  have hc38r : (4055496127/5000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (1636414099/2000000000) := cos_encl2 _ (1267/2048) (isub (4055496127/5000000000) (1636414099/2000000000) (imul_nn (4073227609/5000000000) (8146607531/10000000000) pt195.1 hd38.1 (by norm_num)) (imul_px (-8865741/2500000000) (8865741/2500000000) pt195.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38r : (5749453443/10000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (2924597113/5000000000) := sin_encl2 _ (1267/2048) (iadd (5749453443/10000000000) (2924597113/5000000000) (imul_nn (289963481/500000000) (5799378049/10000000000) pt195.2 hd38.1 (by norm_num)) (imul_px (-49816177/10000000000) (49816177/10000000000) pt195.1 hd38.2 (by norm_num)) (by norm_num))
  have hc38 : (4055496127/5000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (1636414099/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc38r; exact hc38r
  have hs38 : (5749453443/10000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (2924597113/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs38r; exact hs38r
  have hr38 : (319727287/2500000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (1308581381/10000000000) := imul_nn (319727287/2500000000) (1308581381/10000000000) hp38 hc38 (by norm_num)
  have hi38 : (906551057/10000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (187095593/2000000000) := imul_nn (906551057/10000000000) (187095593/2000000000) hp38 hs38 (by norm_num)
  have hS38 : (1481542569/5000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (1025279807/2500000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (-1192818509/5000000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (-1257229393/10000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (652675/4194304) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2648335/16777216) := rpow_mid 39 (by norm_num) rp199 rp200 h1 h2
  have hx39r : (2623568083833912423/51200000000000000) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (419869809578084287671/8192000000000000000) := imul_nn (2623568083833912423/51200000000000000) (419869809578084287671/8192000000000000000) hT hL39 (by norm_num)
  have hx39 := ared 8 (1023095/1048576) (1036169/1048576) hx39r (by norm_num)
  have hd39 := dtrig _ (2011/2048) (6537/1048576) (by norm_num) hx39
  have hc39r : (5502207029/10000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (5605998279/10000000000) := cos_encl2 _ (2011/2048) (isub (5502207029/10000000000) (5605998279/10000000000) (imul_nn (347128043/625000000) (277707831/500000000) pt198.1 hd39.1 (by norm_num)) (imul_px (-51841659/10000000000) (51841659/10000000000) pt198.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39r : (8280941579/10000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ) - ((8:ℕ):ℝ) * (2 * Real.pi)) ≤ (8350354279/10000000000) := sin_encl2 _ (2011/2048) (iadd (8280941579/10000000000) (8350354279/10000000000) (imul_nn (8315567131/10000000000) (8315728727/10000000000) pt198.2 hd39.1 (by norm_num)) (imul_px (-2164097/625000000) (2164097/625000000) pt198.1 hd39.2 (by norm_num)) (by norm_num))
  have hc39 : (5502207029/10000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (5605998279/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc39r; exact hc39r
  have hs39 : (8280941579/10000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (8350354279/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs39r; exact hs39r
  have hr39 : (856197589/10000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (442462011/5000000000) := imul_nn (856197589/10000000000) (442462011/5000000000) hp39 hc39 (by norm_num)
  have hi39 : (322149011/2500000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (1318129033/10000000000) := imul_nn (322149011/2500000000) (1318129033/10000000000) hp39 hs39 (by norm_num)
  have hS39 : (3819282727/10000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (19944173/40000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (-548520487/5000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (1522491/250000000) := SI_step 38 hI38 hi39 (by norm_num)
  have e1 := imul_py (-1236772447/5000000000) (-1879803217/10000000000) hM hS39 (by norm_num)
  have e2 := imul_px (-1534772643/1000000000) (851992803/10000000000) hT hI39 (by norm_num)
  have e3 := icmul (33391705971/10000000000) (17256018429/5000000000) (((39:ℕ)):ℝ) (by positivity) hr39 (by norm_num)
  have hPR : (15570434647/10000000000) ≤ PRe 39 σ t ∧ PRe 39 σ t ≤ (8371056611/2500000000) := iadd (15570434647/10000000000) (8371056611/2500000000) (iadd (-4455317831/2500000000) (-513905207/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (26709803153/5000000000) (1089926641/156250000) hT hS39 (by norm_num)
  have f2 := imul_nx (-30211931/10000000000) (544235171/10000000000) hM hI39 (by norm_num)
  have f3 := icmul (12563811429/2500000000) (51407032287/10000000000) (((39:ℕ)):ℝ) (by positivity) hi39 (by norm_num)
  have hPI : (45885589/312500000) ≤ PIm 39 σ t ∧ PIm 39 σ t ≤ (19530271239/10000000000) := isub (45885589/312500000) (19530271239/10000000000) (isub (10575074227/2000000000) (13957103391/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (129/256) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (1/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-439005277/10000000000) (-1685639/40000000) hM hr39 (by norm_num)
  have u2 := imul_nn (18023356289/10000000000) (4610193301/2500000000) hT hi39 (by norm_num)
  have hY := iadd (4396087753/2500000000) (9009681727/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2993869621/2500000000) (12380186449/10000000000) hT hr39 (by norm_num)
  have v2 := imul_py (-26156623/400000000) (-126846173/2000000000) hM hi39 (by norm_num)
  have hYI := isub (12609709349/10000000000) (1629262753/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-100769043/400000000) (-1240081787/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1959751649053/10000000000) (-391758099079/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1092720031/10000000000) (273244381/1250000000) hT h2s (by norm_num)
  have g1 := imul_py (-173423131141/10000000000) (-167711169951/10000000000) hw hr39 (by norm_num)
  have g2 := imul_nn (14080747/1000000000) (144068541/5000000000) hwi hi39 (by norm_num)
  have hZ := iadd (-173282323671/10000000000) (-167423032869/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3742337/400000000) (96720207/5000000000) hwi hr39 (by norm_num)
  have g4 := imul_py (-258320554609/10000000000) (-252408968339/10000000000) hw hi39 (by norm_num)
  have hZI := isub (63125631691/2500000000) (258513995023/10000000000) g3 g4 (by norm_num)
  have hPR2 : (773811443/1250000000) ≤ PRe2 39 σ t ∧ PRe2 39 σ t ≤ (4866861883/2000000000) := PRe2_encl 39 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-4509176851/10000000000) ≤ PIm2 39 σ t ∧ PIm2 39 σ t ≤ (13777796897/10000000000) := PIm2_encl 39 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (773811443/1250000000)^2 ≤ PRe2 39 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 39 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 39 σ t (129/256) (65/128) (114607/8192) (2648335/16777216) (773811443/1250000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp39.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (114607/8192) ≤ t) (h4 : t ≤ (229241/16384)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114607/8192) ≤ t ∧ t ≤ (229241/16384) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp88 rp89 h1 h2
  have hx2r : (39719759461163458749/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (79448876409473073497/8192000000000000000) := imul_nn (39719759461163458749/4096000000000000000) (79448876409473073497/8192000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3579771/1048576) (3581061/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6993/2048) (645/1048576) (by norm_num) hx2
  have hc2r : (-24078587/25000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9628116481/10000000000) := cos_encl2 _ (6993/2048) (isub (-24078587/25000000) (-9628116481/10000000000) (imul_py (-1203722069/1250000000) (-9629774729/10000000000) pt201.1 hd2.1 (by norm_num)) (imul_nx (-207281/1250000000) (207281/1250000000) pt201.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2701735697/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2689888249/10000000000) := sin_encl2 _ (6993/2048) (iadd (-2701735697/10000000000) (-2689888249/10000000000) (imul_py (-2695812229/10000000000) (-2695811717/10000000000) pt201.2 hd2.1 (by norm_num)) (imul_nx (-1480867/2500000000) (1480867/2500000000) pt201.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-24078587/25000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9628116481/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2701735697/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2689888249/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-424502449/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3385668621/5000000000) := imul_px (-424502449/625000000) (-3385668621/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1905250371/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-29558839/156250000) := imul_px (-1905250371/10000000000) (-29558839/156250000) hp2 hs2 (by norm_num)
  have hS2 : (200497551/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1614331379/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1905250371/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-29558839/156250000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp91 rp92 h1 h2
  have hx3r : (62954329283639634523/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (251846979666769999759/16384000000000000000) := imul_nn (62954329283639634523/4096000000000000000) (251846979666769999759/16384000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2939417/1048576) (2941415/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5743/2048) (999/1048576) (by norm_num) hx3
  have hc3r : (-2359840239/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2358262279/2500000000) := cos_encl2 _ (5743/2048) (isub (-2359840239/2500000000) (-2358262279/2500000000) (imul_py (-4718103589/5000000000) (-4718101447/5000000000) pt202.1 hd3.1 (by norm_num)) (imul_px (-1576889/5000000000) (1576889/5000000000) pt202.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (825323633/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (207454761/625000000) := sin_encl2 _ (5743/2048) (iadd (825323633/2500000000) (207454761/625000000) (imul_nn (1655142301/5000000000) (1655143053/5000000000) pt202.2 hd3.1 (by norm_num)) (imul_nx (-899007/1000000000) (899007/1000000000) pt202.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2359840239/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2358262279/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (825323633/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (207454761/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5426481297/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5399628313/10000000000) := imul_px (-5426481297/10000000000) (-5399628313/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (377942767/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1908178973/10000000000) := imul_nn (377942767/2000000000) (1908178973/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2218520481/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-434193111/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1942067/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (16413277/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp94 rp95 h1 h2
  have hx4r : (79439518922380209753/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (15889775281884436399/819200000000000000) := imul_nn (79439518922380209753/4096000000000000000) (15889775281884436399/819200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (571107/1048576) (573725/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (559/1024) (1309/1048576) (by norm_num) hx4
  have hc4r : (8540123823/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4276546553/5000000000) := cos_encl2 _ (559/1024) (isub (8540123823/10000000000) (4276546553/5000000000) (imul_nn (4273302567/5000000000) (1709322359/2000000000) pt203.1 hd4.1 (by norm_num)) (imul_px (-6481311/10000000000) (6481311/10000000000) pt203.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5181188303/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2601265421/5000000000) := sin_encl2 _ (559/1024) (iadd (5181188303/10000000000) (2601265421/5000000000) (imul_nn (5191857549/10000000000) (1297965399/2500000000) pt203.2 hd4.1 (by norm_num)) (imul_px (-5334623/5000000000) (5334623/5000000000) pt203.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8540123823/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4276546553/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5181188303/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2601265421/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4224063829/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4253451919/10000000000) := imul_nn (4224063829/10000000000) (4253451919/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (8008399/31250000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (161701113/625000000) := imul_nn (8008399/31250000) (161701113/625000000) hp4 hs4 (by norm_num)
  have hS4 : (501385837/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (520621591/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (318393893/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (520726217/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp97 rp98 h1 h2
  have hx5r : (184452850830227970369/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (36894915648450954259/1638400000000000000) := imul_nn (184452850830227970369/8192000000000000000) (36894915648450954259/1638400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3844729/1048576) (3847559/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (939/256) (1415/1048576) (by norm_num) hx5
  have hc5r : (-865311373/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-17279093/20000000) := cos_encl2 _ (939/256) (isub (-865311373/1000000000) (-17279093/20000000) (imul_py (-2161583513/2500000000) (-4323163089/5000000000) pt204.1 hd5.1 (by norm_num)) (imul_nx (-3389839/5000000000) (3389839/5000000000) pt204.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5035700779/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8019777/16000000) := sin_encl2 _ (939/256) (iadd (-5035700779/10000000000) (-8019777/16000000) (imul_py (-502403299/1000000000) (-2512014207/5000000000) pt204.2 hd5.1 (by norm_num)) (imul_nx (-11667789/10000000000) (11667789/10000000000) pt204.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-865311373/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-17279093/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5035700779/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8019777/16000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3845538751/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3815444349/10000000000) := imul_px (-3845538751/10000000000) (-3815444349/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2237920717/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-442717289/2000000000) := imul_px (-2237920717/10000000000) (-442717289/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1839995403/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-346591597/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (309230427/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2437779/62500000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp100 rp101 h1 h2
  have hx6r : (205348177489712656447/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (82148946497102516149/3276800000000000000) := imul_nn (205348177489712656447/8192000000000000000) (82148946497102516149/3276800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1629797/262144) (1630619/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (199/32) (411/262144) (by norm_num) hx6
  have hc6r : (9978225827/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4990128591/5000000000) := cos_encl2 _ (199/32) (isub (9978225827/10000000000) (4990128591/5000000000) (imul_nn (9979235371/10000000000) (4989623819/5000000000) pt205.1 hd6.1 (by norm_num)) (imul_nx (-126193/1250000000) (126193/1250000000) pt205.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-5152759/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-628260619/10000000000) := sin_encl2 _ (199/32) (iadd (-5152759/78125000) (-628260619/10000000000) (imul_py (-321953641/5000000000) (-643906489/10000000000) pt205.2 hd6.1 (by norm_num)) (imul_px (-1564587/1000000000) (1564587/1000000000) pt205.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9978225827/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4990128591/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-5152759/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-628260619/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (4016966579/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (126437711/312500000) := imul_nn (4016966579/10000000000) (126437711/312500000) hp6 hc6 (by norm_num)
  have hi6 : (-133691771/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-50584181/2000000000) := imul_px (-133691771/5000000000) (-50584181/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (272121397/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2313048767/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (8369377/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (27424747/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp103 rp104 h1 h2
  have hx7r : (223014924452675214053/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (111520597119948315291/4096000000000000000) := imul_nn (223014924452675214053/8192000000000000000) (111520597119948315291/4096000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1096075/524288) (1097845/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4285/2048) (885/524288) (by norm_num) hx7
  have hc7r : (-499635253/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4967072801/10000000000) := cos_encl2 _ (4285/2048) (isub (-499635253/1000000000) (-4967072801/10000000000) (imul_py (-996343243/2000000000) (-1245427279/2500000000) pt206.1 hd7.1 (by norm_num)) (imul_px (-2927263/2000000000) (2927263/2000000000) pt206.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4331181487/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8679193639/10000000000) := sin_encl2 _ (4285/2048) (iadd (4331181487/5000000000) (8679193639/10000000000) (imul_nn (8670772129/10000000000) (2167696121/2500000000) pt206.2 hd7.1 (by norm_num)) (imul_nx (-1681831/2000000000) (1681831/2000000000) pt206.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-499635253/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4967072801/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4331181487/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8679193639/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-74965777/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-462262893/2500000000) := imul_px (-74965777/400000000) (-462262893/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (128986681/400000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1627793703/5000000000) := imul_nn (128986681/400000000) (1627793703/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (302826751/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (92799439/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (326651391/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3392711141/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp106 rp107 h1 h2
  have hx8r : (238318556767193806907/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (476693258456431538207/16384000000000000000) := imul_nn (238318556767193806907/8192000000000000000) (476693258456431538207/16384000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4150879/1048576) (4154785/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8111/2048) (1953/1048576) (by norm_num) hx8
  have hc8r : (-6844171031/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-852119087/1250000000) := cos_encl2 _ (8111/2048) (isub (-6844171031/10000000000) (-852119087/1250000000) (imul_py (-1707641947/2500000000) (-6830555939/10000000000) pt207.1 hd8.1 (by norm_num)) (imul_nx (-13603243/10000000000) (13603243/10000000000) pt207.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-58530999/80000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1458183597/2000000000) := sin_encl2 _ (8111/2048) (iadd (-58530999/80000000) (-1458183597/2000000000) (imul_py (-1460730553/2000000000) (-1460728019/2000000000) pt207.2 hd8.1 (by norm_num)) (imul_nx (-1272211/1000000000) (1272211/1000000000) pt207.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6844171031/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-852119087/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-58530999/80000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1458183597/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1200102617/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2371317389/10000000000) := imul_px (-1200102617/5000000000) (-2371317389/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2565803979/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2536189023/10000000000) := imul_px (-2565803979/10000000000) (-2536189023/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-2097378483/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-953660097/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (700709931/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (428261059/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp109 rp110 h1 h2
  have hx9r : (62954329283666223347/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (503693959333336662751/16384000000000000000) := imul_nn (62954329283666223347/2048000000000000000) (503693959333336662751/16384000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2939417/524288) (2941415/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5743/1024) (999/524288) (by norm_num) hx9
  have hc9r : (3898241561/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7820305061/10000000000) := cos_encl2 _ (5743/1024) (isub (3898241561/5000000000) (7820305061/10000000000) (imul_nn (7808387003/10000000000) (390420059/500000000) pt208.1 hd9.1 (by norm_num)) (imul_nx (-11903881/10000000000) (11903881/10000000000) pt208.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6262187553/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-623241931/1000000000) := sin_encl2 _ (5743/1024) (iadd (-6262187553/10000000000) (-623241931/1000000000) (imul_py (-6247309103/10000000000) (-39045611/62500000) pt208.2 hd9.1 (by norm_num)) (imul_px (-297569/200000000) (297569/200000000) pt208.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3898241561/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7820305061/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6262187553/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-623241931/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (319324539/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2584491547/10000000000) := imul_nn (319324539/1250000000) (2584491547/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-82782299/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2042115033/10000000000) := imul_px (-82782299/400000000) (-2042115033/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (457217829/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (677171353/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-171105943/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-237118583/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp112 rp113 h1 h2
  have hx10r : (26389236975266135777/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (263923454651626291029/8192000000000000000) := imul_nn (26389236975266135777/819200000000000000) (263923454651626291029/8192000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (836065/1048576) (840223/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1637/2048) (2079/1048576) (by norm_num) hx10
  have hc10r : (1739435517/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6986182761/10000000000) := cos_encl2 _ (1637/2048) (isub (1739435517/2500000000) (6986182761/10000000000) (imul_nn (3485977781/5000000000) (6971969267/10000000000) pt209.1 hd10.1 (by norm_num)) (imul_px (-7106747/5000000000) (7106747/5000000000) pt209.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7154959251/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7182619837/10000000000) := sin_encl2 _ (1637/2048) (iadd (7154959251/10000000000) (7182619837/10000000000) (imul_nn (3584391249/5000000000) (716879659/1000000000) pt209.2 hd10.1 (by norm_num)) (imul_px (-13823247/10000000000) (13823247/10000000000) pt209.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1739435517/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (6986182761/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7154959251/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7182619837/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (67531377/312500000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2189444487/10000000000) := imul_nn (67531377/312500000) (2189444487/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (55556443/250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2251007159/10000000000) := imul_nn (55556443/250000000) (2251007159/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2618221893/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (17916349/62500000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6667267/78125000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (266353561/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp115 rp116 h1 h2
  have hx11r : (137407791764747759219/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (549695910231775849383/16384000000000000000) := imul_nn (137407791764747759219/4096000000000000000) (549695910231775849383/16384000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2234273/1048576) (2238559/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (273/128) (2143/1048576) (by norm_num) hx11
  have hc11r : (-668278367/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2655814269/5000000000) := cos_encl2 _ (273/128) (isub (-668278367/1250000000) (-2655814269/5000000000) (imul_py (-2664466651/5000000000) (-1332230543/2500000000) pt210.1 hd11.1 (by norm_num)) (imul_px (-8646817/5000000000) (8646817/5000000000) pt210.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8450915721/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4236357567/5000000000) := sin_encl2 _ (273/128) (iadd (8450915721/10000000000) (4236357567/5000000000) (imul_nn (8461806591/10000000000) (1057728033/1250000000) pt210.2 hd11.1 (by norm_num)) (imul_nx (-1089087/1000000000) (1089087/1000000000) pt210.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-668278367/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2655814269/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8450915721/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4236357567/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1596920721/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-785896249/5000000000) := imul_px (-1596920721/10000000000) (-785896249/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (625188953/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (316350543/1250000000) := imul_nn (625188953/2500000000) (316350543/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (255325293/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (647411671/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (838541497/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (899054647/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp118 rp119 h1 h2
  have hx12r : (284787696412145929241/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (569642485304255620213/16384000000000000000) := imul_nn (284787696412145929241/8192000000000000000) (569642485304255620213/16384000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (877631/262144) (878785/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (6861/2048) (577/262144) (by norm_num) hx12
  have hc12r : (-9787970869/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2444708701/2500000000) := cos_encl2 _ (6861/2048) (isub (-9787970869/10000000000) (-2444708701/2500000000) (imul_py (-9783414687/10000000000) (-4891695493/5000000000) pt211.1 hd12.1 (by norm_num)) (imul_nx (-2278091/5000000000) (2278091/5000000000) pt211.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2091509221/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2048436041/10000000000) := sin_encl2 _ (6861/2048) (iadd (-2091509221/10000000000) (-2048436041/10000000000) (imul_py (-2069975139/10000000000) (-2069970123/10000000000) pt211.2 hd12.1 (by norm_num)) (imul_nx (-10767041/5000000000) (10767041/5000000000) pt211.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9787970869/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2444708701/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2091509221/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2048436041/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-699562831/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1384315637/5000000000) := imul_px (-699562831/2500000000) (-1384315637/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-119586961/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-23198527/400000000) := imul_px (-119586961/2000000000) (-23198527/400000000) hp12 hs12 (by norm_num)
  have hS12 : (-222118769/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-368451983/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2756231183/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3016255413/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp121 rp122 h1 h2
  have hx13r : (293961151010486869593/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (58799155565404491563/1638400000000000000) := imul_nn (293961151010486869593/8192000000000000000) (58799155565404491563/1638400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4685037/1048576) (4689683/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9155/2048) (2323/1048576) (by norm_num) hx13
  have hc13r : (-1209823113/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1188312789/5000000000) := cos_encl2 _ (9155/2048) (isub (-1209823113/5000000000) (-1188312789/5000000000) (imul_py (-479627769/2000000000) (-2398132959/10000000000) pt212.1 hd13.1 (by norm_num)) (imul_nx (-21507381/10000000000) (21507381/10000000000) pt212.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4856750809/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9702852189/10000000000) := sin_encl2 _ (9155/2048) (iadd (-4856750809/5000000000) (-9702852189/10000000000) (imul_py (-606761801/625000000) (-9708164991/10000000000) pt212.2 hd13.1 (by norm_num)) (imul_nx (-2656401/5000000000) (2656401/5000000000) pt212.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1209823113/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1188312789/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4856750809/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9702852189/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-664399157/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-646079831/10000000000) := imul_px (-664399157/10000000000) (-646079831/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1333592121/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2637696557/10000000000) := imul_px (-1333592121/5000000000) (-2637696557/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2441349309/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2119887763/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (89046941/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (47319857/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp124 rp125 h1 h2
  have hx14r : (3780680542188854653/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (75622517662317037579/2048000000000000000) := imul_nn (3780680542188854653/102400000000000000) (75622517662317037579/2048000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2885961/524288) (2888375/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5639/1024) (1207/524288) (by norm_num) hx14
  have hc14r : (7118612343/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3575446457/5000000000) := cos_encl2 _ (5639/1024) (isub (7118612343/10000000000) (3575446457/5000000000) (imul_nn (3567371587/5000000000) (7134762083/10000000000) pt213.1 hd14.1 (by norm_num)) (imul_nx (-16130831/10000000000) (16130831/10000000000) pt213.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1755804999/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6990350559/10000000000) := sin_encl2 _ (5639/1024) (iadd (-1755804999/2500000000) (-6990350559/10000000000) (imul_py (-3503397281/5000000000) (-7006775993/10000000000) pt213.2 hd14.1 (by norm_num)) (imul_px (-8212717/5000000000) (8212717/5000000000) pt213.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7118612343/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3575446457/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1755804999/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-6990350559/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (465925997/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1891557103/10000000000) := imul_nn (465925997/2500000000) (1891557103/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-185778501/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1830124129/10000000000) := imul_px (-185778501/1000000000) (-1830124129/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-577645321/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-11416533/500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1768738069/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1451565273/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp127 rp128 h1 h2
  have hx15r : (310361509397613365497/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (2424984906840143219/64000000000000000) := imul_nn (310361509397613365497/8192000000000000000) (2424984906840143219/64000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (97855/524288) (100289/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (387/2048) (1217/524288) (by norm_num) hx15
  have hc15r : (1227200667/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9826352351/10000000000) := cos_encl2 _ (387/2048) (isub (1227200667/1250000000) (9826352351/10000000000) (imul_nn (2455491403/2500000000) (392879683/400000000) pt214.1 hd15.1 (by norm_num)) (imul_px (-1090069/2500000000) (1090069/2500000000) pt214.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (927809183/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (237652737/1250000000) := sin_encl2 _ (387/2048) (iadd (927809183/5000000000) (237652737/1250000000) (imul_nn (1174011/6250000) (939211331/5000000000) pt214.2 hd15.1 (by norm_num)) (imul_px (-11399617/5000000000) (11399617/5000000000) pt214.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1227200667/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9826352351/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (927809183/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (237652737/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (99273069/400000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1004183/4000000) := imul_nn (99273069/400000000) (1004183/4000000) hp15 hc15 (by norm_num)
  have hi15 : (117272061/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (242864117/5000000000) := imul_nn (117272061/2500000000) (242864117/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (476045351/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (57053171/250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-51985993/400000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-965837039/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp130 rp131 h1 h2
  have hx16r : (158879037844813482547/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (158897752818793701729/4096000000000000000) := imul_nn (158879037844813482547/4096000000000000000) (158897752818793701729/4096000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (571107/524288) (573725/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (559/512) (1309/524288) (by norm_num) hx16
  have hc16r : (573342871/1250000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4631071933/10000000000) := cos_encl2 _ (559/512) (isub (573342871/1250000000) (4631071933/10000000000) (imul_nn (4608900267/10000000000) (2304457317/5000000000) pt215.1 hd16.1 (by norm_num)) (imul_px (-22157299/10000000000) (22157299/10000000000) pt215.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4431515141/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4443036139/5000000000) := sin_encl2 _ (559/512) (iadd (4431515141/5000000000) (4443036139/5000000000) (imul_nn (8874537449/10000000000) (8874565111/10000000000) pt215.2 hd16.1 (by norm_num)) (imul_px (-11507167/10000000000) (11507167/10000000000) pt215.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (573342871/1250000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4631071933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4431515141/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4443036139/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1122113889/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1145297347/10000000000) := imul_nn (1122113889/10000000000) (1145297347/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (108413851/500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2197589489/10000000000) := imul_nn (108413851/500000000) (2197589489/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (3026295293/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3427424187/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (173725439/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (24635049/200000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp133 rp134 h1 h2
  have hx17r : (81176520430535754133/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (649488660204996182751/16384000000000000000) := imul_nn (81176520430535754133/2048000000000000000) (649488660204996182751/16384000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1015995/524288) (1018693/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1987/1024) (1349/524288) (by norm_num) hx17
  have hc17r : (-909182029/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1794365761/5000000000) := cos_encl2 _ (1987/1024) (isub (-909182029/2500000000) (-1794365761/5000000000) (imul_py (-3612735799/10000000000) (-3612723839/10000000000) pt216.1 hd17.1 (by norm_num)) (imul_px (-23992317/10000000000) (23992317/10000000000) pt216.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1164409021/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (72921049/78125000) := sin_encl2 _ (1987/1024) (iadd (1164409021/1250000000) (72921049/78125000) (imul_nn (4662283893/5000000000) (4662299327/5000000000) pt216.2 hd17.1 (by norm_num)) (imul_nx (-4647809/5000000000) (4647809/5000000000) pt216.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-909182029/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1794365761/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1164409021/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (72921049/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-436164397/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-851340671/10000000000) := imul_px (-436164397/5000000000) (-851340671/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2209825397/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2238887393/10000000000) := imul_nn (2209825397/10000000000) (2238887393/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2153966499/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (644020879/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (192403287/625000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3470639843/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp136 rp137 h1 h2
  have hx18r : (41407104507137242121/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (33129585607603996573/819200000000000000) := imul_nn (41407104507137242121/1024000000000000000) (33129585607603996573/819200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1435085/524288) (1437747/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5611/2048) (1331/524288) (by norm_num) hx18
  have hc18r : (-184266653/200000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9193444489/10000000000) := cos_encl2 _ (5611/2048) (isub (-184266653/200000000) (-9193444489/10000000000) (imul_py (-9203403399/10000000000) (-460168687/500000000) pt217.1 hd18.1 (by norm_num)) (imul_px (-9929251/10000000000) (9929251/10000000000) pt217.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1943903803/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3934549223/10000000000) := sin_encl2 _ (5611/2048) (iadd (1943903803/5000000000) (3934549223/10000000000) (imul_nn (244448257/625000000) (3911184717/10000000000) pt217.2 hd18.1 (by norm_num)) (imul_nx (-11682253/5000000000) (11682253/5000000000) pt217.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-184266653/200000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9193444489/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1943903803/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3934549223/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-2147224183/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2118531509/10000000000) := imul_px (-2147224183/10000000000) (-2118531509/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (179180783/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (458485521/5000000000) := imul_nn (179180783/2000000000) (458485521/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (1685579/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (457552007/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3974356507/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (877522177/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp139 rp140 h1 h2
  have hx19r : (337453318085220343893/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (84373267002912408997/2048000000000000000) := imul_nn (337453318085220343893/8192000000000000000) (84373267002912408997/2048000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (915909/262144) (917307/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (7161/2048) (699/262144) (by norm_num) hx19
  have hc19r : (-187715399/200000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1873440067/2000000000) := cos_encl2 _ (7161/2048) (isub (-187715399/200000000) (-1873440067/2000000000) (imul_py (-937650181/1000000000) (-375058739/400000000) pt218.1 hd19.1 (by norm_num)) (imul_nx (-463407/500000000) (463407/500000000) pt218.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1750403123/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1725394751/5000000000) := sin_encl2 _ (7161/2048) (iadd (-1750403123/5000000000) (-1725394751/5000000000) (imul_py (-3475804053/10000000000) (-695158339/2000000000) pt218.2 hd19.1 (by norm_num)) (imul_nx (-25002193/10000000000) (25002193/10000000000) pt218.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-187715399/200000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1873440067/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1750403123/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1725394751/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-133038793/625000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-420022379/2000000000) := imul_px (-133038793/625000000) (-420022379/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-31758241/400000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-386830847/5000000000) := imul_px (-31758241/400000000) (-386830847/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-530469593/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-102659993/625000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1590200241/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3613949191/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp142 rp143 h1 h2
  have hx20r : (343331888675094286743/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (686744662121995850767/16384000000000000000) := imul_nn (343331888675094286743/8192000000000000000) (686744662121995850767/16384000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4415837/1048576) (4421283/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4315/1024) (2723/1048576) (by norm_num) hx20
  have hc20r : (-600510699/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-951690723/2000000000) := cos_encl2 _ (4315/1024) (isub (-600510699/1250000000) (-951690723/2000000000) (imul_py (-956255533/2000000000) (-2390630771/5000000000) pt219.1 hd20.1 (by norm_num)) (imul_nx (-22807927/10000000000) (22807927/10000000000) pt219.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8795319217/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8770457029/10000000000) := sin_encl2 _ (4315/1024) (iadd (-8795319217/10000000000) (-8770457029/10000000000) (imul_py (-8782902931/10000000000) (-1756574663/2000000000) pt219.2 hd20.1 (by norm_num)) (imul_nx (-6208143/5000000000) (6208143/5000000000) pt219.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-600510699/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-951690723/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8795319217/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8770457029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-530864811/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-103940851/1000000000) := imul_px (-530864811/5000000000) (-103940851/1000000000) hp20 hc20 (by norm_num)
  have hi20 : (-48595361/250000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1915766847/10000000000) := imul_px (-48595361/250000000) (-1915766847/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1591803997/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1340984199/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (618293021/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (212272793/1250000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp145 rp146 h1 h2
  have hx21r : (348923583020060379967/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (4362058550914755257/102400000000000000) := imul_nn (348923583020060379967/8192000000000000000) (4362058550914755257/102400000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (320723/65536) (321069/65536) hx21r (by norm_num)
  have hd21 := dtrig _ (2507/512) (173/65536) (by norm_num) hx21
  have hc21r : (902307433/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (928262267/5000000000) := cos_encl2 _ (2507/512) (isub (902307433/5000000000) (928262267/5000000000) (imul_nn (183056651/1000000000) (183057289/1000000000) pt220.1 hd21.1 (by norm_num)) (imul_nx (-6487911/2500000000) (6487911/2500000000) pt220.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-614740923/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9826155927/10000000000) := sin_encl2 _ (2507/512) (iadd (-614740923/625000000) (-9826155927/10000000000) (imul_py (-393240899/400000000) (-491549411/500000000) pt220.2 hd21.1 (by norm_num)) (imul_px (-4832293/10000000000) (4832293/10000000000) pt220.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (902307433/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (928262267/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-614740923/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9826155927/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (96135701/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (400337647/10000000000) := imul_nn (96135701/2500000000) (400337647/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1060493109/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1046920767/5000000000) := imul_px (-1060493109/5000000000) (-1046920767/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-279906519/1000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2281630751/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-55275011/625000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-39565919/1000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp148 rp149 h1 h2
  have hx22r : (354255102451928447411/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (708593663050519347333/16384000000000000000) := imul_nn (354255102451928447411/8192000000000000000) (708593663050519347333/16384000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5814045/1048576) (5819619/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11361/2048) (2787/1048576) (by norm_num) hx22
  have hc22r : (739492677/1000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7430632301/10000000000) := cos_encl2 _ (11361/2048) (isub (739492677/1000000000) (7430632301/10000000000) (imul_nn (7412766443/10000000000) (1853198157/2500000000) pt221.1 hd22.1 (by norm_num)) (imul_nx (-17839673/10000000000) (17839673/10000000000) pt221.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3365834861/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6692241233/10000000000) := sin_encl2 _ (11361/2048) (iadd (-3365834861/5000000000) (-6692241233/10000000000) (imul_py (-1677991833/2500000000) (-6711943623/10000000000) pt221.2 hd22.1 (by norm_num)) (imul_px (-1970239/1000000000) (1970239/1000000000) pt221.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (739492677/1000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7430632301/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3365834861/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6692241233/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (24046653/156250000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (391300997/2500000000) := imul_nn (24046653/156250000) (391300997/2500000000) hp22 hc22 (by norm_num)
  have hi22 : (-1417973043/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-348186821/2500000000) := imul_px (-1417973043/10000000000) (-348186821/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-630039699/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-716426763/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2302373219/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-894203237/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (863927/4194304) := rpow_mid 23 (by norm_num) rp151 rp152 h1 h2
  have hx23r : (179674792802441952521/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (718783829554019904327/16384000000000000000) := imul_nn (179674792802441952521/4096000000000000000) (718783829554019904327/16384000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3233179/524288) (3235941/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (12635/2048) (1381/524288) (by norm_num) hx23
  have hc23r : (1986469637/2000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9938362289/10000000000) := cos_encl2 _ (12635/2048) (isub (1986469637/2000000000) (9938362289/10000000000) (imul_nn (9935338003/10000000000) (9935372471/10000000000) pt222.1 hd23.1 (by norm_num)) (imul_nx (-1494909/5000000000) (1494909/5000000000) pt222.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1161235833/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-277222847/2500000000) := sin_encl2 _ (12635/2048) (iadd (-1161235833/10000000000) (-277222847/2500000000) (imul_py (-56753279/500000000) (-1135061641/10000000000) pt222.2 hd23.1 (by norm_num)) (imul_px (-26170253/10000000000) (26170253/10000000000) pt222.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (1986469637/2000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9938362289/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1161235833/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-277222847/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1010460297/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1023533287/5000000000) := imul_nn (1010460297/5000000000) (1023533287/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-239187/10000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-45124907/2000000000) := imul_px (-239187/10000000) (-45124907/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (190210299/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1330639811/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2541560219/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-2014031009/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1691193/8388608) := rpow_mid 24 (by norm_num) rp154 rp155 h1 h2
  have hx24r : (364227215334578743607/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (728540238122999118163/16384000000000000000) := imul_nn (364227215334578743607/8192000000000000000) (728540238122999118163/16384000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (125465/262144) (126951/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (493/1024) (743/262144) (by norm_num) hx24
  have hc24r : (885010559/1000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2219097609/2500000000) := cos_encl2 _ (493/1024) (isub (885010559/1000000000) (2219097609/2500000000) (imul_nn (2215807553/2500000000) (4431632907/5000000000) pt223.1 hd24.1 (by norm_num)) (imul_px (-6562311/5000000000) (6562311/5000000000) pt223.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4605466843/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (465572811/1000000000) := sin_encl2 _ (493/1024) (iadd (4605466843/10000000000) (465572811/1000000000) (imul_nn (289411761/625000000) (4630606777/10000000000) pt223.2 hd24.1 (by norm_num)) (imul_px (-25121333/10000000000) (25121333/10000000000) pt223.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (885010559/1000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (2219097609/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4605466843/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (465572811/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1762218123/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (71581313/400000000) := imul_nn (1762218123/10000000000) (71581313/400000000) hp24 hc24 (by norm_num)
  have hi24 : (458516401/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (938622331/10000000000) := imul_nn (458516401/5000000000) (938622331/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2523059319/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (780043159/2500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1624527417/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-537704339/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3313519/16777216) := rpow_mid 25 (by norm_num) rp157 rp158 h1 h2
  have hx25r : (46113212707570201049/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (737898312968817123859/16384000000000000000) := imul_nn (46113212707570201049/1024000000000000000) (737898312968817123859/16384000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1101023/1048576) (1106721/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (539/512) (2849/1048576) (by norm_num) hx25
  have hc25r : (4928350099/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4975578229/10000000000) := cos_encl2 _ (539/512) (isub (4928350099/10000000000) (4975578229/10000000000) (imul_nn (309497189/625000000) (618996663/1250000000) pt224.1 hd25.1 (by norm_num)) (imul_px (-944197/400000000) (944197/400000000) pt224.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8674318599/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (271914371/312500000) := sin_encl2 _ (539/512) (iadd (8674318599/10000000000) (271914371/312500000) (imul_nn (8687773201/10000000000) (868780527/1000000000) pt224.2 hd25.1 (by norm_num)) (imul_px (-6727301/5000000000) (6727301/5000000000) pt224.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (4928350099/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (4975578229/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8674318599/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (271914371/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (480595633/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (61417643/625000000) := imul_nn (480595633/5000000000) (61417643/625000000) hp25 hc25 (by norm_num)
  have hi25 : (211472377/1250000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (429627149/2500000000) := imul_nn (211472377/1250000000) (429627149/2500000000) hp25 hs25 (by norm_num)
  have hS25 : (696850117/2000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (1025713731/2500000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (67251599/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (321549959/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3248675/16777216) := rpow_mid 26 (by norm_num) rp160 rp161 h1 h2
  have hx26r : (373400669932919683959/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (746889308472788642821/16384000000000000000) := imul_nn (373400669932919683959/8192000000000000000) (746889308472788642821/16384000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1676499/1048576) (1682221/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (205/128) (2861/1048576) (by norm_num) hx26
  have hc26r : (-83721227/2500000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-280340341/10000000000) := cos_encl2 _ (205/128) (isub (-83721227/2500000000) (-280340341/10000000000) (imul_py (-153806599/5000000000) (-307612051/10000000000) pt225.1 hd26.1 (by norm_num)) (imul_px (-2727171/1000000000) (2727171/1000000000) pt225.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (999439107/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4998053449/5000000000) := sin_encl2 _ (205/128) (iadd (999439107/1000000000) (4998053449/5000000000) (imul_nn (9995230381/10000000000) (9995267587/10000000000) pt225.2 hd26.1 (by norm_num)) (imul_nx (-839311/10000000000) (839311/10000000000) pt225.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-83721227/2500000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-280340341/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (999439107/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (4998053449/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-12969163/2000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-13399363/2500000000) := imul_px (-12969163/2000000000) (-13399363/2500000000) hp26 hc26 (by norm_num)
  have hi26 : (955399241/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1935607349/10000000000) := imul_nn (955399241/5000000000) (1935607349/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (341940477/1000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (3954353/9765625) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1978050081/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2578707267/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3187477/16777216) := rpow_mid 27 (by norm_num) rp163 rp164 h1 h2
  have hx27r : (47215746962756228761/1024000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (755540938999904701189/16384000000000000000) := imul_nn (47215746962756228761/1024000000000000000) (755540938999904701189/16384000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2229815/1048576) (2235849/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (4361/2048) (3017/1048576) (by norm_num) hx27
  have hc27r : (-1064875781/2000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1318889779/2500000000) := cos_encl2 _ (4361/2048) (isub (-1064875781/2000000000) (-1318889779/2500000000) (imul_py (-264998999/500000000) (-5299958041/10000000000) pt226.1 hd27.1 (by norm_num)) (imul_px (-975957/400000000) (975957/400000000) pt226.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (1692940907/2000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8495238219/10000000000) := sin_encl2 _ (4361/2048) (iadd (1692940907/2000000000) (8495238219/10000000000) (imul_nn (4239976913/5000000000) (132499827/156250000) pt226.2 hd27.1 (by norm_num)) (imul_nx (-15249291/10000000000) (15249291/10000000000) pt226.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-1064875781/2000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1318889779/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (1692940907/2000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (8495238219/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-252892603/2500000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-989472663/10000000000) := imul_px (-252892603/2500000000) (-989472663/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (396905501/2500000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1613997009/10000000000) := imul_nn (396905501/2500000000) (1613997009/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (1203917179/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3059784809/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (713134417/2000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (1048176069/2500000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (782399/4194304) := rpow_mid 28 (by norm_num) rp166 rp167 h1 h2
  have hx28r : (190946981148770593303/4096000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (95484736764660032133/2048000000000000000) := imul_nn (190946981148770593303/4096000000000000000) (95484736764660032133/2048000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (1381629/524288) (1384707/524288) hx28r (by norm_num)
  have hd28 := dtrig _ (5403/2048) (1539/524288) (by norm_num) hx28
  have hc28r : (-4386795797/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2186308043/2500000000) := cos_encl2 _ (5403/2048) (isub (-4386795797/5000000000) (-2186308043/2500000000) (imul_py (-8759430753/10000000000) (-8759393013/10000000000) pt227.1 hd28.1 (by norm_num)) (imul_px (-14160841/10000000000) (14160841/10000000000) pt227.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (4798411483/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2424928651/5000000000) := sin_encl2 _ (5403/2048) (iadd (4798411483/10000000000) (2424928651/5000000000) (imul_nn (1206031/2500000) (964828957/2000000000) pt227.2 hd28.1 (by norm_num)) (imul_nx (-25712517/10000000000) (25712517/10000000000) pt227.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-4386795797/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2186308043/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (4798411483/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (2424928651/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-818306123/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-64408929/400000000) := imul_px (-818306123/5000000000) (-64408929/400000000) hp28 hc28 (by norm_num)
  have hi28 : (220877887/2500000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (904684903/10000000000) := imul_nn (220877887/2500000000) (904684903/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (24100691/312500000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (90597599/625000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (4449183633/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (5097389179/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3074743/16777216) := rpow_mid 29 (by norm_num) rp169 rp170 h1 h2
  have hx29r : (48239459148393925937/1024000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (6175378106897086659/131072000000000000) := imul_nn (48239459148393925937/1024000000000000000) (6175378106897086659/131072000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (3278419/1048576) (3284397/1048576) hx29r (by norm_num)
  have hd29 := dtrig _ (6409/2048) (2989/1048576) (by norm_num) hx29
  have hc29r : (-4999801871/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-999886771/1000000000) := cos_encl2 _ (6409/2048) (isub (-4999801871/5000000000) (-999886771/1000000000) (imul_py (-9999256039/10000000000) (-9999215413/10000000000) pt228.1 hd29.1 (by norm_num)) (imul_px (-347703/10000000000) (347703/10000000000) pt228.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (93474497/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (37620351/2500000000) := sin_encl2 _ (6409/2048) (iadd (93474497/10000000000) (37620351/2500000000) (imul_nn (60988851/5000000000) (121978199/10000000000) pt228.2 hd29.1 (by norm_num)) (imul_nx (-5700641/2000000000) (5700641/2000000000) pt228.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-4999801871/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-999886771/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (93474497/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (37620351/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-916308511/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-180853331/1000000000) := imul_px (-916308511/5000000000) (-180853331/1000000000) hp29 hc29 (by norm_num)
  have hi29 : (1056693/625000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (6894643/2500000000) := imul_nn (1056693/625000000) (6894643/2500000000) hp29 hs29 (by norm_num)
  have hS29 : (-106139491/1000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-179485863/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (4466090721/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (5124967751/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (44170349/2500000000) (263275691/5000000000) hM hS29 (by norm_num)
  have e2 := imul_nn (62481110749/10000000000) (71707320081/10000000000) hT hI29 (by norm_num)
  have e3 := icmul (-26572946819/5000000000) (-5244746599/1000000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (9511898507/10000000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (19786405473/10000000000) := iadd (9511898507/10000000000) (19786405473/10000000000) (iadd (12531558429/2000000000) (72233871463/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3712695779/2500000000) (-125551369/250000000) hT hS29 (by norm_num)
  have f2 := imul_py (-2542464471/10000000000) (-1099077013/5000000000) hM hI29 (by norm_num)
  have f3 := icmul (30644097/625000000) (199944647/2500000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (-6726203839/5000000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (-2969895841/10000000000) := isub (-6726203839/5000000000) (-2969895841/10000000000) (isub (-1265262909/1000000000) (-2479590289/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (129/256) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (1/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (55633593/625000000) (909149851/10000000000) hM hr29 (by norm_num)
  have u2 := imul_nn (236532059/10000000000) (3014631/78125000) hT hi29 (by norm_num)
  have hY := iadd (1126669547/10000000000) (1295022619/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2564153801/1000000000) (-25301584113/10000000000) hT hr29 (by norm_num)
  have v2 := imul_py (-6840779/5000000000) (-8321457/10000000000) hM hi29 (by norm_num)
  have hYI := isub (-25633216553/10000000000) (-5057580511/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-100769043/400000000) (-1240081787/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1960212776103/10000000000) (-1959712586551/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1092977523/10000000000) (109310627/500000000) hT h2s (by norm_num)
  have g1 := imul_nx (8860513727/250000000) (359231930023/10000000000) hw hr29 (by norm_num)
  have g2 := imul_nn (923953/5000000000) (3014631/5000000000) hwi hi29 (by norm_num)
  have hZ := iadd (177211198493/5000000000) (71847591857/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-50081129/1250000000) (-1581349/80000000) hwi hr29 (by norm_num)
  have g4 := imul_py (-5405986919/10000000000) (-662660663/2000000000) hw hi29 (by norm_num)
  have hZI := isub (2912654283/10000000000) (2604159147/5000000000) g3 g4 (by norm_num)
  have hPR2 : (247071059/250000000) ≤ PRe2 29 σ t ∧ PRe2 29 σ t ≤ (20255363687/10000000000) := PRe2_encl 29 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-160017341/2000000000) ≤ PIm2 29 σ t ∧ PIm2 29 σ t ≤ (2465419717/2500000000) := PIm2_encl 29 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (247071059/250000000)^2 ≤ PRe2 29 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 29 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 29 σ t (129/256) (65/128) (229241/16384) (3074743/16777216) (247071059/250000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (229241/16384) ≤ t) (h4 : t ≤ (57317/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (229241/16384) ≤ t ∧ t ≤ (57317/4096) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp88 rp89 h1 h2
  have hx2r : (79448876409264464187/8192000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19864558474102661189/2048000000000000000) := imul_nn (79448876409264464187/8192000000000000000) (19864558474102661189/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1790311/524288) (1791129/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6995/2048) (409/524288) (by norm_num) hx2
  have hc2r : (-1925849937/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4812513023/5000000000) := cos_encl2 _ (6995/2048) (isub (-1925849937/2000000000) (-4812513023/5000000000) (imul_py (-9627139331/10000000000) (-24067841/25000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1055177/5000000000) (1055177/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2712725207/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-269770401/1000000000) := sin_encl2 _ (6995/2048) (iadd (-2712725207/10000000000) (-269770401/1000000000) (imul_py (-2705215021/10000000000) (-676303549/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-3755093/5000000000) (3755093/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1925849937/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4812513023/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2712725207/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-269770401/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1697624563/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-13221023/19531250) := imul_px (-1697624563/2500000000) (-13221023/19531250) hp2 hc2 (by norm_num)
  have hi2 : (-1913000117/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-75890497/400000000) := imul_px (-1913000117/10000000000) (-75890497/400000000) hp2 hs2 (by norm_num)
  have hS2 : (802375437/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (6310227/19531250) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1913000117/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-75890497/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp91 rp92 h1 h2
  have hx3r : (125923489833176275949/8192000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62969160549641015683/4096000000000000000) := imul_nn (125923489833176275949/8192000000000000000) (62969160549641015683/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1470705/524288) (1471759/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5747/2048) (527/524288) (by norm_num) hx3
  have hc3r : (-147593179/156250000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-73744851/78125000) := cos_encl2 _ (5747/2048) (isub (-147593179/156250000) (-73744851/78125000) (imul_py (-4721327289/5000000000) (-4721324903/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-1654439/5000000000) (1654439/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3282356549/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3301341211/10000000000) := sin_encl2 _ (5747/2048) (iadd (3282356549/10000000000) (3301341211/10000000000) (imul_nn (205740503/625000000) (205740607/625000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-9491499/10000000000) (9491499/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-147593179/156250000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-73744851/78125000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3282356549/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3301341211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5430276929/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5403229847/10000000000) := imul_px (-5430276929/10000000000) (-5403229847/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1878873431/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (379573711/2000000000) := imul_nn (1878873431/10000000000) (379573711/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2220775181/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-2172393623/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-17063343/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (60613/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp94 rp95 h1 h2
  have hx4r : (158897752818635525439/8192000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3972911694817987363/204800000000000000) := imul_nn (158897752818635525439/8192000000000000000) (3972911694817987363/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (286859/524288) (288117/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1123/2048) (629/524288) (by norm_num) hx4
  have hc4r : (66622273/78125000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8540164701/10000000000) := cos_encl2 _ (1123/2048) (isub (66622273/78125000) (8540164701/10000000000) (imul_nn (8533904751/10000000000) (4266955447/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-6253807/10000000000) (6253807/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5202469777/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2611475089/5000000000) := sin_encl2 _ (1123/2048) (iadd (5202469777/10000000000) (2611475089/5000000000) (imul_nn (5212708101/10000000000) (2606355927/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2559581/2500000000) (2559581/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (66622273/78125000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8540164701/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5202469777/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2611475089/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (421789457/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (33976181/80000000) := imul_nn (421789457/1000000000) (33976181/80000000) hp4 hc4 (by norm_num)
  have hi4 : (80412931/312500000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2597372341/10000000000) := imul_nn (80412931/312500000) (2597372341/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1997119389/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1037314501/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1269543553/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2597978471/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp97 rp98 h1 h2
  have hx5r : (368949156484091636247/16384000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9224815282703632183/409600000000000000) := imul_nn (368949156484091636247/16384000000000000000) (9224815282703632183/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (961767/262144) (962585/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7517/2048) (409/262144) (by norm_num) hx5
  have hc5r : (-4320957027/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1078270077/1250000000) := cos_encl2 _ (7517/2048) (isub (-4320957027/5000000000) (-1078270077/1250000000) (imul_py (-863404259/1000000000) (-107925401/125000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-983933/1250000000) (983933/1250000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-252929907/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2515825069/5000000000) := sin_encl2 _ (7517/2048) (iadd (-252929907/500000000) (-2515825069/5000000000) (imul_py (-504512721/1000000000) (-1261280267/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-1347093/1000000000) (1347093/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4320957027/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1078270077/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-252929907/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2515825069/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-960140373/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3809532801/10000000000) := imul_px (-960140373/2500000000) (-3809532801/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-562024139/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1111052593/5000000000) := imul_px (-562024139/2500000000) (-1111052593/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1843442103/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1734903799/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (5819811/200000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (75174657/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp100 rp101 h1 h2
  have hx6r : (410744732485094445161/16384000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20539655499559088113/819200000000000000) := imul_nn (410744732485094445161/16384000000000000000) (20539655499559088113/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1630559/262144) (1631393/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (6371/1024) (417/262144) (by norm_num) hx6
  have hc6r : (1996020171/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9982069027/10000000000) := cos_encl2 _ (6371/1024) (isub (1996020171/2000000000) (9982069027/10000000000) (imul_nn (4990539313/5000000000) (1247636407/1250000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-977771/10000000000) (977771/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-630545693/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18712203/312500000) := sin_encl2 _ (6371/1024) (iadd (-630545693/10000000000) (-18712203/312500000) (imul_py (-153667121/2500000000) (-122933541/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-15877209/10000000000) (15877209/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1996020171/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9982069027/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-630545693/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-18712203/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (803544283/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1011685319/2500000000) := imul_nn (803544283/2000000000) (1011685319/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-255623887/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-120528511/5000000000) := imul_px (-255623887/10000000000) (-120528511/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (135892457/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2311837477/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (35366663/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (134816263/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp103 rp104 h1 h2
  have hx7r : (446082388479374896339/16384000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27883433003363611167/1024000000000000000) := imul_nn (446082388479374896339/16384000000000000000) (27883433003363611167/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (68615/32768) (68729/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (1073/512) (57/32768) (by norm_num) hx7
  have hc7r : (-1256594167/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-999252561/2000000000) := cos_encl2 _ (1073/512) (isub (-1256594167/2500000000) (-999252561/2000000000) (imul_py (-626415441/1250000000) (-1002263189/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-752657/500000000) (752657/500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8644976217/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8662423727/10000000000) := sin_encl2 _ (1073/512) (iadd (8644976217/10000000000) (8662423727/10000000000) (imul_nn (346147737/400000000) (8653706519/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-1089651/1250000000) (1089651/1250000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1256594167/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-999252561/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8644976217/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8662423727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-377081311/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-232489737/1250000000) := imul_px (-377081311/2000000000) (-232489737/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (3218194599/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (324929697/1000000000) := imul_nn (3218194599/10000000000) (324929697/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (288872757/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (451919581/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1626780631/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3384113233/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp106 rp107 h1 h2
  have hx8r : (476693258456012944141/16384000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119187350844514229459/4096000000000000000) := imul_nn (476693258456012944141/16384000000000000000) (119187350844514229459/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4154453/1048576) (4158379/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (4059/1024) (1963/1048576) (by norm_num) hx8
  have hc8r : (-1704820201/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6791835831/10000000000) := cos_encl2 _ (4059/1024) (isub (-1704820201/2500000000) (-6791835831/10000000000) (imul_py (-6805564281/10000000000) (-3402776177/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-13716523/10000000000) (13716523/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7339697167/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-91427543/125000000) := sin_encl2 _ (4059/1024) (iadd (-7339697167/10000000000) (-91427543/125000000) (imul_py (-1831739181/2500000000) (-7326943883/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-12740443/10000000000) (12740443/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1704820201/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6791835831/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7339697167/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-91427543/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2391476397/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2362580339/10000000000) := imul_px (-2391476397/10000000000) (-2362580339/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-321747869/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2544289007/10000000000) := imul_px (-321747869/1250000000) (-2544289007/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-52565091/250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-955330379/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (67957831/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (419912113/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp109 rp110 h1 h2
  have hx9r : (125923489833229459861/4096000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125938321099231191187/4096000000000000000) := imul_nn (125923489833229459861/4096000000000000000) (125938321099231191187/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5882821/1048576) (5887035/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5747/1024) (2107/1048576) (by norm_num) hx9
  have hc9r : (62561899/80000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7845237003/10000000000) := cos_encl2 _ (5747/1024) (isub (62561899/80000000) (7845237003/10000000000) (imul_nn (3916364641/5000000000) (979093137/1250000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-12491907/10000000000) (12491907/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1558124751/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-775126043/1250000000) := sin_encl2 _ (5747/1024) (iadd (-1558124751/2500000000) (-775126043/1250000000) (imul_py (-124335199/200000000) (-3108373699/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-7869527/5000000000) (7869527/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (62561899/80000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7845237003/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1558124751/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-775126043/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2562379633/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1296365587/5000000000) := imul_nn (2562379633/10000000000) (1296365587/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2059745863/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2031822913/10000000000) := imul_px (-2059745863/10000000000) (-2031822913/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (459775993/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (42629401/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1380167553/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1191998687/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp112 rp113 h1 h2
  have hx10r : (52784690930283352951/1638400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65988634887595430673/2048000000000000000) := imul_nn (52784690930283352951/1638400000000000000) (65988634887595430673/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (840211/1048576) (844269/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1645/2048) (2029/1048576) (by norm_num) hx10
  have hc10r : (3464987891/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6957837287/10000000000) := cos_encl2 _ (1645/2048) (isub (3464987891/5000000000) (6957837287/10000000000) (imul_nn (3471950017/5000000000) (1388782607/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-3481063/2500000000) (3481063/2500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7182526101/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (720941259/1000000000) := sin_encl2 _ (1645/2048) (iadd (7182526101/10000000000) (720941259/1000000000) (imul_nn (7195962609/10000000000) (3597988041/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-3359127/2500000000) (3359127/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3464987891/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (6957837287/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7182526101/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (720941259/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1076190069/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1090280559/5000000000) := imul_nn (1076190069/5000000000) (1090280559/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (2230819703/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2259403911/10000000000) := imul_nn (2230819703/10000000000) (2259403911/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2612156131/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1431315767/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (17013043/200000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (133425653/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp115 rp116 h1 h2
  have hx11r : (274847955115678283797/8192000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137440163351035357371/4096000000000000000) := imul_nn (274847955115678283797/8192000000000000000) (137440163351035357371/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2238321/1048576) (2242703/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (547/256) (2191/1048576) (by norm_num) hx11
  have hc11r : (-5379583919/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2137719/4000000) := cos_encl2 _ (547/256) (isub (-5379583919/10000000000) (-2137719/4000000) (imul_py (-5361946563/10000000000) (-670241857/1250000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-4409339/2500000000) (4409339/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1685944279/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8452147403/10000000000) := sin_encl2 _ (547/256) (iadd (1685944279/2000000000) (8452147403/10000000000) (imul_nn (1688185037/2000000000) (8440943613/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-1120379/1000000000) (1120379/1000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5379583919/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2137719/4000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1685944279/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8452147403/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1606884469/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-790729873/5000000000) := imul_px (-1606884469/10000000000) (-790729873/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (498896817/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2524660753/10000000000) := imul_nn (498896817/2000000000) (2524660753/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (502635831/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (320292947/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (669027247/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3592065977/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp118 rp119 h1 h2
  have hx12r : (569642485303836109183/16384000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142427394445949980081/4096000000000000000) := imul_nn (569642485303836109183/16384000000000000000) (142427394445949980081/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (439391/131072) (439969/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (3435/1024) (289/131072) (by norm_num) hx12
  have hc12r : (-2444720627/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-305298159/312500000) := cos_encl2 _ (3435/1024) (isub (-2444720627/2500000000) (-305298159/312500000) (imul_py (-4887111839/5000000000) (-4887099959/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-465883/1000000000) (465883/1000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-266812459/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1045696129/5000000000) := sin_encl2 _ (3435/1024) (iadd (-266812459/1250000000) (-1045696129/5000000000) (imul_py (-1056474267/5000000000) (-528235849/2500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-10775569/5000000000) (10775569/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2444720627/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-305298159/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-266812459/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1045696129/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2795653081/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-345749999/1250000000) := imul_px (-2795653081/10000000000) (-345749999/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (-305112603/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-148031287/2500000000) := imul_px (-305112603/5000000000) (-148031287/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-1790381419/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-371207051/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2734911029/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2999940829/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp121 rp122 h1 h2
  have hx13r : (587991555653625175359/16384000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14701520232167410031/409600000000000000) := imul_nn (587991555653625175359/16384000000000000000) (14701520232167410031/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4688999/1048576) (4693913/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9163/2048) (2457/1048576) (by norm_num) hx13
  have hc13r : (-2382967823/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1168710881/5000000000) := cos_encl2 _ (9163/2048) (isub (-2382967823/10000000000) (-1168710881/5000000000) (imul_py (-2360198033/10000000000) (-36877993/156250000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-2276979/1000000000) (2276979/1000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9723012819/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9711925413/10000000000) := sin_encl2 _ (9163/2048) (iadd (-9723012819/10000000000) (-9711925413/10000000000) (imul_py (-1943496491/2000000000) (-9717455777/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-1382591/2500000000) (1382591/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2382967823/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1168710881/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9723012819/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9711925413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-654327809/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-63542237/1000000000) := imul_px (-654327809/10000000000) (-63542237/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2669795877/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2640163091/10000000000) := imul_px (-2669795877/10000000000) (-2640163091/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-611177307/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1060125287/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (4069697/625000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (179888869/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp124 rp125 h1 h2
  have hx14r : (7562251766226454139/204800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18907856120201123023/512000000000000000) := imul_nn (7562251766226454139/204800000000000000) (18907856120201123023/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2888289/524288) (2890655/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (11287/2048) (1183/524288) (by norm_num) hx14
  have hc14r : (7149727241/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1436244771/2000000000) := cos_encl2 _ (11287/2048) (isub (7149727241/10000000000) (1436244771/2000000000) (imul_nn (7165466427/10000000000) (7165484669/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-7869593/5000000000) (7869593/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-6991541223/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6959187159/10000000000) := sin_encl2 _ (11287/2048) (iadd (-6991541223/10000000000) (-6959187159/10000000000) (imul_py (-697537307/1000000000) (-435959707/625000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-16168153/10000000000) (16168153/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7149727241/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1436244771/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-6991541223/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-6959187159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1871850093/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (379916051/2000000000) := imul_nn (1871850093/10000000000) (379916051/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-115587833/625000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1821965327/10000000000) := imul_px (-115587833/625000000) (-1821965327/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-114571827/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-220670319/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-13939767/78125000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1462187589/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp127 rp128 h1 h2
  have hx15r : (620796136150656465311/16384000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (606317630377447703/16000000000000000) := imul_nn (620796136150656465311/16384000000000000000) (606317630377447703/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (200247/1048576) (205257/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (99/512) (2505/1048576) (by norm_num) hx15
  have hc15r : (2452255983/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9818233011/10000000000) := cos_encl2 _ (99/512) (isub (2452255983/2500000000) (9818233011/10000000000) (imul_nn (9813614469/10000000000) (4906821237/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-4590537/10000000000) (4590537/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (237264701/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1945011779/10000000000) := sin_encl2 _ (99/512) (iadd (237264701/1250000000) (1945011779/10000000000) (imul_nn (1921561951/10000000000) (480391859/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-23444343/10000000000) (23444343/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2452255983/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9818233011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (237264701/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1945011779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2479657401/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1254191577/5000000000) := imul_nn (2479657401/10000000000) (1254191577/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (14994743/312500000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (496915767/10000000000) := imul_nn (14994743/312500000) (496915767/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (953399133/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (457542567/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1630573/12500000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-482635911/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp130 rp131 h1 h2
  have hx16r : (317795505637377189461/8192000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39729116948167206573/1024000000000000000) := imul_nn (317795505637377189461/8192000000000000000) (39729116948167206573/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (286859/262144) (288117/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1123/1024) (629/262144) (by norm_num) hx16
  have hc16r : (454416611/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2293437399/5000000000) := cos_encl2 _ (1123/1024) (isub (454416611/1000000000) (2293437399/5000000000) (imul_nn (2282756941/5000000000) (2282763513/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-5336943/2500000000) (5336943/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1110747919/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (356316737/400000000) := sin_encl2 _ (1123/1024) (iadd (1110747919/1250000000) (356316737/400000000) (imul_nn (4448469041/5000000000) (1779392739/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-1095473/1000000000) (1095473/1000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (454416611/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2293437399/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1110747919/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (356316737/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (222339553/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (567183539/5000000000) := imul_nn (222339553/2000000000) (567183539/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (86955693/400000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1101496099/5000000000) := imul_nn (86955693/400000000) (1101496099/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (3018496031/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3422079913/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (34777357/400000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (154715047/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp133 rp134 h1 h2
  have hx17r : (162372165051143881379/4096000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162391289241321431187/4096000000000000000) := imul_nn (162372165051143881379/4096000000000000000) (162391289241321431187/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2036797/1048576) (2041795/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3983/2048) (2499/1048576) (by norm_num) hx17
  have hc17r : (-735172531/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3631483013/10000000000) := cos_encl2 _ (3983/2048) (isub (-735172531/2000000000) (-3631483013/10000000000) (imul_py (-3653678023/10000000000) (-730733529/2000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-2773079/1250000000) (2773079/1250000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9299898387/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (186346799/200000000) := sin_encl2 _ (3983/2048) (iadd (9299898387/10000000000) (186346799/200000000) (imul_nn (186172119/200000000) (9308632387/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-8707563/10000000000) (8707563/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-735172531/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3631483013/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9299898387/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (186346799/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-440857927/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-861482439/10000000000) := imul_px (-440857927/5000000000) (-861482439/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (68943073/312500000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (279364571/1250000000) := imul_nn (68943073/312500000) (279364571/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (2136780177/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1280298737/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (3075612261/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (217039809/625000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp136 rp137 h1 h2
  have hx18r : (82823964018957380623/2048000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8283371902369289401/204800000000000000) := imul_nn (82823964018957380623/2048000000000000000) (8283371902369289401/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2875415/1048576) (2880489/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5621/2048) (2537/1048576) (by norm_num) hx18
  have hc18r : (-4615872677/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1842602007/2000000000) := cos_encl2 _ (5621/2048) (isub (-4615872677/5000000000) (-1842602007/2000000000) (imul_py (-1152798899/1250000000) (-9222364197/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-4677081/5000000000) (4677081/5000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (768775029/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3888513093/10000000000) := sin_encl2 _ (5621/2048) (iadd (768775029/2000000000) (3888513093/10000000000) (imul_nn (193309423/500000000) (1933099889/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-4462663/2000000000) (4462663/2000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4615872677/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1842602007/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (768775029/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3888513093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1075757689/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2123040181/10000000000) := imul_px (-1075757689/5000000000) (-2123040181/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (885780147/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (453121019/5000000000) := imul_nn (885780147/10000000000) (453121019/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (-14735201/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (437557293/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (495174051/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2189439491/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp139 rp140 h1 h2
  have hx19r : (674986136022878156259/16384000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21095801121116774689/512000000000000000) := imul_nn (674986136022878156259/16384000000000000000) (21095801121116774689/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1834127/524288) (1836913/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3585/1024) (1393/524288) (by norm_num) hx19
  have hc19r : (-9370481173/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4675879683/5000000000) := cos_encl2 _ (3585/1024) (isub (-9370481173/10000000000) (-4675879683/5000000000) (imul_py (-9361136791/10000000000) (-2340275937/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-4672191/5000000000) (4672191/5000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-885461909/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-139683653/400000000) := sin_encl2 _ (3585/1024) (iadd (-885461909/2500000000) (-139683653/400000000) (imul_py (-439621961/1250000000) (-3516963273/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-6217987/2500000000) (6217987/2500000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9370481173/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4675879683/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-885461909/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-139683653/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2125153311/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2096650053/10000000000) := imul_px (-2125153311/10000000000) (-2096650053/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-401631949/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-782921499/10000000000) := imul_px (-401631949/5000000000) (-782921499/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-16717879/78125000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-41477319/250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (315812851/1000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3595957483/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp142 rp143 h1 h2
  have hx20r : (686744662121574505809/16384000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171706386723345458179/4096000000000000000) := imul_nn (686744662121574505809/16384000000000000000) (171706386723345458179/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1105225/262144) (1106615/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (135/32) (695/262144) (by norm_num) hx20
  have hc20r : (-4761682549/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714971937/10000000000) := cos_encl2 _ (135/32) (isub (-4761682549/10000000000) (-4714971937/10000000000) (imul_py (-473833557/1000000000) (-1184579729/2500000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-23346979/10000000000) (23346979/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4409353283/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4396775463/5000000000) := sin_encl2 _ (135/32) (iadd (-4409353283/5000000000) (-4396775463/5000000000) (imul_py (-8806144221/10000000000) (-8806113271/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-2512469/2000000000) (2512469/2000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4761682549/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4714971937/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4409353283/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4396775463/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-526179157/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1029910629/10000000000) := imul_px (-526179157/5000000000) (-1029910629/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-974491587/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1920811341/10000000000) := imul_px (-974491587/5000000000) (-1920811341/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1596123413/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2689003389/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (151143167/1250000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (837573071/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp145 rp146 h1 h2
  have hx21r : (697929368145939266921/16384000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1090643078519030309/25600000000000000) := imul_nn (697929368145939266921/16384000000000000000) (1090643078519030309/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5137091/1048576) (5142845/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (10039/2048) (2877/1048576) (by norm_num) hx21
  have hc21r : (1856396267/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1910295793/10000000000) := cos_encl2 _ (10039/2048) (isub (1856396267/10000000000) (1910295793/10000000000) (imul_nn (376668497/2000000000) (75333983/400000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-13473109/5000000000) (13473109/5000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2456553981/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1226980523/1250000000) := sin_encl2 _ (10039/2048) (iadd (-2456553981/2500000000) (-1226980523/1250000000) (imul_py (-4910524269/5000000000) (-982101157/1000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-2583693/5000000000) (2583693/5000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1856396267/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1910295793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2456553981/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1226980523/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (395576829/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (205966393/5000000000) := imul_nn (395576829/10000000000) (205966393/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-423781543/2000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-104582211/500000000) := imul_px (-423781543/2000000000) (-104582211/500000000) hp21 hs21 (by norm_num)
  have hS21 : (-2796669997/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2277070603/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-909762379/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-208249039/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp148 rp149 h1 h2
  have hx22r : (708593663050097543893/16384000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177169280299190011521/4096000000000000000) := imul_nn (708593663050097543893/16384000000000000000) (177169280299190011521/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2909803/524288) (2912661/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (2843/512) (1429/524288) (by norm_num) hx22
  have hc22r : (232203847/312500000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7466921501/10000000000) := cos_encl2 _ (2843/512) (isub (232203847/312500000) (7466921501/10000000000) (imul_nn (1862177117/2500000000) (7448736137/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-4546341/2500000000) (4546341/2500000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6692358189/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3325864417/5000000000) := sin_encl2 _ (2843/512) (iadd (-6692358189/10000000000) (-3325864417/5000000000) (imul_py (-208501747/312500000) (-6672031119/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-4060457/2000000000) (4060457/2000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (232203847/312500000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7466921501/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6692358189/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3325864417/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (773196939/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1572848021/10000000000) := imul_nn (773196939/5000000000) (1572848021/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1409692379/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-692158049/5000000000) := imul_px (-1409692379/10000000000) (-692158049/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1250276119/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-352111291/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1159727379/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-56275443/312500000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (863927/4194304) := rpow_mid 23 (by norm_num) rp151 rp152 h1 h2
  have hx23r : (359391914776798935823/8192000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179717121974462503899/4096000000000000000) := imul_nn (359391914776798935823/8192000000000000000) (179717121974462503899/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (808909/131072) (809651/131072) hx23r (by norm_num)
  have hd23 := dtrig _ (12645/2048) (371/131072) (by norm_num) hx23
  have hc23r : (9937681043/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (497193589/500000000) := cos_encl2 _ (12645/2048) (isub (9937681043/10000000000) (497193589/500000000) (imul_nn (19881513/20000000) (9940796323/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-3075457/10000000000) (3075457/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1114677159/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1058397849/10000000000) := sin_encl2 _ (12645/2048) (iadd (-1114677159/10000000000) (-1058397849/10000000000) (imul_py (-1086539681/10000000000) (-1086535327/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-14068739/5000000000) (14068739/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9937681043/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (497193589/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1114677159/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1058397849/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (2022005663/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1024100699/5000000000) := imul_nn (2022005663/10000000000) (1024100699/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-229597019/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-215350687/10000000000) := imul_px (-229597019/10000000000) (-215350687/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (96466193/1250000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (20999669/156250000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2549051777/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-2016164863/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1691193/8388608) := rpow_mid 24 (by norm_num) rp154 rp155 h1 h2
  have hx24r : (728540238122576856241/16384000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (182156511394104634231/4096000000000000000) := imul_nn (728540238122576856241/16384000000000000000) (182156511394104634231/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (31727/65536) (32081/65536) hx24r (by norm_num)
  have hd24 := dtrig _ (997/2048) (177/65536) (by norm_num) hx24
  have hc24r : (4412799833/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4425450713/5000000000) := cos_encl2 _ (997/2048) (isub (4412799833/5000000000) (4425450713/5000000000) (imul_nn (2209558607/2500000000) (1104783333/1250000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-6317381/5000000000) (6317381/5000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4654257681/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4702015627/10000000000) := sin_encl2 _ (997/2048) (iadd (4654257681/10000000000) (4702015627/10000000000) (imul_nn (2339064061/5000000000) (2339072593/5000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-23870441/10000000000) (23870441/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4412799833/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4425450713/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4654257681/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4702015627/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (109833659/625000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (178439409/1000000000) := imul_nn (109833659/625000000) (178439409/1000000000) hp24 hc24 (by norm_num)
  have hi24 : (57921747/625000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (118494271/1250000000) := imul_nn (57921747/625000000) (118494271/1250000000) hp24 hs24 (by norm_num)
  have hS24 : (316133511/1250000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1564186453/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-64892153/400000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-213642139/2000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3313519/16777216) := rpow_mid 25 (by norm_num) rp157 rp158 h1 h2
  have hx25r : (92237289121049329087/2048000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (184496305654022147383/4096000000000000000) := imul_nn (92237289121049329087/2048000000000000000) (184496305654022147383/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1106705/1048576) (1112303/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (2167/2048) (2799/1048576) (by norm_num) hx25
  have hc25r : (976392057/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1232125101/2500000000) := cos_encl2 _ (2167/2048) (isub (976392057/2000000000) (1232125101/2500000000) (imul_nn (2452610803/5000000000) (4905239083/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-23261321/10000000000) (23261321/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1087644071/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1090921383/1250000000) := sin_encl2 _ (2167/2048) (iadd (1087644071/1250000000) (1090921383/1250000000) (imul_nn (2178561573/2500000000) (435713867/500000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-3273431/2500000000) (3273431/2500000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (976392057/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (1232125101/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1087644071/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (1090921383/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (476071859/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (194676873/2000000000) := imul_nn (476071859/5000000000) (194676873/2000000000) hp25 hc25 (by norm_num)
  have hi25 : (1697012527/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (861832793/5000000000) := imul_nn (1697012527/10000000000) (861832793/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (1740605903/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4101757271/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (37354351/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (655454891/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3248675/16777216) := rpow_mid 26 (by norm_num) rp160 rp161 h1 h2
  have hx26r : (746889308472365922417/16384000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (186744319269828811777/4096000000000000000) := imul_nn (746889308472365922417/16384000000000000000) (186744319269828811777/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1682129/1048576) (1687855/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3291/2048) (2863/1048576) (by norm_num) hx26
  have hc26r : (-97144973/2500000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-83501701/2500000000) := cos_encl2 _ (3291/2048) (isub (-97144973/2500000000) (-83501701/2500000000) (imul_py (-180647011/5000000000) (-180646337/5000000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-2728587/1000000000) (2728587/1000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4996223741/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2498614417/2500000000) := sin_encl2 _ (3291/2048) (iadd (4996223741/5000000000) (2498614417/2500000000) (imul_nn (9993433949/10000000000) (9993471201/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-986467/10000000000) (986467/10000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-97144973/2500000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-83501701/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4996223741/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (2498614417/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-75243103/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-31928893/5000000000) := imul_px (-75243103/10000000000) (-31928893/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (1910426893/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (967643999/5000000000) := imul_nn (1910426893/10000000000) (967643999/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (3405968703/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (807579897/2000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (397027119/2000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2590742889/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3187477/16777216) := rpow_mid 27 (by norm_num) rp163 rp164 h1 h2
  have hx27r : (94442617374935218943/2048000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (188907481648821710593/4096000000000000000) := imul_nn (94442617374935218943/2048000000000000000) (188907481648821710593/4096000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (279423/131072) (280193/131072) hx27r (by norm_num)
  have hd27 := dtrig _ (1093/512) (385/131072) (by norm_num) hx27
  have hc27r : (-5370274569/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2660301313/5000000000) := cos_encl2 _ (1093/512) (isub (-5370274569/10000000000) (-2660301313/5000000000) (imul_py (-334090633/625000000) (-5345427067/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_px (-24824441/10000000000) (24824441/10000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8435662317/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8467101339/10000000000) := sin_encl2 _ (1093/512) (iadd (8435662317/10000000000) (8467101339/10000000000) (imul_nn (4225681799/5000000000) (4225700029/5000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-15701281/10000000000) (15701281/10000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-5370274569/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-2660301313/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8435662317/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (8467101339/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-510145029/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-31185029/312500000) := imul_px (-510145029/5000000000) (-31185029/312500000) hp27 hc27 (by norm_num)
  have hi27 : (1582174907/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1608651327/10000000000) := imul_nn (1582174907/10000000000) (1608651327/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (477135729/2000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3039978557/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (1783655251/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (524924277/1250000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (782399/4194304) := rpow_mid 28 (by norm_num) rp166 rp167 h1 h2
  have hx28r : (381938947058428539089/8192000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (23873995738720469121/512000000000000000) := imul_nn (381938947058428539089/8192000000000000000) (23873995738720469121/512000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (1384699/524288) (1387781/524288) hx28r (by norm_num)
  have hd28 := dtrig _ (5415/2048) (1541/524288) (by norm_num) hx28
  have hc28r : (-1760314969/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4386740297/5000000000) := cos_encl2 _ (5415/2048) (isub (-1760314969/2000000000) (-4386740297/5000000000) (imul_py (-8787546699/10000000000) (-439375437/500000000) pt78.1 hd28.1 (by norm_num)) (imul_px (-7014073/5000000000) (7014073/5000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (4746888289/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (149955189/312500000) := sin_encl2 _ (5415/2048) (iadd (4746888289/10000000000) (149955189/312500000) (imul_nn (238635843/500000000) (4772737477/10000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-25828571/10000000000) (25828571/10000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-1760314969/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-4386740297/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (4746888289/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (149955189/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-1641832199/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1615424489/10000000000) := imul_px (-1641832199/10000000000) (-1615424489/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (218506199/2500000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (895117111/10000000000) := imul_nn (218506199/2500000000) (895117111/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (371923223/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (356138517/2500000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (2220667649/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (5094511327/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3074743/16777216) := rpow_mid 29 (by norm_num) rp169 rp170 h1 h2
  have hx29r : (96490282920214053031/2048000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (1544026360699090983/32768000000000000) := imul_nn (96490282920214053031/2048000000000000000) (1544026360699090983/32768000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (410501/131072) (411259/131072) hx29r (by norm_num)
  have hd29 := dtrig _ (1605/512) (379/131072) (by norm_num) hx29
  have hc29r : (-1999992873/2000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9999527749/10000000000) := cos_encl2 _ (1605/512) (isub (-1999992873/2000000000) (-9999527749/10000000000) (imul_py (-124997087/125000000) (-4999862577/5000000000) pt81.1 hd29.1 (by norm_num)) (imul_px (-39481/2000000000) (39481/2000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (39354737/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (12148061/1250000000) := sin_encl2 _ (1605/512) (iadd (39354737/10000000000) (12148061/1250000000) (imul_nn (68269469/10000000000) (17067439/2500000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-7228683/2500000000) (7228683/2500000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-1999992873/2000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9999527749/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (39354737/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (12148061/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-1832683113/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-904326347/5000000000) := imul_px (-1832683113/10000000000) (-904326347/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (7118241/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (17810901/10000000000) := imul_nn (7118241/10000000000) (17810901/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-1088836667/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-192049313/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (4448453539/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (1278080557/2500000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (94524271/5000000000) (270082533/5000000000) hM hS29 (by norm_num)
  have e2 := imul_nn (31120847709/5000000000) (71538811803/10000000000) hT hI29 (by norm_num)
  have e3 := icmul (-53147810277/10000000000) (-26225464063/5000000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (9282933683/10000000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (19628048743/10000000000) := iadd (9282933683/10000000000) (19628048743/10000000000) (iadd (1560768599/250000000) (72078976869/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3809133987/2500000000) (-335888493/625000000) hT hS29 (by norm_num)
  have f2 := imul_py (-1268095553/5000000000) (-1094736613/5000000000) hM hI29 (by norm_num)
  have f3 := icmul (206428989/10000000000) (516516129/10000000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (-13563578851/10000000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (-3044453771/10000000000) := isub (-13563578851/10000000000) (-3044453771/10000000000) (isub (-6523531361/5000000000) (-1419012391/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (129/256) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (1/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (890196247/10000000000) (909182639/10000000000) hM hr29 (by norm_num)
  have u2 := imul_nn (99596721/10000000000) (249235209/10000000000) hT hi29 (by norm_num)
  have hY := iadd (123724121/1250000000) (144802231/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6411370727/2500000000) (-25306234877/10000000000) hT hr29 (by norm_num)
  have v2 := imul_py (-8835877/10000000000) (-3503509/10000000000) hM hi29 (by norm_num)
  have hYI := isub (-25641979399/10000000000) (-25297399/10000000) v1 v2 (by norm_num)
  have hm := imul_py (-100769043/400000000) (-1240081787/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-490168489367/2500000000) (-1960173713601/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1093106269/10000000000) (136654377/625000000) hT h2s (by norm_num)
  have g1 := imul_nx (354527346781/10000000000) (89832351299/2500000000) hw hr29 (by norm_num)
  have g2 := imul_nn (778099/10000000000) (3894301/10000000000) hwi hi29 (by norm_num)
  have hZ := iadd (4431601561/125000000) (359333299497/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-400710671/10000000000) (-197704959/10000000000) hwi hr29 (by norm_num)
  have g4 := imul_py (-139685479/400000000) (-1395298889/10000000000) hw hi29 (by norm_num)
  have hZI := isub (497294109/5000000000) (205902001/625000000) g3 g4 (by norm_num)
  have hPR2 : (4861241869/5000000000) ≤ PRe2 29 σ t ∧ PRe2 29 σ t ≤ (5041429803/2500000000) := PRe2_encl 29 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-912021339/10000000000) ≤ PIm2 29 σ t ∧ PIm2 29 σ t ≤ (38226573/39062500) := PIm2_encl 29 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4861241869/5000000000)^2 ≤ PRe2 29 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 29 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 29 σ t (129/256) (65/128) (57317/4096) (3074743/16777216) (4861241869/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (57317/4096) ≤ t) (h4 : t ≤ (229295/16384)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57317/4096) ≤ t ∧ t ≤ (229295/16384) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19864558474050502719/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (15893518276669643203/1638400000000000000) := imul_nn (19864558474050502719/2048000000000000000) (15893518276669643203/1638400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3582255/1048576) (3583697/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3499/1024) (721/1048576) (by norm_num) hx2
  have hc2r : (-4812518043/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2405323553/2500000000) := cos_encl2 _ (3499/1024) (isub (-4812518043/5000000000) (-2405323553/2500000000) (imul_py (-9623166287/10000000000) (-9623164011/10000000000) pt229.1 hd2.1 (by norm_num)) (imul_nx (-1869799/10000000000) (1869799/10000000000) pt229.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-436149/1600000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1356348421/5000000000) := sin_encl2 _ (3499/1024) (iadd (-436149/1600000) (-1356348421/5000000000) (imul_py (-42489287/156250000) (-679828431/2500000000) pt229.2 hd2.1 (by norm_num)) (imul_nx (-3308441/5000000000) (3308441/5000000000) pt229.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4812518043/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2405323553/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-436149/1600000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1356348421/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6805929891/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-848110653/1250000000) := imul_px (-6805929891/10000000000) (-848110653/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-1927524927/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-382595861/2000000000) := imul_px (-1927524927/10000000000) (-382595861/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3194070109/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (401889347/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1927524927/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-382595861/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31484580274768320713/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (50381260946071625141/3276800000000000000) := imul_nn (31484580274768320713/2048000000000000000) (50381260946071625141/3276800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2943309/1048576) (2945715/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5751/2048) (1203/1048576) (by norm_num) hx3
  have hc3r : (-4726410717/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4722652131/5000000000) := cos_encl2 _ (5751/2048) (isub (-4726410717/5000000000) (-4722652131/5000000000) (imul_py (-4724532979/5000000000) (-4724529869/5000000000) pt230.1 hd3.1 (by norm_num)) (imul_px (-938869/2500000000) (938869/2500000000) pt230.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (815639493/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (205265087/625000000) := sin_encl2 _ (5751/2048) (iadd (815639493/2500000000) (205265087/625000000) (imul_nn (818349651/2500000000) (81835019/250000000) pt230.2 hd3.1 (by norm_num)) (imul_nx (-1355079/1250000000) (1355079/1250000000) pt230.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4726410717/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4722652131/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (815639493/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (205265087/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-85274853/156250000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5429895157/10000000000) := imul_px (-85274853/156250000) (-5429895157/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (37511439/200000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (379231641/2000000000) := imul_nn (37511439/200000000) (379231641/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2263520483/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-2214780381/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-51952977/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-168211/100000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39729116948127657843/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3178703655331892501/163840000000000000) := imul_nn (39729116948127657843/2048000000000000000) (3178703655331892501/163840000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (576113/1048576) (578959/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (141/256) (1423/1048576) (by norm_num) hx4
  have hc4r : (1702809793/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8528261439/10000000000) := cos_encl2 _ (141/256) (isub (1702809793/2000000000) (8528261439/10000000000) (imul_nn (4260575639/5000000000) (4260579563/5000000000) pt231.1 hd4.1 (by norm_num)) (imul_px (-7102313/10000000000) (7102313/10000000000) pt231.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2610981169/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (209803797/400000000) := sin_encl2 _ (141/256) (iadd (2610981169/5000000000) (209803797/400000000) (imul_nn (5233526221/10000000000) (2616765521/5000000000) pt231.2 hd4.1 (by norm_num)) (imul_px (-11563883/10000000000) (11563883/10000000000) pt231.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1702809793/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8528261439/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2610981169/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (209803797/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (846806547/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4264131737/10000000000) := imul_nn (846806547/2000000000) (4264131737/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2596879531/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (327818511/1250000000) := imul_nn (2596879531/10000000000) (327818511/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (492628063/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (512337839/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1272463277/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (651431747/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (92248152826931832939/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (7380721322635620641/327680000000000000) := imul_nn (92248152826931832939/4096000000000000000) (7380721322635620641/327680000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (962583/262144) (963305/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7523/2048) (361/262144) (by norm_num) hx5
  have hc5r : (-862620739/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-430611713/500000000) := cos_encl2 _ (7523/2048) (isub (-862620739/1000000000) (-430611713/500000000) (imul_py (-538701557/625000000) (-4309608369/5000000000) pt232.1 hd5.1 (by norm_num)) (imul_nx (-3491239/5000000000) (3491239/5000000000) pt232.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5082270153/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-158078943/312500000) := sin_encl2 _ (7523/2048) (iadd (-5082270153/10000000000) (-158078943/312500000) (imul_py (-5070400569/10000000000) (-63379947/125000000) pt232.2 hd5.1 (by norm_num)) (imul_nx (-741849/625000000) (741849/625000000) pt232.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-862620739/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-430611713/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5082270153/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-158078943/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3857758719/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1913684449/5000000000) := imul_px (-3857758719/10000000000) (-1913684449/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-227286119/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1124031533/5000000000) := imul_px (-227286119/1000000000) (-1124031533/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1887246467/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-889008771/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (68016341/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (178831961/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102698277497690894357/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (16433659499874037751/655360000000000000) := imul_nn (102698277497690894357/4096000000000000000) (16433659499874037751/655360000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1631321/262144) (1632167/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (3187/512) (423/262144) (by norm_num) hx6
  have hc6r : (9981891557/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9983793857/10000000000) := cos_encl2 _ (3187/512) (isub (9981891557/10000000000) (9983793857/10000000000) (imul_nn (623927263/625000000) (4991424603/5000000000) pt233.1 hd6.1 (by norm_num)) (imul_nx (-944651/10000000000) (944651/10000000000) pt233.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-75191613/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-11386303/200000000) := sin_encl2 _ (3187/512) (iadd (-75191613/1250000000) (-11386303/200000000) (imul_py (-585424409/10000000000) (-117084729/2000000000) pt233.2 hd6.1 (by norm_num)) (imul_px (-3221699/2000000000) (3221699/2000000000) pt233.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9981891557/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9983793857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-75191613/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-11386303/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (4046666353/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (4075868113/10000000000) := imul_nn (4046666353/10000000000) (4075868113/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-245574861/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-23080079/1000000000) := imul_px (-245574861/10000000000) (-23080079/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (1079709943/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2297850571/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (26490503/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (31715783/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (111533732013349841143/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (22309373381392114809/819200000000000000) := imul_nn (111533732013349841143/4096000000000000000) (22309373381392114809/819200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2198737/1048576) (2202415/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2149/1024) (1839/1048576) (by norm_num) hx7
  have hc7r : (-5051805759/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-156921743/312500000) := cos_encl2 _ (2149/1024) (isub (-5051805759/10000000000) (-156921743/312500000) (imul_py (-5036654641/10000000000) (-2518323447/5000000000) pt234.1 hd7.1 (by norm_num)) (imul_px (-7575559/5000000000) (7575559/5000000000) pt234.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8630141181/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8647821111/10000000000) := sin_encl2 _ (2149/1024) (iadd (8630141181/10000000000) (8647821111/10000000000) (imul_nn (4319487251/5000000000) (863898779/1000000000) pt234.2 hd7.1 (by norm_num)) (imul_nx (-8833321/10000000000) (8833321/10000000000) pt234.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5051805759/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-156921743/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8630141181/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8647821111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1909403823/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1883574223/10000000000) := imul_px (-1909403823/10000000000) (-1883574223/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (809296283/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (204285649/625000000) := imul_nn (809296283/2500000000) (204285649/625000000) hp7 hs7 (by norm_num)
  have hS7 : (250016063/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (103569087/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (652735127/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (848858379/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (119187350844409568617/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (95361109659936459493/3276800000000000000) := imul_nn (119187350844409568617/4096000000000000000) (95361109659936459493/3276800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1039507/262144) (1040493/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8125/2048) (493/262144) (by norm_num) hx8
  have hc8r : (-6794304343/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6766646199/10000000000) := cos_encl2 _ (8125/2048) (isub (-6794304343/10000000000) (-6766646199/10000000000) (imul_py (-6780481267/10000000000) (-271218771/400000000) pt235.1 hd8.1 (by norm_num)) (imul_nx (-3455769/2500000000) (3455769/2500000000) pt235.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-736292677/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3668705201/5000000000) := sin_encl2 _ (8125/2048) (iadd (-736292677/1000000000) (-3668705201/5000000000) (imul_py (-3675087543/5000000000) (-3675081043/5000000000) pt235.2 hd8.1 (by norm_num)) (imul_nx (-3187921/2500000000) (3187921/2500000000) pt235.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6794304343/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6766646199/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-736292677/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3668705201/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2402150309/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2373015773/10000000000) := imul_px (-2402150309/10000000000) (-2373015773/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2603188777/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2573178811/10000000000) := imul_px (-2603188777/10000000000) (-2573178811/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1076067123/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-78349577/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (330243429/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (164450941/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31484580274781618257/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (100762521892102573349/3276800000000000000) := imul_nn (31484580274781618257/1024000000000000000) (100762521892102573349/3276800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (735825/131072) (736303/131072) hx9r (by norm_num)
  have hd9 := dtrig _ (11501/2048) (239/131072) (by norm_num) hx9
  have hc9r : (392132401/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1966308727/2500000000) := cos_encl2 _ (11501/2048) (isub (392132401/500000000) (1966308727/2500000000) (imul_nn (1570786987/2000000000) (7853947993/10000000000) pt236.1 hd9.1 (by norm_num)) (imul_nx (-2257383/2000000000) (2257383/2000000000) pt236.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3102136349/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-617562023/1000000000) := sin_encl2 _ (11501/2048) (iadd (-3102136349/5000000000) (-617562023/1000000000) (imul_py (-618995161/1000000000) (-3094970659/5000000000) pt236.2 hd9.1 (by norm_num)) (imul_px (-223767/156250000) (223767/156250000) pt236.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (392132401/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1966308727/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3102136349/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-617562023/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (40498019/156250000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (131087311/500000000) := imul_nn (40498019/156250000) (131087311/500000000) hp9 hc9 (by norm_num)
  have hi9 : (-1034045943/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1020473227/5000000000) := imul_px (-1034045943/5000000000) (-1020473227/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (43973897/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (132601359/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-351901257/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1218691749/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13197726977508608587/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (52797124889827430871/1638400000000000000) := imul_nn (13197726977508608587/409600000000000000) (52797124889827430871/1638400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (422095/524288) (424241/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1653/2048) (1073/524288) (by norm_num) hx10
  have hc10r : (862619223/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (277221337/400000000) := cos_encl2 _ (1653/2048) (isub (862619223/1250000000) (277221337/400000000) (imul_nn (3457868181/5000000000) (6915750847/10000000000) pt237.1 hd10.1 (by norm_num)) (imul_px (-7391289/5000000000) (7391289/5000000000) pt237.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1802219243/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3618599723/5000000000) := sin_encl2 _ (1653/2048) (iadd (1802219243/2500000000) (3618599723/5000000000) (imul_nn (1444606129/2000000000) (7223045773/10000000000) pt237.2 hd10.1 (by norm_num)) (imul_px (-14153673/10000000000) (14153673/10000000000) pt237.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (862619223/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (277221337/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1802219243/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3618599723/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (270341497/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2191628121/10000000000) := imul_nn (270341497/1250000000) (2191628121/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (2259233901/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2288604477/10000000000) := imul_nn (2259233901/10000000000) (2288604477/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1301235473/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (713658729/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (851628873/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (133739091/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68720081675465262289/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (109965079315301401917/3276800000000000000) := imul_nn (68720081675465262289/2048000000000000000) (109965079315301401917/3276800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1121185/524288) (1123423/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (137/64) (1119/524288) (by norm_num) hx11
  have hc11r : (-1353212217/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5376894857/10000000000) := cos_encl2 _ (137/64) (isub (-1353212217/2500000000) (-5376894857/10000000000) (imul_py (-5394878007/10000000000) (-2697432859/5000000000) pt238.1 hd11.1 (by norm_num)) (imul_px (-17970861/10000000000) (17970861/10000000000) pt238.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8408400571/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (16467673/19531250) := sin_encl2 _ (137/64) (iadd (8408400571/10000000000) (16467673/19531250) (imul_nn (1052489373/1250000000) (8419934163/10000000000) pt238.2 hd11.1 (by norm_num)) (imul_nx (-11514413/10000000000) (11514413/10000000000) pt238.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1353212217/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5376894857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8408400571/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (16467673/19531250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1632036001/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1606079641/10000000000) := imul_px (-1632036001/10000000000) (-1606079641/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (502318209/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (101687137/400000000) := imul_nn (502318209/2000000000) (101687137/400000000) hp11 hs11 (by norm_num)
  have hS11 : (194086989/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (49942211/400000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1681609959/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3612091153/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (142427394445845089971/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (113955334052668844087/3276800000000000000) := imul_nn (142427394445845089971/4096000000000000000) (113955334052668844087/3276800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (219959/65536) (220233/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (3439/1024) (137/65536) (by norm_num) hx12
  have hc12r : (-390815689/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9761377279/10000000000) := cos_encl2 _ (3439/1024) (isub (-390815689/400000000) (-9761377279/10000000000) (imul_py (-4882947711/5000000000) (-4882937041/5000000000) pt239.1 hd12.1 (by norm_num)) (imul_nx (-4496803/10000000000) (4496803/10000000000) pt239.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-434305607/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2130693019/10000000000) := sin_encl2 _ (3439/1024) (iadd (-434305607/2000000000) (-2130693019/10000000000) (imul_py (-1075556439/5000000000) (-134444261/625000000) pt239.2 hd12.1 (by norm_num)) (imul_nx (-20415157/10000000000) (20415157/10000000000) pt239.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-390815689/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9761377279/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-434305607/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2130693019/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-705117747/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1395322829/5000000000) := imul_px (-705117747/2500000000) (-1395322829/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-25074661/400000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-304568149/5000000000) := imul_px (-25074661/400000000) (-304568149/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1850036043/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1542090383/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2736353393/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (600590971/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (147015202321569152883/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (11762601258386957737/327680000000000000) := imul_nn (147015202321569152883/4096000000000000000) (11762601258386957737/327680000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4693783/1048576) (4698345/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2293/512) (2281/1048576) (by norm_num) hx13
  have hc13r : (-2338632701/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1148152507/5000000000) := cos_encl2 _ (2293/512) (isub (-2338632701/10000000000) (-1148152507/5000000000) (imul_py (-5793679/25000000) (-463493223/2000000000) pt240.1 hd13.1 (by norm_num)) (imul_nx (-21161101/10000000000) (21161101/10000000000) pt240.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9732801823/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9722696267/10000000000) := sin_encl2 _ (2293/512) (iadd (-9732801823/10000000000) (-9722696267/10000000000) (imul_py (-4863880277/5000000000) (-151995899/156250000) pt240.2 hd13.1 (by norm_num)) (imul_nx (-5041269/10000000000) (5041269/10000000000) pt240.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2338632701/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1148152507/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9732801823/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9722696267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-324310179/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-126106159/2000000000) := imul_px (-324310179/5000000000) (-126106159/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2699394989/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1334853029/5000000000) := imul_px (-2699394989/10000000000) (-1334853029/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2498656401/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1086310589/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (9239601/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (333248797/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1890785612018799743/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (15128066259858389321/409600000000000000) := imul_nn (1890785612018799743/51200000000000000) (15128066259858389321/409600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2890617/524288) (2892935/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (353/64) (1159/524288) (by norm_num) hx14
  have hc14r : (7180701171/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7211418997/10000000000) := cos_encl2 _ (353/64) (isub (7180701171/10000000000) (7211418997/10000000000) (imul_nn (1799012823/2500000000) (1799017219/2500000000) pt241.1 hd14.1 (by norm_num)) (imul_nx (-15350121/10000000000) (15350121/10000000000) pt241.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-55677797/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6927892151/10000000000) := sin_encl2 _ (353/64) (iadd (-55677797/80000000) (-6927892151/10000000000) (imul_py (-867977109/1250000000) (-216993747/312500000) pt241.2 hd14.1 (by norm_num)) (imul_px (-15907753/10000000000) (15907753/10000000000) pt241.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7180701171/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7211418997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-55677797/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-6927892151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (949719927/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (481833459/2500000000) := imul_nn (949719927/5000000000) (481833459/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-1860065649/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1789616/9765625) := imul_px (-1860065649/10000000000) (-1789616/9765625) hp14 hs14 (by norm_num)
  have hS14 : (-599216547/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-122643671/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-364621449/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1499317987/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (155217313376521549907/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (485111227235887681/12800000000000000) := imul_nn (155217313376521549907/4096000000000000000) (485111227235887681/12800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (204783/1048576) (209937/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (405/2048) (2577/1048576) (by norm_num) hx15
  have hc15r : (4900122659/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (19160023/19531250) := cos_encl2 _ (405/2048) (isub (4900122659/5000000000) (19160023/19531250) (imul_nn (9805073741/10000000000) (9805103353/10000000000) pt242.1 hd15.1 (by norm_num)) (imul_px (-4828423/10000000000) (4828423/10000000000) pt242.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (48514299/250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1988772307/10000000000) := sin_encl2 _ (405/2048) (iadd (48514299/250000000) (1988772307/10000000000) (imul_nn (982334583/5000000000) (1964675101/10000000000) pt242.2 hd15.1 (by norm_num)) (imul_px (-12048603/5000000000) (12048603/5000000000) pt242.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4900122659/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (19160023/19531250) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (48514299/250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1988772307/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1251892349/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2532914929/10000000000) := imul_nn (1251892349/5000000000) (2532914929/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (495780893/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (513499093/10000000000) := imul_nn (495780893/10000000000) (513499093/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1904568151/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2287627587/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-82957897/625000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-492909447/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79458233896281853457/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (31787036553308790171/819200000000000000) := imul_nn (79458233896281853457/2048000000000000000) (31787036553308790171/819200000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (144011/131072) (144629/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (2255/2048) (309/131072) (by norm_num) hx16
  have hc16r : (2252675483/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (227370331/500000000) := cos_encl2 _ (2255/2048) (isub (2252675483/5000000000) (227370331/500000000) (imul_nn (4526372503/10000000000) (4526385083/10000000000) pt243.1 hd16.1 (by norm_num)) (imul_px (-21021537/10000000000) (21021537/10000000000) pt243.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8906245417/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8927611949/10000000000) := sin_encl2 _ (2255/2048) (iadd (8906245417/10000000000) (8927611949/10000000000) (imul_nn (8916916293/10000000000) (8916941073/10000000000) pt243.2 hd16.1 (by norm_num)) (imul_px (-2667719/2500000000) (2667719/2500000000) pt243.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2252675483/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (227370331/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8906245417/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8927611949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (222840861/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (568426099/5000000000) := imul_nn (222840861/2000000000) (568426099/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (550643949/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (557976013/2500000000) := imul_nn (550643949/2500000000) (557976013/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (377346557/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (684895957/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (218812361/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (623042579/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40597822310304063623/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (129928330745115053349/3276800000000000000) := imul_nn (40597822310304063623/1024000000000000000) (129928330745115053349/3276800000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2041781/1048576) (2047051/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3993/2048) (2635/1048576) (by norm_num) hx17
  have hc17r : (-3722433443/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-57433251/156250000) := cos_encl2 _ (3993/2048) (isub (-3722433443/10000000000) (-57433251/156250000) (imul_py (-1849543297/5000000000) (-3699074913/10000000000) pt244.1 hd17.1 (by norm_num)) (imul_px (-23346849/10000000000) (23346849/10000000000) pt244.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9281356377/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9299976819/10000000000) := sin_encl2 _ (3993/2048) (iadd (9281356377/10000000000) (9299976819/10000000000) (imul_nn (929065193/1000000000) (4645340633/5000000000) pt244.2 hd17.1 (by norm_num)) (imul_nx (-9295553/10000000000) (9295553/10000000000) pt244.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3722433443/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-57433251/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9281356377/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9299976819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-451411631/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-440841237/5000000000) := imul_px (-451411631/5000000000) (-440841237/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (2226282551/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2255577039/10000000000) := imul_nn (2226282551/10000000000) (2255577039/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1057974597/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2542797311/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (620306399/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3501662197/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20708429755910069251/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (6627477922270063727/163840000000000000) := imul_nn (20708429755910069251/512000000000000000) (6627477922270063727/163840000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2880475/1048576) (2885669/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5631/2048) (2597/1048576) (by norm_num) hx18
  have hc18r : (-9250622851/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9231667017/10000000000) := cos_encl2 _ (5631/2048) (isub (-9250622851/10000000000) (-9231667017/10000000000) (imul_py (-4620579553/5000000000) (-4620565381/5000000000) pt245.1 hd18.1 (by norm_num)) (imul_px (-1892749/2000000000) (1892749/2000000000) pt245.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (3798223433/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (480501271/1250000000) := sin_encl2 _ (5631/2048) (iadd (3798223433/10000000000) (480501271/1250000000) (imul_nn (191055547/500000000) (3821122661/10000000000) pt245.2 hd18.1 (by norm_num)) (imul_nx (-22887507/10000000000) (22887507/10000000000) pt245.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9250622851/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9231667017/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (3798223433/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (480501271/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1090196983/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2151494369/10000000000) := imul_px (-1090196983/5000000000) (-2151494369/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (885198341/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (181208481/2000000000) := imul_nn (885198341/10000000000) (181208481/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (-16111193/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (195651471/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (124585323/312500000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2203852301/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (168766408968828906183/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (16878628393204357703/409600000000000000) := imul_nn (168766408968828906183/4096000000000000000) (16878628393204357703/409600000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1836703/524288) (1839457/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1795/512) (1377/524288) (by norm_num) hx19
  have hc19r : (-374128381/400000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-583403957/625000000) := cos_encl2 _ (1795/512) (isub (-374128381/400000000) (-583403957/625000000) (imul_py (-9343852533/10000000000) (-583988769/625000000) pt246.1 hd19.1 (by norm_num)) (imul_nx (-146203/156250000) (146203/156250000) pt246.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-358718313/1000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-707617819/2000000000) := sin_encl2 _ (1795/512) (iadd (-358718313/1000000000) (-707617819/2000000000) (imul_py (-3562642257/10000000000) (-222664373/625000000) pt246.2 hd19.1 (by norm_num)) (imul_nx (-24540873/10000000000) (24540873/10000000000) pt246.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-374128381/400000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-583403957/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-358718313/1000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-707617819/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2145774921/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2116981953/10000000000) := imul_px (-2145774921/10000000000) (-2116981953/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-102869603/1250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-401205217/5000000000) := imul_px (-102869603/1250000000) (-401205217/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-2210219693/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1725679011/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (395471689/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (450661771/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (171706386723240109533/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (137381286332953562933/3276800000000000000) := imul_nn (171706386723240109533/4096000000000000000) (137381286332953562933/3276800000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1106491/262144) (1107909/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (4325/1024) (709/262144) (by norm_num) hx20
  have hc20r : (-4719160073/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4671383763/10000000000) := cos_encl2 _ (4325/1024) (isub (-4719160073/10000000000) (-4671383763/10000000000) (imul_py (-939056101/2000000000) (-4695263331/10000000000) pt247.1 hd20.1 (by norm_num)) (imul_nx (-1492473/625000000) (1492473/625000000) pt247.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-2210468627/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-881644431/1000000000) := sin_encl2 _ (4325/1024) (iadd (-2210468627/2500000000) (-881644431/1000000000) (imul_py (-2207293889/2500000000) (-4414571631/5000000000) pt247.2 hd20.1 (by norm_num)) (imul_nx (-1587369/1250000000) (1587369/1250000000) pt247.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4719160073/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4671383763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-2210468627/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-881644431/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1055236963/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1032400387/10000000000) := imul_px (-1055236963/10000000000) (-1032400387/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1977104539/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-77939223/400000000) := imul_px (-1977104539/10000000000) (-77939223/400000000) hp20 hs20 (by norm_num)
  have hS20 : (-204091041/625000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1379039699/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1186668973/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1656813593/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (174502892562939443477/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (872617215447497443/20480000000000000) := imul_nn (174502892562939443477/4096000000000000000) (872617215447497443/20480000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (321397/65536) (321739/65536) hx21r (by norm_num)
  have hd21 := dtrig _ (10049/2048) (171/65536) (by norm_num) hx21
  have hc21r : (476418349/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (489220643/2500000000) := cos_encl2 _ (10049/2048) (isub (476418349/2500000000) (489220643/2500000000) (imul_nn (241409337/1250000000) (241410159/1250000000) pt248.1 hd21.1 (by norm_num)) (imul_nx (-256013/100000000) (256013/100000000) pt248.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4908387329/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2451665713/2500000000) := sin_encl2 _ (10049/2048) (iadd (-4908387329/5000000000) (-2451665713/2500000000) (imul_py (-306616733/312500000) (-4905851027/5000000000) pt248.2 hd21.1 (by norm_num)) (imul_px (-2519601/5000000000) (2519601/5000000000) pt248.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (476418349/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (489220643/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4908387329/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2451665713/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (410935451/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (427027057/10000000000) := imul_nn (410935451/10000000000) (427027057/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2142197213/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2114688401/10000000000) := imul_px (-2142197213/10000000000) (-2114688401/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-570904241/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2331052341/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-11944103/125000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-57234351/1250000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (177169280299084548241/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (141752115868600148967/3276800000000000000) := imul_nn (177169280299084548241/4096000000000000000) (141752115868600148967/3276800000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2912433/524288) (2915151/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5691/1024) (1359/524288) (by norm_num) hx22
  have hc22r : (7464000409/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (299937027/400000000) := cos_encl2 _ (5691/1024) (isub (7464000409/10000000000) (299937027/400000000) (imul_nn (299248019/400000000) (7481225609/10000000000) pt249.1 hd22.1 (by norm_num)) (imul_nx (-8600033/5000000000) (8600033/5000000000) pt249.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1663749429/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-827023931/1250000000) := sin_encl2 _ (5691/1024) (iadd (-1663749429/2500000000) (-827023931/1250000000) (imul_py (-6635605729/10000000000) (-1327116687/2000000000) pt249.2 hd22.1 (by norm_num)) (imul_px (-19391987/10000000000) (19391987/10000000000) pt249.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7464000409/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (299937027/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1663749429/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-827023931/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1572230491/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1598670857/10000000000) := imul_nn (1572230491/10000000000) (1598670857/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-283770257/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-348411621/2500000000) := imul_px (-283770257/2000000000) (-348411621/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-641145357/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-183095371/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-94975181/400000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-462880323/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (89858560987178491651/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (143790629248336025373/3276800000000000000) := imul_nn (89858560987178491651/2048000000000000000) (143790629248336025373/3276800000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3238559/524288) (3241313/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (791/128) (1377/524288) (by norm_num) hx23
  have hc23r : (9943741069/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1243650281/1250000000) := cos_encl2 _ (791/128) (isub (9943741069/10000000000) (1243650281/1250000000) (imul_nn (1989290901/2000000000) (2486622203/2500000000) pt250.1 hd23.1 (by norm_num)) (imul_nx (-678359/2500000000) (678359/2500000000) pt250.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-264813741/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1007004103/10000000000) := sin_encl2 _ (791/128) (iadd (-264813741/2500000000) (-1007004103/10000000000) (imul_py (-258282829/2500000000) (-1033127751/10000000000) pt250.2 hd23.1 (by norm_num)) (imul_px (-204091/78125000) (204091/78125000) pt250.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9943741069/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (1243650281/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-264813741/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1007004103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (204817151/1000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (2074553641/10000000000) := imul_nn (204817151/1000000000) (2074553641/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-44174019/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-103709313/5000000000) := imul_px (-44174019/2000000000) (-103709313/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (191470199/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1342172157/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-129762481/500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1029469959/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (182156511393999056317/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (145742370605967591137/3276800000000000000) := imul_nn (182156511393999056317/4096000000000000000) (145742370605967591137/3276800000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (2005/4096) (2027/4096) hx24r (by norm_num)
  have hd24 := dtrig _ (63/128) (11/4096) (by norm_num) hx24
  have hc24r : (4400145039/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4412851613/5000000000) := cos_encl2 _ (63/128) (isub (4400145039/5000000000) (4412851613/5000000000) (imul_nn (8812980761/10000000000) (8813012543/10000000000) pt251.1 hd24.1 (by norm_num)) (imul_px (-12690683/10000000000) (12690683/10000000000) pt251.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4701863837/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4749216397/10000000000) := sin_encl2 _ (63/128) (iadd (4701863837/10000000000) (4749216397/10000000000) (imul_nn (1181382899/2500000000) (2362774319/5000000000) pt251.2 hd24.1 (by norm_num)) (imul_px (-23667759/10000000000) (23667759/10000000000) pt251.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4400145039/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4412851613/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4701863837/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4749216397/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1774187919/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (360308049/2000000000) := imul_nn (1774187919/10000000000) (360308049/2000000000) hp24 hc24 (by norm_num)
  have hi24 : (236980541/2500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (969430339/10000000000) := imul_nn (236980541/2500000000) (969430339/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (508013743/2000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1571856201/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-51478983/312500000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-1089509579/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (23062038206739564019/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (147614426452672011041/3276800000000000000) := imul_nn (23062038206739564019/512000000000000000) (147614426452672011041/3276800000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1112267/1048576) (1118005/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (1089/1024) (2869/1048576) (by norm_num) hx25
  have hc25r : (2417215181/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4882278157/10000000000) := cos_encl2 _ (1089/1024) (isub (2417215181/5000000000) (4882278157/10000000000) (imul_nn (2429172583/5000000000) (4858363353/10000000000) pt252.1 hd25.1 (by norm_num)) (imul_px (-5978701/2500000000) (5978701/2500000000) pt252.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8727172369/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8753790943/10000000000) := sin_encl2 _ (1089/1024) (iadd (8727172369/10000000000) (8753790943/10000000000) (imul_nn (8740465297/10000000000) (1748099603/2000000000) pt252.2 hd25.1 (by norm_num)) (imul_px (-103851/78125000) (103851/78125000) pt252.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (2417215181/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (4882278157/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8727172369/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8753790943/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (59675249/625000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (976456447/10000000000) := imul_nn (59675249/625000000) (976456447/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (861811871/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (35015193/200000000) := imul_nn (861811871/5000000000) (35015193/200000000) hp25 hs25 (by norm_num)
  have hS25 : (3494872699/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4120168849/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (38148143/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (661250071/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26r : (186744319269723119229/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (149413049137168370279/3276800000000000000) := imul_nn (186744319269723119229/4096000000000000000) (149413049137168370279/3276800000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1687759/1048576) (1693489/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (1651/1024) (2865/1048576) (by norm_num) hx26
  have hc26r : (-442263659/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-387663639/10000000000) := cos_encl2 _ (1651/1024) (isub (-442263659/10000000000) (-387663639/10000000000) (imul_py (-51870553/1250000000) (-207481437/5000000000) pt253.1 hd26.1 (by norm_num)) (imul_px (-5459847/2000000000) (5459847/2000000000) pt253.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9990215423/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1998504063/2000000000) := sin_encl2 _ (1651/1024) (iadd (9990215423/10000000000) (1998504063/2000000000) (imul_nn (9991349221/10000000000) (9991386517/10000000000) pt253.2 hd26.1 (by norm_num)) (imul_nx (-566899/5000000000) (566899/5000000000) pt253.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-442263659/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-387663639/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9990215423/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (1998504063/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-86735099/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-75065567/10000000000) := imul_px (-86735099/10000000000) (-75065567/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (120903973/625000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1959695799/10000000000) := imul_nn (120903973/625000000) (1959695799/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (1065043/3125000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (2022551641/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1005379927/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (262094587/1000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27r : (23613435206089495091/512000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (151143782838133796711/3276800000000000000) := imul_nn (23613435206089495091/512000000000000000) (151143782838133796711/3276800000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2241529/1048576) (2247687/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (137/64) (3079/1048576) (by norm_num) hx27
  have hc27r : (-677450249/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5370130763/10000000000) := cos_encl2 _ (137/64) (isub (-677450249/1250000000) (-5370130763/10000000000) (imul_py (-5394878007/10000000000) (-1348713687/2500000000) pt238.1 hd27.1 (by norm_num)) (imul_px (-4944797/2000000000) (4944797/2000000000) pt238.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (420202827/500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1687155097/2000000000) := sin_encl2 _ (137/64) (iadd (420202827/500000000) (1687155097/2000000000) (imul_nn (4209948931/5000000000) (8419934163/10000000000) pt238.2 hd27.1 (by norm_num)) (imul_nx (-7920661/5000000000) (7920661/5000000000) pt238.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-677450249/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-5370130763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (420202827/500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (1687155097/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-8344029/80000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-204052227/2000000000) := imul_px (-8344029/80000000) (-204052227/2000000000) hp27 hc27 (by norm_num)
  have hi27 : (1596671039/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (811733447/5000000000) := imul_nn (1596671039/10000000000) (811733447/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (94605359/400000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3024842147/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3607430893/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (1061103191/2500000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28r : (95495982954828972893/2048000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (19101445829020744167/409600000000000000) := imul_nn (95495982954828972893/2048000000000000000) (19101445829020744167/409600000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (693789/262144) (695267/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (2713/1024) (739/262144) (by norm_num) hx28
  have hc28r : (-275824251/312500000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8799698231/10000000000) := cos_encl2 _ (2713/1024) (isub (-275824251/312500000) (-8799698231/10000000000) (imul_py (-4406527321/5000000000) (-8813019621/10000000000) pt254.1 hd28.1 (by norm_num)) (imul_px (-1332139/1000000000) (1332139/1000000000) pt254.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (4700606803/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (950062933/2000000000) := sin_encl2 _ (2713/1024) (iadd (4700606803/10000000000) (950062933/2000000000) (imul_nn (945090269/2000000000) (4725470123/10000000000) pt254.2 hd28.1 (by norm_num)) (imul_nx (-12422271/5000000000) (12422271/5000000000) pt254.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-275824251/312500000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-8799698231/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (4700606803/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (950062933/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-325787/1953125) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-328295903/2000000000) := imul_px (-325787/1953125) (-328295903/2000000000) hp28 hc28 (by norm_num)
  have hi28 : (876842543/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (56107857/625000000) := imul_nn (876842543/10000000000) (56107857/625000000) hp28 hs28 (by norm_num)
  have hS28 : (139420907/2000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (172920329/1250000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (1121068359/2500000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (1285534619/2500000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3115453/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29r : (24125411885910063547/512000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (1235366555739128241/26214400000000000) := imul_nn (24125411885910063547/512000000000000000) (1235366555739128241/26214400000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (3290057/1048576) (3296311/1048576) hx29r (by norm_num)
  have hd29 := dtrig _ (201/64) (3127/1048576) (by norm_num) hx29
  have hc29r : (-625001511/625000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1999984399/2000000000) := cos_encl2 _ (201/64) (isub (-625001511/625000000) (-1999984399/2000000000) (imul_py (-9999995319/10000000000) (-2499987713/2500000000) pt255.1 hd29.1 (by norm_num)) (imul_px (-28857/10000000000) (28857/10000000000) pt255.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (-5036223/2500000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (39497917/10000000000) := sin_encl2 _ (201/64) (iadd (-5036223/2500000000) (39497917/10000000000) (imul_nn (967649/1000000000) (1935307/2000000000) pt255.2 hd29.1 (by norm_num)) (imul_nx (-14910691/5000000000) (14910691/5000000000) pt255.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-625001511/625000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-1999984399/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (-5036223/2500000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (39497917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-116059949/625000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-916336183/5000000000) := imul_px (-116059949/625000000) (-916336183/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (-233801/625000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (1466917/2000000000) := imul_px (-233801/625000000) (1466917/2000000000) hp29 hs29 (by norm_num)
  have hS29 : (-1159854649/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-224654867/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (224026631/500000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (5149473061/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (3063089/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30r : (194946430324675516253/4096000000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (155975510725686130963/3276800000000000000) := imul_nn (194946430324675516253/4096000000000000000) (155975510725686130963/3276800000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (236705/65536) (237087/65536) hx30r (by norm_num)
  have hd30 := dtrig _ (7403/2048) (191/65536) (by norm_num) hx30
  have hc30r : (-8914638001/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-555502397/625000000) := cos_encl2 _ (7403/2048) (isub (-8914638001/10000000000) (-555502397/625000000) (imul_py (-8901357079/10000000000) (-4450659637/5000000000) pt256.1 hd30.1 (by norm_num)) (imul_nx (-6640461/5000000000) (6640461/5000000000) pt256.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-4582897733/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1132748409/2500000000) := sin_encl2 _ (7403/2048) (iadd (-4582897733/10000000000) (-1132748409/2500000000) (imul_py (-2278477681/5000000000) (-4556936007/10000000000) pt256.2 hd30.1 (by norm_num)) (imul_nx (-25942371/10000000000) (25942371/10000000000) pt256.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-8914638001/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-555502397/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-4582897733/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1132748409/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-406896019/2500000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-400327017/2500000000) := imul_px (-406896019/2500000000) (-400327017/2500000000) hp30 hc30 (by norm_num)
  have hi30 : (-209179873/2500000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-163264747/2000000000) := imul_px (-209179873/2500000000) (-163264747/2000000000) hp30 hs30 (by norm_num)
  have hS30 : (-111497549/400000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-1025308901/5000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (455476641/1250000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (2166574663/5000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have e1 := imul_nx (40691947/400000000) (1393719363/10000000000) hM hS30 (by norm_num)
  have e2 := imul_nn (12747341129/2500000000) (30321334067/5000000000) hT hI30 (by norm_num)
  have e3 := icmul (-1220688057/250000000) (-1200981051/250000000) (((30:ℕ)):ℝ) (by positivity) hr30 (by norm_num)
  have hPR : (3179140911/10000000000) ≤ PRe 30 σ t ∧ PRe 30 σ t ≤ (13997145457/10000000000) := iadd (3179140911/10000000000) (13997145457/10000000000) (iadd (52006663191/10000000000) (62036387497/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-19505180739/5000000000) (-28695131971/10000000000) hT hS30 (by norm_num)
  have f2 := imul_py (-2166574663/10000000000) (-903836459/5000000000) hM hI30 (by norm_num)
  have f3 := icmul (-627539619/250000000) (-489794241/200000000) (((30:ℕ)):ℝ) (by positivity) hi30 (by norm_num)
  have hPI : (-1271297651/1000000000) ≤ PIm 30 σ t ∧ PIm 30 σ t ≤ (-356743137/2500000000) := isub (-1271297651/1000000000) (-356743137/2500000000) (isub (-465033607/125000000) (-6632139327/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (129/256) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (198599731/2500000000) (406896019/5000000000) hM hr30 (by norm_num)
  have u2 := imul_px (-468397451/400000000) (-11423151249/10000000000) hT hi30 (by norm_num)
  have hY := iadd (-10915537351/10000000000) (-10609359211/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-22778130537/10000000000) (-11203878727/5000000000) hT hr30 (by norm_num)
  have v2 := imul_nx (202486551/5000000000) (209179873/5000000000) hM hi30 (by norm_num)
  have hYI := isub (-23196490283/10000000000) (-5703182639/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-129/512) (-127/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1961135498323/10000000000) (-980317600071/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (546681881/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (313958096439/10000000000) (63838258159/2000000000) hw hr30 (by norm_num)
  have g2 := imul_px (-45741939/5000000000) (0) hwi hi30 (by norm_num)
  have hZ := iadd (313866612561/10000000000) (63838258159/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-35590829/2000000000) (0) hwi hr30 (by norm_num)
  have g4 := imul_nx (32010260991/2000000000) (16409202979/1000000000) hw hi30 (by norm_num)
  have hZI := isub (-32853996787/2000000000) (-32010260991/2000000000) g3 g4 (by norm_num)
  have hPR2 : (9355672217/10000000000) ≤ PRe2 30 σ t ∧ PRe2 30 σ t ≤ (158918411/78125000) := PRe2_encl 30 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-1762916743/10000000000) ≤ PIm2 30 σ t ∧ PIm2 30 σ t ≤ (2431671409/2500000000) := PIm2_encl 30 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9355672217/10000000000)^2 ≤ PRe2 30 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 30 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 30 σ t (1/2) (129/256) (229295/16384) (3063089/16777216) (9355672217/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp30.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (229295/16384) ≤ t) (h4 : t ≤ (114661/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (229295/16384) ≤ t ∧ t ≤ (114661/8192) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (15893518276627911513/1638400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39738474435142893637/4096000000000000000) := imul_nn (15893518276627911513/1638400000000000000) (39738474435142893637/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1791673/524288) (1792327/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (875/256) (327/524288) (by norm_num) hx2
  have hc2r : (-1202776003/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9618802339/10000000000) := cos_encl2 _ (875/256) (isub (-1202776003/1250000000) (-9618802339/10000000000) (imul_py (-4810253059/5000000000) (-1924100849/2000000000) pt257.1 hd2.1 (by norm_num)) (imul_nx (-850953/5000000000) (850953/5000000000) pt257.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-341838879/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1361354911/5000000000) := sin_encl2 _ (875/256) (iadd (-341838879/1250000000) (-1361354911/5000000000) (imul_py (-2728710693/10000000000) (-2728710161/10000000000) pt257.2 hd2.1 (by norm_num)) (imul_nx (-6000339/10000000000) (6000339/10000000000) pt257.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1202776003/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9618802339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-341838879/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1361354911/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1700982537/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-211972749/312500000) := imul_px (-1700982537/2500000000) (-211972749/312500000) hp2 hc2 (by norm_num)
  have hi2 : (-483433293/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-384008081/2000000000) := imul_px (-483433293/2500000000) (-384008081/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (799017463/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (100527251/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-483433293/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-384008081/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (25190630472994057951/1638400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125967983631076094339/8192000000000000000) := imul_nn (25190630472994057951/1638400000000000000) (125967983631076094339/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2944985/1048576) (2947111/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2877/1024) (1063/1048576) (by norm_num) hx3
  have hc3r : (-9457155233/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4725270793/5000000000) := cos_encl2 _ (2877/1024) (isub (-9457155233/10000000000) (-4725270793/5000000000) (imul_py (-9453850839/10000000000) (-472692299/500000000) pt258.1 hd3.1 (by norm_num)) (imul_px (-1652197/5000000000) (1652197/5000000000) pt258.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (129998811/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (653827949/2000000000) := sin_encl2 _ (2877/1024) (iadd (129998811/400000000) (653827949/2000000000) (imul_nn (814888543/2500000000) (407444481/1250000000) pt258.2 hd3.1 (by norm_num)) (imul_nx (-9583897/10000000000) (9583897/10000000000) pt258.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9457155233/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4725270793/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (129998811/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (653827949/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5460092713/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2716452989/5000000000) := imul_px (-5460092713/10000000000) (-2716452989/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1868335563/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1887439263/10000000000) := imul_nn (1868335563/10000000000) (1887439263/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2264022861/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1108016973/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-65397609/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-16300571/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (31787036553277147461/1638400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7947694887023487779/409600000000000000) := imul_nn (31787036553277147461/1638400000000000000) (7947694887023487779/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (36141/65536) (36307/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (283/512) (83/65536) (by norm_num) hx4
  have hc4r : (8504265087/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2129392591/2500000000) := cos_encl2 _ (283/512) (isub (8504265087/10000000000) (2129392591/2500000000) (imul_nn (1063864289/1250000000) (8510921139/10000000000) pt259.1 hd4.1 (by norm_num)) (imul_px (-265969/400000000) (265969/400000000) pt259.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2619690409/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2630471423/5000000000) := sin_encl2 _ (283/512) (iadd (2619690409/5000000000) (2630471423/5000000000) (imul_nn (2625079863/5000000000) (2625081969/5000000000) pt259.2 hd4.1 (by norm_num)) (imul_px (-2694727/2500000000) (2694727/2500000000) pt259.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8504265087/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2129392591/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2619690409/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2630471423/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4229167217/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2129393099/5000000000) := imul_nn (4229167217/10000000000) (2129393099/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2605541733/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2630472051/10000000000) := imul_nn (2605541733/10000000000) (2630472051/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (491286089/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (510688063/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (635036031/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2597870909/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (73807213226272605453/3276800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18453976047770838839/819200000000000000) := imul_nn (73807213226272605453/3276800000000000000) (18453976047770838839/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1926385/524288) (1927951/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (941/256) (783/524288) (by norm_num) hx5
  have hc5r : (-538401509/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4299603457/5000000000) := cos_encl2 _ (941/256) (isub (-538401509/625000000) (-4299603457/5000000000) (imul_py (-8606820329/10000000000) (-8606810729/10000000000) pt260.1 hd5.1 (by norm_num)) (imul_nx (-1520763/2000000000) (1520763/2000000000) pt260.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2552141179/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5078568897/10000000000) := sin_encl2 _ (941/256) (iadd (-2552141179/5000000000) (-5078568897/10000000000) (imul_py (-5091428467/10000000000) (-1272855697/2500000000) pt260.2 hd5.1 (by norm_num)) (imul_nx (-12853891/10000000000) (12853891/10000000000) pt260.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-538401509/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4299603457/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2552141179/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-5078568897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3852489089/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1910789703/5000000000) := imul_px (-3852489089/10000000000) (-1910789703/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-285338169/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-451394053/2000000000) := imul_px (-285338169/1250000000) (-451394053/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1887344733/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-889413577/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (64359693/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (85225161/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (82168297499286541939/3276800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41088986500252012529/1638400000000000000) := imul_nn (82168297499286541939/3276800000000000000) (41088986500252012529/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1632083/262144) (1632941/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (6377/1024) (429/262144) (by norm_num) hx6
  have hc6r : (2495899479/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1248178957/1250000000) := cos_encl2 _ (6377/1024) (isub (2495899479/2500000000) (1248178957/1250000000) (imul_nn (99845081/100000000) (39002037/39062500) pt261.1 hd6.1 (by norm_num)) (imul_nx (-113773/1250000000) (113773/1250000000) pt261.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-572515031/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-539834843/10000000000) := sin_encl2 _ (6377/1024) (iadd (-572515031/10000000000) (-539834843/10000000000) (imul_py (-55617531/1000000000) (-139043641/2500000000) pt261.2 hd6.1 (by norm_num)) (imul_px (-16339721/10000000000) (16339721/10000000000) pt261.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2495899479/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1248178957/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-572515031/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-539834843/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (4047358113/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2038268371/5000000000) := imul_nn (4047358113/10000000000) (2038268371/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-5843209/250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-218849451/10000000000) := imul_px (-5843209/250000000) (-218849451/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (108000669/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (574427397/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5927603/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (122051193/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (89237493525484766561/3276800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55780000900233351711/2048000000000000000) := imul_nn (89237493525484766561/3276800000000000000) (55780000900233351711/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2202405/1048576) (2205915/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4305/2048) (1755/1048576) (by norm_num) hx7
  have hc7r : (-5080583117/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2525857847/5000000000) := cos_encl2 _ (4305/2048) (isub (-5080583117/10000000000) (-2525857847/5000000000) (imul_py (-2533076477/5000000000) (-5066145857/10000000000) pt262.1 hd7.1 (by norm_num)) (imul_px (-14430163/10000000000) (14430163/10000000000) pt262.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8613230943/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4315100723/5000000000) := sin_encl2 _ (4305/2048) (iadd (8613230943/10000000000) (4315100723/5000000000) (imul_nn (2155427539/2500000000) (8621722233/10000000000) pt262.2 hd7.1 (by norm_num)) (imul_nx (-8479213/10000000000) (8479213/10000000000) pt262.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5080583117/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2525857847/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8613230943/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4315100723/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-960140323/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1894909781/10000000000) := imul_px (-960140323/5000000000) (-1894909781/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (646168413/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (130476431/400000000) := imul_nn (646168413/2000000000) (130476431/400000000) hp7 hs7 (by norm_num)
  have hS7 : (119866367/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (402799807/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3254552477/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (211497623/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (95361109659852720959/3276800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238430846610653838547/8192000000000000000) := imul_nn (95361109659852720959/3276800000000000000) (238430846610653838547/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4161603/1048576) (4165565/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2033/512) (1981/1048576) (by norm_num) hx8
  have hc8r : (-6769248907/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3370688559/5000000000) := cos_encl2 _ (2033/512) (isub (-6769248907/10000000000) (-3370688559/5000000000) (imul_py (-6755319041/10000000000) (-844413373/1250000000) pt263.1 hd8.1 (by norm_num)) (imul_nx (-6964933/5000000000) (6964933/5000000000) pt263.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1846517481/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1840133019/2500000000) := sin_encl2 _ (2033/512) (iadd (-1846517481/2500000000) (-1840133019/2500000000) (imul_py (-368665379/500000000) (-368664721/500000000) pt263.2 hd8.1 (by norm_num)) (imul_nx (-1595293/1250000000) (1595293/1250000000) pt263.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6769248907/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3370688559/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1846517481/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1840133019/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2393291871/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1182077041/5000000000) := imul_px (-2393291871/10000000000) (-1182077041/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2611371121/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2581287421/10000000000) := imul_px (-2611371121/10000000000) (-2581287421/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-2153559137/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-78454171/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (160795339/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (802674547/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (25190630473004697239/819200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251935967262050484371/8192000000000000000) := imul_nn (25190630473004697239/819200000000000000) (251935967262050484371/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5889971/1048576) (5894221/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2877/512) (2125/1048576) (by norm_num) hx9
  have hc9r : (3931276571/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7887548957/10000000000) := cos_encl2 _ (2877/512) (isub (3931276571/5000000000) (7887548957/10000000000) (imul_nn (7875042963/10000000000) (123047799/156250000) pt264.1 hd9.1 (by norm_num)) (imul_nx (-12489821/10000000000) (12489821/10000000000) pt264.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6179030221/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1536774759/2500000000) := sin_encl2 _ (2877/512) (iadd (-6179030221/10000000000) (-1536774759/2500000000) (imul_py (-6163070957/10000000000) (-61630583/100000000) pt264.2 hd9.1 (by norm_num)) (imul_px (-498727/312500000) (498727/312500000) pt264.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3931276571/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7887548957/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6179030221/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1536774759/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2598451549/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (32864803/125000000) := imul_nn (2598451549/10000000000) (32864803/125000000) hp9 hc9 (by norm_num)
  have hi9 : (-2059677723/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2031520643/10000000000) := imul_px (-2059677723/10000000000) (-2031520643/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (111223103/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (133565993/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1416496367/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-76802881/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (10559424977957103149/327680000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (132008354673946293009/4096000000000000000) := imul_nn (10559424977957103149/327680000000000000) (132008354673946293009/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (13245/16384) (13315/16384) hx10r (by norm_num)
  have hd10 := dtrig _ (415/512) (35/16384) (by norm_num) hx10
  have hc10r : (1718881533/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6906502851/10000000000) := cos_encl2 _ (415/512) (isub (1718881533/2500000000) (6906502851/10000000000) (imul_nn (6891006629/10000000000) (3445511177/5000000000) pt265.1 hd10.1 (by norm_num)) (imul_px (-15480497/10000000000) (15480497/10000000000) pt265.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7231904007/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7261362167/10000000000) := sin_encl2 _ (415/512) (iadd (7231904007/10000000000) (7261362167/10000000000) (imul_nn (7246624819/10000000000) (1449328271/2000000000) pt265.2 hd10.1 (by norm_num)) (imul_px (-3680203/2500000000) (3680203/2500000000) pt265.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1718881533/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (6906502851/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7231904007/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7261362167/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2154763049/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2184028983/10000000000) := imul_nn (2154763049/10000000000) (2184028983/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (566612621/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2296245403/10000000000) := imul_nn (566612621/2500000000) (2296245403/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2599655461/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (712964737/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (849954117/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1067399307/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (54982539657608762903/1638400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274945069874436294843/8192000000000000000) := imul_nn (54982539657608762903/1638400000000000000) (274945069874436294843/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1123209/524288) (1125495/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (549/256) (1143/524288) (by norm_num) hx11
  have hc11r : (-5446037343/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5409404019/10000000000) := cos_encl2 _ (549/256) (isub (-5446037343/10000000000) (-5409404019/10000000000) (imul_py (-5427727131/10000000000) (-5427714231/10000000000) pt266.1 hd11.1 (by norm_num)) (imul_px (-4577553/2500000000) (4577553/2500000000) pt266.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1048367911/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8410629221/10000000000) := sin_encl2 _ (549/256) (iadd (1048367911/1250000000) (8410629221/10000000000) (imul_nn (4199388137/5000000000) (1679759247/2000000000) pt266.2 hd11.1 (by norm_num)) (imul_nx (-5916493/5000000000) (5916493/5000000000) pt266.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5446037343/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5409404019/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1048367911/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8410629221/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-821021353/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-323158027/2000000000) := imul_px (-821021353/5000000000) (-323158027/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (10020727/40000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2535901151/10000000000) := imul_nn (10020727/40000000) (2535901151/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (191522551/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1236068813/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3355135867/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1801650229/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (113955334052584922117/3276800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284921881371444260273/8192000000000000000) := imul_nn (113955334052584922117/3276800000000000000) (284921881371444260273/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1761621/524288) (1764011/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3443/1024) (1195/524288) (by norm_num) hx12
  have hc12r : (-1220301007/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9752402899/10000000000) := cos_encl2 _ (3443/1024) (isub (-1220301007/1250000000) (-9752402899/10000000000) (imul_py (-9757418151/10000000000) (-2439348201/2500000000) pt267.1 hd12.1 (by norm_num)) (imul_nx (-997981/2000000000) (997981/2000000000) pt267.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1105742151/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1083499403/5000000000) := sin_encl2 _ (3443/1024) (iadd (-1105742151/5000000000) (-1083499403/5000000000) (imul_py (-1094622199/5000000000) (-218923871/1000000000) pt267.2 hd12.1 (by norm_num)) (imul_nx (-694997/312500000) (694997/312500000) pt267.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1220301007/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9752402899/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1105742151/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1083499403/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-563633231/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-697020001/2500000000) := imul_px (-563633231/2000000000) (-697020001/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-638400913/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-619515631/10000000000) := imul_px (-638400913/10000000000) (-619515631/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-9302767/50000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1552011191/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1358367477/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2983784827/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (117626012583785609541/3276800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29409965827599968623/819200000000000000) := imul_nn (117626012583785609541/3276800000000000000) (29409965827599968623/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4698333/1048576) (4703011/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9181/2048) (2339/1048576) (by norm_num) hx13
  have hc13r : (-2296422093/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-225297307/1000000000) := cos_encl2 _ (9181/2048) (isub (-2296422093/10000000000) (-225297307/1000000000) (imul_py (-568675103/2500000000) (-2274694751/10000000000) pt268.1 hd13.1 (by norm_num)) (imul_nx (-21721681/10000000000) (21721681/10000000000) pt268.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-243573121/250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2433188129/2500000000) := sin_encl2 _ (9181/2048) (iadd (-243573121/250000000) (-2433188129/2500000000) (imul_py (-1217231349/1250000000) (-2434456641/2500000000) pt268.2 hd13.1 (by norm_num)) (imul_nx (-39641/78125000) (39641/78125000) pt268.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2296422093/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-225297307/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-243573121/250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2433188129/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-127382647/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-123726499/2000000000) := imul_px (-127382647/2000000000) (-123726499/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-270220261/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2672467353/10000000000) := imul_px (-270220261/1000000000) (-2672467353/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-499493327/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1085321843/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1816543/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (155658737/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1512806625984788761/40960000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37824619058889700559/1024000000000000000) := imul_nn (1512806625984788761/40960000000000000) (37824619058889700559/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5785859/1048576) (5790461/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11305/2048) (2301/1048576) (by norm_num) hx14
  have hc14r : (7211328709/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1810420529/2500000000) := cos_encl2 _ (11305/2048) (isub (7211328709/10000000000) (1810420529/2500000000) (imul_nn (903312089/1250000000) (7226514113/10000000000) pt269.1 hd14.1 (by norm_num)) (imul_nx (-15168003/10000000000) (15168003/10000000000) pt269.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-6927984471/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1379250407/2000000000) := sin_encl2 _ (11305/2048) (iadd (-6927984471/10000000000) (-1379250407/2000000000) (imul_py (-276485063/400000000) (-6912109931/10000000000) pt269.2 hd14.1 (by norm_num)) (imul_px (-1982237/1250000000) (1982237/1250000000) pt269.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7211328709/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1810420529/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-6927984471/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1379250407/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1907541453/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1935421999/10000000000) := imul_nn (1907541453/10000000000) (1935421999/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-462895683/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1824197337/10000000000) := imul_px (-462895683/2500000000) (-1824197337/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-294962591/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-235221687/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-459262597/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1512879863/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (124188474172303186789/3276800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1212920875424542999/32000000000000000) := imul_nn (124188474172303186789/3276800000000000000) (1212920875424542999/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (209923/1048576) (215037/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (415/2048) (2557/1048576) (by norm_num) hx15
  have hc15r : (4895228299/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4900150503/5000000000) := cos_encl2 _ (415/2048) (isub (4895228299/5000000000) (4900150503/5000000000) (imul_nn (9795364239/10000000000) (1959078673/2000000000) pt270.1 hd15.1 (by norm_num)) (imul_px (-4907641/10000000000) (4907641/10000000000) pt270.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1988635477/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1018207241/5000000000) := sin_encl2 _ (415/2048) (iadd (1988635477/10000000000) (1018207241/5000000000) (imul_nn (2012521987/10000000000) (503131993/2500000000) pt270.2 hd15.1 (by norm_num)) (imul_px (-2388651/1000000000) (2388651/1000000000) pt270.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4895228299/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4900150503/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1988635477/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1018207241/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1250641929/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1265214137/5000000000) := imul_nn (1250641929/5000000000) (1265214137/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (508060249/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (525800257/10000000000) := imul_nn (508060249/10000000000) (525800257/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (477839669/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2295206587/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1328990139/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-493539803/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (63574073106575527639/1638400000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79476948870209537709/2048000000000000000) := imul_nn (63574073106575527639/1638400000000000000) (79476948870209537709/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1156513/1048576) (1161823/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (283/256) (2655/1048576) (by norm_num) hx16
  have hc16r : (1116128363/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (901956723/2000000000) := cos_encl2 _ (283/256) (isub (1116128363/2500000000) (901956723/2000000000) (imul_nn (4487141341/10000000000) (2243577863/5000000000) pt271.1 hd16.1 (by norm_num)) (imul_px (-22627889/10000000000) (22627889/10000000000) pt271.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8925356097/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8948107751/10000000000) := sin_encl2 _ (283/256) (iadd (8925356097/10000000000) (8948107751/10000000000) (imul_nn (11170897/12500000) (1117093281/1250000000) pt271.2 hd16.1 (by norm_num)) (imul_px (-11361503/10000000000) (11361503/10000000000) pt271.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1116128363/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (901956723/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8925356097/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8948107751/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1104104907/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (563723221/5000000000) := imul_nn (1104104907/10000000000) (563723221/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (2207301999/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (447405601/2000000000) := imul_nn (2207301999/10000000000) (447405601/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (3015463583/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3422653029/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (43915593/500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1249948399/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (32482082686257725521/819200000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324859075242932404371/8192000000000000000) := imul_nn (32482082686257725521/819200000000000000) (324859075242932404371/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1023231/524288) (1025793/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (2001/1024) (1281/524288) (by norm_num) hx17
  have hc17r : (-940634761/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3717207657/10000000000) := cos_encl2 _ (2001/1024) (isub (-940634761/2500000000) (-3717207657/10000000000) (imul_py (-3739878933/10000000000) (-467483471/1250000000) pt272.1 hd17.1 (by norm_num)) (imul_px (-22660111/10000000000) (22660111/10000000000) pt272.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4632585237/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4641736777/5000000000) := sin_encl2 _ (2001/1024) (iadd (4632585237/5000000000) (4641736777/5000000000) (imul_nn (2318577043/2500000000) (579645991/625000000) pt272.2 hd17.1 (by norm_num)) (imul_nx (-4568849/5000000000) (4568849/5000000000) pt272.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-940634761/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3717207657/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4632585237/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4641736777/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-28517197/312500000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-891632021/10000000000) := imul_px (-28517197/312500000) (-891632021/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1111200051/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2251574407/10000000000) := imul_nn (1111200051/5000000000) (2251574407/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2102913279/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (158188813/625000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1550355981/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1750761403/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (16568694805664634677/409600000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16570645806611739833/409600000000000000) := imul_nn (16568694805664634677/409600000000000000) (16570645806611739833/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1442735/524288) (1445457/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5641/2048) (1361/524288) (by norm_num) hx18
  have hc18r : (-92695087/100000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9249873487/10000000000) := cos_encl2 _ (5641/2048) (isub (-92695087/100000000) (-9249873487/10000000000) (imul_py (-4629853347/5000000000) (-9259675493/10000000000) pt273.1 hd18.1 (by norm_num)) (imul_px (-4901003/5000000000) (4901003/5000000000) pt273.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (3751904431/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3799991729/10000000000) := sin_encl2 _ (5641/2048) (iadd (3751904431/10000000000) (3799991729/10000000000) (imul_nn (1887970859/5000000000) (1887977221/5000000000) pt273.2 hd18.1 (by norm_num)) (imul_nx (-24037287/10000000000) (24037287/10000000000) pt273.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-92695087/100000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9249873487/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (3751904431/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3799991729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1092422703/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1077868747/5000000000) := imul_px (-1092422703/5000000000) (-1077868747/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (27325107/312500000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (447833577/5000000000) := imul_nn (27325107/312500000) (447833577/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (-81932127/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (187641757/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1987557693/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (109929749/250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (135029027145550618641/3276800000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42201539723788239137/1024000000000000000) := imul_nn (135029027145550618641/3276800000000000000) (42201539723788239137/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1839279/524288) (1842001/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3595/1024) (1361/524288) (by norm_num) hx19
  have hc19r : (-1867142419/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4658473741/5000000000) := cos_encl2 _ (3595/1024) (isub (-1867142419/2000000000) (-4658473741/5000000000) (imul_py (-9326345501/10000000000) (-2331578519/2500000000) pt274.1 hd19.1 (by norm_num)) (imul_nx (-4683297/5000000000) (4683297/5000000000) pt274.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-45405427/125000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3584001451/10000000000) := sin_encl2 _ (3595/1024) (iadd (-45405427/125000000) (-3584001451/10000000000) (imul_py (-721644777/2000000000) (-1804105863/5000000000) pt274.2 hd19.1 (by norm_num)) (imul_nx (-968411/400000000) (968411/400000000) pt274.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1867142419/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4658473741/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-45405427/125000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3584001451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2141760733/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1056504751/5000000000) := imul_px (-2141760733/10000000000) (-1056504751/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-833338129/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-812822991/10000000000) := imul_px (-833338129/10000000000) (-812822991/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-111184643/500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-434431497/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3141777257/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3584366969/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (137381286332869274091/3276800000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343493658218076898307/8192000000000000000) := imul_nn (137381286332869274091/3276800000000000000) (343493658218076898307/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4431623/1048576) (4437241/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8661/2048) (2809/1048576) (by norm_num) hx20
  have hc20r : (-2335755059/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4624054557/10000000000) := cos_encl2 _ (8661/2048) (isub (-2335755059/5000000000) (-4624054557/10000000000) (imul_py (-4647790677/10000000000) (-2323886999/5000000000) pt275.1 hd20.1 (by norm_num)) (imul_nx (-23719441/10000000000) (23719441/10000000000) pt275.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1773343541/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8841784267/10000000000) := sin_encl2 _ (8661/2048) (iadd (-1773343541/2000000000) (-8841784267/10000000000) (imul_py (-1106783359/1250000000) (-88542351/100000000) pt275.2 hd20.1 (by norm_num)) (imul_nx (-12450833/10000000000) (12450833/10000000000) pt275.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2335755059/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4624054557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1773343541/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8841784267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-522291051/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1021940383/10000000000) := imul_px (-522291051/5000000000) (-1021940383/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1982659651/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1954080839/10000000000) := imul_px (-1982659651/10000000000) (-1954080839/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1634137481/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2759666371/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (579558803/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (163028613/1000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (139618754471515256179/3276800000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2181799920199426597/51200000000000000) := imul_nn (139618754471515256179/3276800000000000000) (2181799920199426597/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5147529/1048576) (5152887/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (10059/2048) (2679/1048576) (by norm_num) hx21
  have hc21r : (977058457/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2004210471/10000000000) := cos_encl2 _ (10059/2048) (isub (977058457/5000000000) (2004210471/10000000000) (imul_nn (989580231/5000000000) (1979166923/10000000000) pt276.1 hd21.1 (by norm_num)) (imul_nx (-6260887/2500000000) (6260887/2500000000) pt276.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4903622503/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9797099891/10000000000) := sin_encl2 _ (10059/2048) (iadd (-4903622503/5000000000) (-9797099891/10000000000) (imul_py (-1960437689/2000000000) (-2450539113/2500000000) pt276.2 hd21.1 (by norm_num)) (imul_px (-5056561/10000000000) (5056561/10000000000) pt276.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (977058457/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (2004210471/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4903622503/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9797099891/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (421381711/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (218677429/5000000000) := imul_nn (421381711/10000000000) (218677429/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2140117671/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-264078283/1250000000) := imul_px (-2140117671/10000000000) (-264078283/1250000000) hp21 hs21 (by norm_num)
  have hS21 : (-2846893251/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2322311513/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-196200013/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-241170067/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (141752115868515768407/3276800000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354422018744620721793/8192000000000000000) := imul_nn (141752115868515768407/3276800000000000000) (354422018744620721793/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (364393/65536) (364759/65536) hx22r (by norm_num)
  have hd22 := dtrig _ (11393/2048) (183/65536) (by norm_num) hx22
  have hc22r : (46864451/62500000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7535174507/10000000000) := cos_encl2 _ (11393/2048) (isub (46864451/62500000) (7535174507/10000000000) (imul_nn (187918217/250000000) (7516757987/10000000000) pt277.1 hd22.1 (by norm_num)) (imul_nx (-460413/250000000) (460413/250000000) pt277.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6616317327/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6574312647/10000000000) := sin_encl2 _ (11393/2048) (iadd (-6616317327/10000000000) (-6574312647/10000000000) (imul_py (-1648831961/2500000000) (-659530213/1000000000) pt277.2 hd22.1 (by norm_num)) (imul_px (-20989483/10000000000) (20989483/10000000000) pt277.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (46864451/62500000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7535174507/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6616317327/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6574312647/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (78972899/500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (80325287/500000000) := imul_nn (78972899/500000000) (80325287/500000000) hp22 hc22 (by norm_num)
  have hi22 : (-88162787/625000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-692412529/5000000000) := imul_px (-88162787/625000000) (-692412529/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1267435271/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-715805773/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2391604657/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-233395649/1250000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (71895314624125799477/1638400000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359518902292755119067/8192000000000000000) := imul_nn (71895314624125799477/1638400000000000000) (359518902292755119067/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6482613/1048576) (6488395/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12667/2048) (2891/1048576) (by norm_num) hx23
  have hc23r : (9949155449/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1990919089/2000000000) := cos_encl2 _ (12667/2048) (isub (9949155449/10000000000) (1990919089/2000000000) (imul_nn (4975928267/5000000000) (248797359/250000000) pt278.1 hd23.1 (by norm_num)) (imul_nx (-540217/2000000000) (540217/2000000000) pt278.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1007131241/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-14878927/156250000) := sin_encl2 _ (12667/2048) (iadd (-1007131241/10000000000) (-14878927/156250000) (imul_py (-979693147/10000000000) (-489844711/5000000000) pt278.2 hd23.1 (by norm_num)) (imul_px (-13719047/5000000000) (13719047/5000000000) pt278.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9949155449/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (1990919089/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1007131241/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-14878927/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1024643371/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (2075678201/10000000000) := imul_nn (1024643371/5000000000) (2075678201/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-210001539/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-196140871/10000000000) := imul_px (-210001539/10000000000) (-196140871/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (781851471/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (339968107/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-650401549/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-2063306063/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (145742370605883118859/3276800000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (364398830241628687223/8192000000000000000) := imul_nn (145742370605883118859/3276800000000000000) (364398830241628687223/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (129693/262144) (131171/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (1019/2048) (739/262144) (by norm_num) hx24
  have hc24r : (8774014399/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (27502997/31250000) := cos_encl2 _ (1019/2048) (isub (8774014399/10000000000) (27502997/31250000) (imul_nn (439373463/500000000) (8787504179/10000000000) pt279.1 hd24.1 (by norm_num)) (imul_px (-13454861/10000000000) (13454861/10000000000) pt279.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1187006071/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4797588277/10000000000) := sin_encl2 _ (1019/2048) (iadd (1187006071/2500000000) (4797588277/10000000000) (imul_nn (4772796797/10000000000) (1193203941/2500000000) pt279.2 hd24.1 (by norm_num)) (imul_px (-24772513/10000000000) (24772513/10000000000) pt279.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (8774014399/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (27502997/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1187006071/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4797588277/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (353778119/2000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (449122339/2500000000) := imul_nn (353778119/2000000000) (449122339/2500000000) hp24 hc24 (by norm_num)
  have hi24 : (95722837/1000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (489652107/5000000000) := imul_nn (95722837/1000000000) (489652107/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (1275371033/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (394545223/1250000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-822188913/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-1084001849/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (18451803306573436613/409600000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (369079520955315760439/8192000000000000000) := imul_nn (18451803306573436613/409600000000000000) (369079520955315760439/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (558915/524288) (561853/524288) hx25r (by norm_num)
  have hd25 := dtrig _ (2189/2048) (1469/524288) (by norm_num) hx25
  have hc25r : (4786765857/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4835910187/10000000000) := cos_encl2 _ (2189/2048) (isub (4786765857/10000000000) (4835910187/10000000000) (imul_nn (2405664289/5000000000) (2405673733/5000000000) pt280.1 hd25.1 (by norm_num)) (imul_px (-24562721/10000000000) (24562721/10000000000) pt280.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (4376475617/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8779947431/10000000000) := sin_encl2 _ (2189/2048) (iadd (4376475617/5000000000) (8779947431/10000000000) (imul_nn (4383216063/5000000000) (8766466539/10000000000) pt280.2 hd25.1 (by norm_num)) (imul_px (-3370223/2500000000) (3370223/2500000000) pt280.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (4786765857/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (4835910187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (4376475617/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8779947431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (189078041/2000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (193436569/2000000000) := imul_nn (189078041/2000000000) (193436569/2000000000) hp25 hc25 (by norm_num)
  have hi25 : (1728715089/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (219498869/1250000000) := imul_nn (1728715089/10000000000) (219498869/1250000000) hp25 hs25 (by norm_num)
  have hS25 : (3496132271/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4123544629/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (84337263/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (671989103/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26r : (149413049137083806283/3276800000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373576607146184227841/8192000000000000000) := imul_nn (149413049137083806283/3276800000000000000) (373576607146184227841/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1693389/1048576) (1699123/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3313/2048) (2867/1048576) (by norm_num) hx26
  have hc26r : (-247967329/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-441309297/10000000000) := cos_encl2 _ (3313/2048) (isub (-247967329/5000000000) (-441309297/10000000000) (imul_py (-234311427/5000000000) (-468621101/10000000000) pt281.1 hd26.1 (by norm_num)) (imul_px (-6827951/2500000000) (6827951/2500000000) pt281.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (2496923739/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9990294899/10000000000) := sin_encl2 _ (3313/2048) (iadd (2496923739/2500000000) (9990294899/10000000000) (imul_nn (4994488129/5000000000) (9989013597/10000000000) pt281.2 hd26.1 (by norm_num)) (imul_nx (-640651/5000000000) (640651/5000000000) pt281.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-247967329/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-441309297/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (2496923739/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9990294899/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-19452171/2000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-10681661/1250000000) := imul_px (-19452171/2000000000) (-10681661/1250000000) hp26 hc26 (by norm_num)
  have hi26 : (483493879/2500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1959259359/10000000000) := imul_nn (483493879/2500000000) (1959259359/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (424858927/1250000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4038091341/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (2018312779/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1315624231/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27r : (18892972854756148357/409600000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (377903950893025562369/8192000000000000000) := imul_nn (18892972854756148357/409600000000000000) (377903950893025562369/8192000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (280903/131072) (281657/131072) hx27r (by norm_num)
  have hd27 := dtrig _ (4395/2048) (377/131072) (by norm_num) hx27
  have hc27r : (-2732079319/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2707933657/5000000000) := cos_encl2 _ (4395/2048) (isub (-2732079319/5000000000) (-2707933657/5000000000) (imul_py (-1360006057/2500000000) (-1360000431/2500000000) pt282.1 hd27.1 (by norm_num)) (imul_px (-2413441/1000000000) (2413441/1000000000) pt282.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (4187577351/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4203241749/5000000000) := sin_encl2 _ (4395/2048) (iadd (4187577351/5000000000) (4203241749/5000000000) (imul_nn (1678160349/2000000000) (1678167291/2000000000) pt282.2 hd27.1 (by norm_num)) (imul_nx (-15647043/10000000000) (15647043/10000000000) pt282.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-2732079319/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-2707933657/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (4187577351/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (4203241749/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-525789281/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1028950537/10000000000) := imul_px (-525789281/5000000000) (-1028950537/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (6215547/39062500) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (404457411/2500000000) := imul_nn (6215547/39062500) (404457411/2500000000) hp27 hs27 (by norm_num)
  have hS27 : (1173646427/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (752285201/2500000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3609492811/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (2124539053/5000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28r : (76405783316040648811/1638400000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (47759237667662782593/1024000000000000000) := imul_nn (76405783316040648811/1638400000000000000) (47759237667662782593/1024000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (21725/8192) (21771/8192) hx28r (by norm_num)
  have hd28 := dtrig _ (5437/2048) (23/8192) (by norm_num) hx28
  have hc28r : (-8851442561/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1765027857/2000000000) := cos_encl2 _ (5437/2048) (isub (-8851442561/10000000000) (-1765027857/2000000000) (imul_py (-8838308341/10000000000) (-1767654701/2000000000) pt283.1 hd28.1 (by norm_num)) (imul_px (-656711/500000000) (656711/500000000) pt283.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (4653233421/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2351440517/5000000000) := sin_encl2 _ (5437/2048) (iadd (4653233421/10000000000) (2351440517/5000000000) (imul_nn (584756001/1250000000) (4678066447/10000000000) pt283.2 hd28.1 (by norm_num)) (imul_nx (-24814587/10000000000) (24814587/10000000000) pt283.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-8851442561/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1765027857/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (4653233421/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (2351440517/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-418191643/2500000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-823112621/5000000000) := imul_px (-418191643/2500000000) (-823112621/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (868005599/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (111095199/1250000000) := imul_nn (868005599/10000000000) (111095199/1250000000) hp28 hs28 (by norm_num)
  have hS28 : (337263141/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (681457781/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (447749841/1000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (2568919849/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3115453/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29r : (19302602433413291069/409600000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (3088780057297459239/65536000000000000) := imul_nn (19302602433413291069/409600000000000000) (3088780057297459239/65536000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (3295875/1048576) (3301757/1048576) hx29r (by norm_num)
  have hd29 := dtrig _ (6443/2048) (2941/1048576) (by norm_num) hx29
  have hc29r : (-2000005311/2000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9999740209/10000000000) := cos_encl2 _ (6443/2048) (isub (-2000005311/2000000000) (-9999740209/10000000000) (imul_py (-9999903049/10000000000) (-1999972743/2000000000) pt284.1 hd29.1 (by norm_num)) (imul_nx (-61753/5000000000) (61753/5000000000) pt284.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (-1441631/200000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3197359/2000000000) := sin_encl2 _ (6443/2048) (iadd (-1441631/200000000) (-3197359/2000000000) (imul_py (-2201713/500000000) (-8806817/2000000000) pt284.2 hd29.1 (by norm_num)) (imul_nx (-2804729/1000000000) (2804729/1000000000) pt284.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-2000005311/2000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9999740209/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (-1441631/200000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3197359/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-14855677/80000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1832639051/10000000000) := imul_px (-14855677/80000000) (-1832639051/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-6692609/5000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1464939/5000000000) := imul_px (-6692609/5000000000) (-1464939/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-1182433343/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-469723489/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (558014149/1250000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (256745491/500000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (3063089/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30r : (155975510725601383531/3276800000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (389984692978867778677/8192000000000000000) := imul_nn (155975510725601383531/3276800000000000000) (389984692978867778677/8192000000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (3793377/1048576) (3799583/1048576) hx30r (by norm_num)
  have hd30 := dtrig _ (7415/2048) (3103/1048576) (by norm_num) hx30
  have hc30r : (-8888142809/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2215206343/2500000000) := cos_encl2 _ (7415/2048) (isub (-8888142809/10000000000) (-2215206343/2500000000) (imul_py (-55465647/62500000) (-8874464661/10000000000) pt285.1 hd30.1 (by norm_num)) (imul_nx (-13639289/10000000000) (13639289/10000000000) pt285.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-927059023/2000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2291375579/5000000000) := sin_encl2 _ (7415/2048) (iadd (-927059023/2000000000) (-2291375579/5000000000) (imul_py (-1152258307/2500000000) (-921802609/2000000000) pt285.2 hd30.1 (by norm_num)) (imul_nx (-26261887/10000000000) (26261887/10000000000) pt285.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-8888142809/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-2215206343/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-927059023/2000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-2291375579/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-811373367/5000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1596405257/10000000000) := imul_px (-811373367/5000000000) (-1596405257/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-846285909/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-825648597/10000000000) := imul_px (-846285909/10000000000) (-825648597/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-2805180077/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-1033064373/5000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (3617827283/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (4309261223/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (3013279/16777216) := rpow_mid 31 (by norm_num) rp287 rp288 h1 h2
  have hx31r : (157479219210440881941/3276800000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (12304512714174210929/256000000000000000) := imul_nn (157479219210440881941/3276800000000000000) (12304512714174210929/256000000000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (4274563/1048576) (4280957/1048576) hx31r (by norm_num)
  have hd31 := dtrig _ (8355/2048) (3197/1048576) (by norm_num) hx31
  have hc31r : (-2969313907/5000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-235577169/400000000) := cos_encl2 _ (8355/2048) (isub (-2969313907/5000000000) (-235577169/400000000) (imul_py (-739255283/1250000000) (-236560591/400000000) pt286.1 hd31.1 (by norm_num)) (imul_nx (-491711/200000000) (491711/200000000) pt286.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-2020445947/2500000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8045683697/10000000000) := sin_encl2 _ (8355/2048) (iadd (-2020445947/2500000000) (-8045683697/10000000000) (imul_py (-8063752483/10000000000) (-4031857501/5000000000) pt286.2 hd31.1 (by norm_num)) (imul_nx (-3606261/2000000000) (3606261/2000000000) pt286.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-2969313907/5000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-235577169/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-2020445947/2500000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-8045683697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-1066609769/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-1043677531/10000000000) := imul_px (-1066609769/10000000000) (-1043677531/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-90720763/625000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-712895849/5000000000) := imul_px (-90720763/625000000) (-712895849/5000000000) hp31 hs31 (by norm_num)
  have hS31 : (-1935894923/5000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-3109806277/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (86651803/400000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (115338781/400000000) := SI_step 30 hI30 hi31 (by norm_num)
  have e1 := imul_nx (1542755457/10000000000) (1935894923/10000000000) hM hS31 (by norm_num)
  have e2 := imul_nn (30317421217/10000000000) (1261220929/312500000) hT hI31 (by norm_num)
  have e3 := icmul (-33064902839/10000000000) (-32354003461/10000000000) (((31:ℕ)):ℝ) (by positivity) hr31 (by norm_num)
  have hPR : (-240945233/2000000000) ≤ PRe 31 σ t ∧ PRe 31 σ t ≤ (994096119/1000000000) := iadd (-240945233/2000000000) (994096119/1000000000) (iadd (15930088337/5000000000) (42294964651/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-27096148409/5000000000) (-43521913469/10000000000) hT hS31 (by norm_num)
  have f2 := imul_py (-1441734763/10000000000) (-1074685447/10000000000) hM hI31 (by norm_num)
  have f3 := icmul (-2812343653/625000000) (-22099771319/5000000000) (((31:ℕ)):ℝ) (by positivity) hi31 (by norm_num)
  have hPI : (-8918068733/10000000000) ≤ PIm 31 σ t ∧ PIm 31 σ t ≤ (1458659871/5000000000) := isub (-8918068733/10000000000) (1458659871/5000000000) (isub (-53117611371/10000000000) (-21040089353/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (129/256) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (5177619/100000000) (106660977/2000000000) hM hr31 (by norm_num)
  have u2 := imul_px (-2031666681/1000000000) (-159632279/80000000) hT hi31 (by norm_num)
  have hY := iadd (-1979890491/1000000000) (-1942072999/1000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-14929021329/10000000000) (-14606325651/10000000000) hT hr31 (by norm_num)
  have v2 := imul_nx (14146527/200000000) (90720763/1250000000) hM hi31 (by norm_num)
  have hYI := isub (-15654787433/10000000000) (-15313652001/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-129/512) (-127/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1961596788317/10000000000) (-980548217911/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (273373127/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (204675228619/10000000000) (104612914863/5000000000) hw hr31 (by norm_num)
  have g2 := imul_px (-3968099/250000000) (0) hwi hi31 (by norm_num)
  have hZ := iadd (204516504659/10000000000) (104612914863/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5831649/500000000) (0) hwi hr31 (by norm_num)
  have g4 := imul_nx (279611501717/10000000000) (35591511467/1250000000) hw hi31 (by norm_num)
  have hZI := isub (-71212181179/2500000000) (-279611501717/10000000000) g3 g4 (by norm_num)
  have hPR2 : (452770719/500000000) ≤ PRe2 31 σ t ∧ PRe2 31 σ t ≤ (637589021/312500000) := PRe2_encl 31 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-253370639/1250000000) ≤ PIm2 31 σ t ∧ PIm2 31 σ t ≤ (4996534819/5000000000) := PIm2_encl 31 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (452770719/500000000)^2 ≤ PRe2 31 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 31 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 31 σ t (1/2) (129/256) (114661/8192) (3013279/16777216) (452770719/500000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp31.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (114661/8192) ≤ t) (h4 : t ≤ (229349/16384)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114661/8192) ≤ t ∧ t ≤ (229349/16384) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (39738474435038552127/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (79486306357223358533/8192000000000000000) := imul_nn (39738474435038552127/4096000000000000000) (79486306357223358533/8192000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (896049/262144) (896463/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3501/1024) (207/262144) (by norm_num) hx2
  have hc2r : (-4809999449/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-192313433/200000000) := cos_encl2 _ (3501/1024) (isub (-4809999449/5000000000) (-192313433/200000000) (imul_py (-4808918387/5000000000) (-4808916887/5000000000) pt289.1 hd2.1 (by norm_num)) (imul_nx (-540531/2500000000) (540531/2500000000) pt289.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-686424767/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2730508909/10000000000) := sin_encl2 _ (3501/1024) (iadd (-686424767/2500000000) (-2730508909/10000000000) (imul_py (-85565763/312500000) (-2738103561/10000000000) pt289.2 hd2.1 (by norm_num)) (imul_nx (-1898663/2500000000) (1898663/2500000000) pt289.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4809999449/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-192313433/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-686424767/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2730508909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-340118403/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6780920223/10000000000) := imul_px (-340118403/500000000) (-6780920223/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-242687861/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-48138507/250000000) := imul_px (-242687861/1250000000) (-48138507/250000000) hp2 hs2 (by norm_num)
  have hS2 : (159881597/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3219079777/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-242687861/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-48138507/250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (62983991815433648329/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (251965629793946251651/16384000000000000000) := imul_nn (62983991815433648329/4096000000000000000) (251965629793946251651/16384000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2947105/1048576) (2949087/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2879/1024) (991/1048576) (by norm_num) hx3
  have hc3r : (-1892652449/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-378285271/400000000) := cos_encl2 _ (2879/1024) (isub (-1892652449/2000000000) (-378285271/400000000) (imul_py (-9460199123/10000000000) (-9460194897/10000000000) pt290.1 hd3.1 (by norm_num)) (imul_px (-1531561/5000000000) (1531561/5000000000) pt290.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3232142889/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1625012921/5000000000) := sin_encl2 _ (2879/1024) (iadd (3232142889/10000000000) (1625012921/5000000000) (imul_nn (3241083641/10000000000) (324108509/1000000000) pt290.2 hd3.1 (by norm_num)) (imul_nx (-558797/625000000) (558797/625000000) pt290.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1892652449/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-378285271/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3232142889/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1625012921/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5463618599/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5436694531/10000000000) := imul_px (-5463618599/10000000000) (-5436694531/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (464521749/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1876403843/10000000000) := imul_nn (464521749/2500000000) (1876403843/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2265986659/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1108807377/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-20853973/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-49136437/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (79476948870130421619/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (15897261271434488611/819200000000000000) := imul_nn (79476948870130421619/4096000000000000000) (15897261271434488611/819200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (72613/131072) (72923/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (1137/2048) (155/131072) (by norm_num) hx4
  have hc4r : (2122959723/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2126077793/2500000000) := cos_encl2 _ (1137/2048) (isub (2122959723/2500000000) (2126077793/2500000000) (imul_nn (424903603/500000000) (2124519501/2500000000) pt291.1 hd4.1 (by norm_num)) (imul_px (-389573/625000000) (389573/625000000) pt291.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1052174749/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2640488171/5000000000) := sin_encl2 _ (1137/2048) (iadd (1052174749/2000000000) (2640488171/5000000000) (imul_nn (3294327/6250000) (5270926887/10000000000) pt291.2 hd4.1 (by norm_num)) (imul_px (-2009891/2000000000) (2009891/2000000000) pt291.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2122959723/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2126077793/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1052174749/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2640488171/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1055746919/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (21260783/50000000) := imul_nn (1055746919/2500000000) (21260783/50000000) hp4 hc4 (by norm_num)
  have hi4 : (654057539/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2640488801/10000000000) := imul_nn (654057539/2500000000) (2640488801/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1957001017/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1017270923/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (316601783/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (647838091/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (184539760477499361387/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (36912297577905252151/1638400000000000000) := imul_nn (184539760477499361387/8192000000000000000) (36912297577905252151/1638400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3855895/1048576) (3858921/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3767/1024) (1513/1048576) (by norm_num) hx5
  have hc5r : (-8599249941/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8584475353/10000000000) := cos_encl2 _ (3767/1024) (isub (-8599249941/10000000000) (-8584475353/10000000000) (imul_py (-107398339/125000000) (-4295929087/5000000000) pt292.1 hd5.1 (by norm_num)) (imul_nx (-7382821/10000000000) (7382821/10000000000) pt292.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-128225479/250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2552109631/5000000000) := sin_encl2 _ (3767/1024) (iadd (-128225479/250000000) (-2552109631/5000000000) (imul_py (-1637319/3200000) (-5116616547/10000000000) pt292.2 hd5.1 (by norm_num)) (imul_nx (-2479457/2000000000) (2479457/2000000000) pt292.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8599249941/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8584475353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-128225479/250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2552109631/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3845702977/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3815032543/10000000000) := imul_px (-3845702977/10000000000) (-3815032543/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-229376799/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2268369561/10000000000) := imul_px (-229376799/1000000000) (-2268369561/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-47217549/250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1780490697/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (119523137/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (322982803/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (205444932501050920981/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (82187648501637861361/3276800000000000000) := imul_nn (205444932501050920981/8192000000000000000) (82187648501637861361/3276800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1632845/262144) (1633715/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (1595/256) (435/262144) (by norm_num) hx6
  have hc6r : (9985219921/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9986982411/10000000000) := cos_encl2 _ (1595/256) (isub (9985219921/10000000000) (9986982411/10000000000) (imul_nn (9986094291/10000000000) (9986108041/10000000000) pt293.1 hd6.1 (by norm_num)) (imul_nx (-87437/1000000000) (87437/1000000000) pt293.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-543492319/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-51034983/1000000000) := sin_encl2 _ (1595/256) (iadd (-543492319/10000000000) (-51034983/1000000000) (imul_py (-263460719/5000000000) (-526920711/10000000000) pt293.2 hd6.1 (by norm_num)) (imul_px (-16570881/10000000000) (16570881/10000000000) pt293.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9985219921/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9986982411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-543492319/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-51034983/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (161920627/400000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1019292459/2500000000) := imul_nn (161920627/400000000) (1019292459/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-221879883/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-41379241/2000000000) := imul_px (-221879883/10000000000) (-41379241/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (431862743/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2296679139/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (17166391/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (58043299/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (223120003600724150519/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (111573136693972832799/4096000000000000000) := imul_nn (223120003600724150519/8192000000000000000) (111573136693972832799/4096000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (551331/262144) (552285/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4311/2048) (477/262144) (by norm_num) hx7
  have hc7r : (-5107051231/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1015144119/2000000000) := cos_encl2 _ (4311/2048) (isub (-5107051231/10000000000) (-1015144119/2000000000) (imul_py (-318211883/625000000) (-2545690849/5000000000) pt294.1 hd7.1 (by norm_num)) (imul_px (-15661103/10000000000) (15661103/10000000000) pt294.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8597564411/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8616107357/10000000000) := sin_encl2 _ (4311/2048) (iadd (8597564411/10000000000) (8616107357/10000000000) (imul_nn (8606828759/10000000000) (8606843009/10000000000) pt294.2 hd7.1 (by norm_num)) (imul_nx (-2316087/2500000000) (2316087/2500000000) pt294.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5107051231/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1015144119/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8597564411/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8616107357/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1930284657/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1903914073/10000000000) := imul_px (-1930284657/10000000000) (-1903914073/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1612482757/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (814145927/2500000000) := imul_nn (1612482757/5000000000) (814145927/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (114514529/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (196382533/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (648426381/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1686335153/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (238430846610444467561/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (476917838142933056723/16384000000000000000) := imul_nn (238430846610444467561/8192000000000000000) (476917838142933056723/16384000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2082589/524288) (2084579/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8139/2048) (995/524288) (by norm_num) hx8
  have hc8r : (-1348822957/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3358014443/5000000000) := cos_encl2 _ (8139/2048) (isub (-1348822957/2000000000) (-3358014443/5000000000) (imul_py (-841259737/1250000000) (-269202631/400000000) pt295.1 hd8.1 (by norm_num)) (imul_nx (-14036889/10000000000) (14036889/10000000000) pt295.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7409126357/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-115368253/156250000) := sin_encl2 _ (8139/2048) (iadd (-7409126357/10000000000) (-115368253/156250000) (imul_py (-1479270787/2000000000) (-3698170307/5000000000) pt295.2 hd8.1 (by norm_num)) (imul_nx (-6386211/5000000000) (6386211/5000000000) pt295.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1348822957/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3358014443/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7409126357/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-115368253/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2384405613/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1177632317/5000000000) := imul_px (-2384405613/10000000000) (-1177632317/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-523904561/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2589366027/10000000000) := imul_px (-523904561/2000000000) (-2589366027/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-431075311/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-122656223/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (6226091/100000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (783304279/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (62983991815460249681/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (503931259587689070739/16384000000000000000) := imul_nn (62983991815460249681/2048000000000000000) (503931259587689070739/16384000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5894211/1048576) (5898173/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2879/512) (1981/1048576) (by norm_num) hx9
  have hc9r : (246483567/312500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (494416171/625000000) := cos_encl2 _ (2879/512) (isub (246483567/312500000) (494416171/625000000) (imul_nn (7899059391/10000000000) (7899073489/10000000000) pt296.1 hd9.1 (by norm_num)) (imul_nx (-11585247/10000000000) (11585247/10000000000) pt296.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6147185223/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3058663981/5000000000) := sin_encl2 _ (2879/512) (iadd (-6147185223/10000000000) (-3058663981/5000000000) (imul_py (-1226452413/2000000000) (-76653139/125000000) pt296.2 hd9.1 (by norm_num)) (imul_px (-7461579/5000000000) (7461579/5000000000) pt296.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (246483567/312500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (494416171/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6147185223/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3058663981/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2606687553/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2636887503/10000000000) := imul_nn (2606687553/10000000000) (2636887503/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2049062719/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1010840883/5000000000) := imul_px (-2049062719/10000000000) (-1010840883/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (225655499/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (134877587/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1426453619/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1238377487/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (26401670934768298571/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (264047794246648017681/8192000000000000000) := imul_nn (26401670934768298571/819200000000000000) (264047794246648017681/8192000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (425947/524288) (428069/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (417/512) (1061/524288) (by norm_num) hx10
  have hc10r : (6847929237/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6877382027/10000000000) := cos_encl2 _ (417/512) (isub (6847929237/10000000000) (6877382027/10000000000) (imul_nn (1372529721/2000000000) (6862662659/10000000000) pt297.1 hd10.1 (by norm_num)) (imul_px (-1839921/1250000000) (1839921/1250000000) pt297.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7259601211/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3643696003/5000000000) := sin_encl2 _ (417/512) (iadd (7259601211/10000000000) (3643696003/5000000000) (imul_nn (7273489161/10000000000) (909188007/1250000000) pt297.2 hd10.1 (by norm_num)) (imul_px (-277759/200000000) (277759/200000000) pt297.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6847929237/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (6877382027/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7259601211/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3643696003/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (214611429/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (434964033/2000000000) := imul_nn (214611429/1000000000) (434964033/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (2275130679/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (460895353/2000000000) := imul_nn (2275130679/10000000000) (460895353/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (324678161/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (28492081/100000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (42433853/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (533049639/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (137472534937113289937/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (549954882921238169787/16384000000000000000) := imul_nn (137472534937113289937/4096000000000000000) (549954882921238169787/16384000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2250467/1048576) (2255133/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (275/128) (2333/1048576) (by norm_num) hx11
  have hc11r : (-1369783197/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1088368113/2000000000) := cos_encl2 _ (275/128) (isub (-1369783197/2500000000) (-1088368113/2000000000) (imul_py (-1092098687/2000000000) (-2730239959/5000000000) pt298.1 hd11.1 (by norm_num)) (imul_px (-18639353/10000000000) (18639353/10000000000) pt298.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4182680121/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (335587173/400000000) := sin_encl2 _ (275/128) (iadd (4182680121/5000000000) (335587173/400000000) (imul_nn (1675501883/2000000000) (1047191269/1250000000) pt298.2 hd11.1 (by norm_num)) (imul_nx (-12149173/10000000000) (12149173/10000000000) pt298.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1369783197/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1088368113/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4182680121/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (335587173/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1652021363/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-812739469/5000000000) := imul_px (-1652021363/10000000000) (-812739469/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2498734889/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2529584517/10000000000) := imul_nn (2498734889/10000000000) (2529584517/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (37816157/400000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (611864581/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3347411949/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (719136759/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (284921881371234430643/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (569910855222432820657/16384000000000000000) := imul_nn (284921881371234430643/8192000000000000000) (569910855222432820657/16384000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1764005/524288) (1766235/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6895/2048) (1115/524288) (by norm_num) hx12
  have hc12r : (-9752450261/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4871467109/5000000000) := cos_encl2 _ (6895/2048) (isub (-9752450261/10000000000) (-4871467109/5000000000) (imul_py (-4873851631/5000000000) (-9747681217/10000000000) pt299.1 hd12.1 (by norm_num)) (imul_nx (-4746999/10000000000) (4746999/10000000000) pt299.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-112641639/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2211366971/10000000000) := sin_encl2 _ (6895/2048) (iadd (-112641639/500000000) (-2211366971/10000000000) (imul_py (-174383/781250) (-2232097351/10000000000) pt299.2 hd12.1 (by norm_num)) (imul_nx (-1036519/500000000) (1036519/500000000) pt299.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9752450261/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4871467109/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-112641639/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2211366971/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1407645793/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-696343259/2500000000) := imul_px (-1407645793/5000000000) (-696343259/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-325168599/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-632199889/10000000000) := imul_px (-325168599/5000000000) (-632199889/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1869887661/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-780821937/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2697074751/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1481741953/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (294099658275789741939/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (58826857018465085807/1638400000000000000) := imul_nn (294099658275789741939/8192000000000000000) (58826857018465085807/1638400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4702327/1048576) (4707209/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9189/2048) (2441/1048576) (by norm_num) hx13
  have hc13r : (-451866823/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2213949173/10000000000) := cos_encl2 _ (9189/2048) (isub (-451866823/2000000000) (-2213949173/10000000000) (imul_py (-89465787/400000000) (-2236638613/10000000000) pt300.1 hd13.1 (by norm_num)) (imul_nx (-141809/62500000) (141809/62500000) pt300.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-609491797/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1948285777/2000000000) := sin_encl2 _ (9189/2048) (iadd (-609491797/625000000) (-1948285777/2000000000) (imul_py (-1218332753/1250000000) (-9746635613/10000000000) pt300.2 hd13.1 (by norm_num)) (imul_nx (-650841/1250000000) (650841/1250000000) pt300.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-451866823/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2213949173/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-609491797/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1948285777/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1002603/16000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1899741/31250000) := imul_px (-1002603/16000000) (-1899741/31250000) hp13 hc13 (by norm_num)
  have hi13 : (-2704683207/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2674849753/10000000000) := imul_px (-2704683207/10000000000) (-2674849753/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-312064317/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1084780497/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-951057/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (288634153/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (3782461905886344319/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (75658144936266855631/2048000000000000000) := imul_nn (3782461905886344319/102400000000000000) (75658144936266855631/2048000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5790419/1048576) (5795117/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5657/1024) (2349/1048576) (by norm_num) hx14
  have hc14r : (7241388459/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7272232917/10000000000) := cos_encl2 _ (5657/1024) (isub (7241388459/10000000000) (7272232917/10000000000) (imul_nn (7256801583/10000000000) (7256819793/10000000000) pt301.1 hd14.1 (by norm_num)) (imul_nx (-3853281/2500000000) (3853281/2500000000) pt301.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3448279691/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-858003617/1250000000) := sin_encl2 _ (5657/1024) (iadd (-3448279691/5000000000) (-858003617/1250000000) (imul_py (-860037849/1250000000) (-3440142763/5000000000) pt301.2 hd14.1 (by norm_num)) (imul_px (-1625659/1000000000) (1625659/1000000000) pt301.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7241388459/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7272232917/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3448279691/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-858003617/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (957746431/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1943587049/10000000000) := imul_nn (957746431/5000000000) (1943587049/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1843184019/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-22695921/125000000) := imul_px (-1843184019/10000000000) (-22695921/125000000) hp14 hs14 (by norm_num)
  have hS14 : (-290510837/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-45194789/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-74031699/400000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1527039527/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (310507744108472834131/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (2426127365518733591/64000000000000000) := imul_nn (310507744108472834131/8192000000000000000) (2426127365518733591/64000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (107301/524288) (109787/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (53/256) (1243/524288) (by norm_num) hx15
  have hc15r : (9781553807/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9791328073/10000000000) := cos_encl2 _ (53/256) (isub (9781553807/10000000000) (9791328073/10000000000) (imul_nn (9786427187/10000000000) (9786454693/10000000000) pt302.1 hd15.1 (by norm_num)) (imul_px (-243669/500000000) (243669/500000000) pt302.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1016173361/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1039378313/5000000000) := sin_encl2 _ (53/256) (iadd (1016173361/5000000000) (1039378313/5000000000) (imul_nn (411109757/2000000000) (2055554563/10000000000) pt302.2 hd15.1 (by norm_num)) (imul_px (-23202063/10000000000) (23202063/10000000000) pt302.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9781553807/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9791328073/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1016173361/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1039378313/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (624752339/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2528111471/10000000000) := imul_nn (624752339/2500000000) (2528111471/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (259613839/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (268366479/5000000000) := imul_nn (259613839/5000000000) (268366479/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (958993841/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1151068763/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1331564797/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-990306569/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (158953897740313931281/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (158972612714294199981/4096000000000000000) := imul_nn (158953897740313931281/4096000000000000000) (158972612714294199981/4096000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1161809/1048576) (1166767/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1137/1024) (2479/1048576) (by norm_num) hx16
  have hc16r : (44222741/100000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (892929077/2000000000) := cos_encl2 _ (1137/1024) (isub (44222741/100000000) (892929077/2000000000) (imul_nn (4443453533/10000000000) (138858311/312500000) pt303.1 hd16.1 (by norm_num)) (imul_px (-21179433/10000000000) (21179433/10000000000) pt303.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8948019471/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4484527313/5000000000) := sin_encl2 _ (1137/1024) (iadd (8948019471/10000000000) (4484527313/5000000000) (imul_nn (895852453/1000000000) (8958549567/10000000000) pt303.2 hd16.1 (by norm_num)) (imul_px (-10505059/10000000000) (10505059/10000000000) pt303.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (44222741/100000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (892929077/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8948019471/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4484527313/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (136707353/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1116161879/10000000000) := imul_nn (136707353/1250000000) (1116161879/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (2212906807/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1121132363/5000000000) := imul_nn (2212906807/10000000000) (1121132363/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (1505823253/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (683659881/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (88134201/1000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1251958157/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (81214768810680500359/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (649794647246154350739/16384000000000000000) := imul_nn (81214768810680500359/2048000000000000000) (649794647246154350739/16384000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2051573/1048576) (2056715/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1003/512) (2571/1048576) (by norm_num) hx17
  have hc17r : (-3807813681/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1881206483/5000000000) := cos_encl2 _ (1003/512) (isub (-3807813681/10000000000) (-1881206483/5000000000) (imul_py (-3785119013/10000000000) (-1892553817/5000000000) pt304.1 hd17.1 (by norm_num)) (imul_px (-5673667/2500000000) (5673667/2500000000) pt304.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4623327849/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2316311241/2500000000) := sin_encl2 _ (1003/512) (iadd (4623327849/5000000000) (2316311241/2500000000) (imul_nn (9255936419/10000000000) (9255964243/10000000000) pt304.2 hd17.1 (by norm_num)) (imul_nx (-9280721/10000000000) (9280721/10000000000) pt304.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3807813681/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1881206483/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4623327849/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2316311241/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-923531023/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-902475241/10000000000) := imul_px (-923531023/10000000000) (-902475241/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (443591807/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1123576661/5000000000) := imul_nn (443591807/2000000000) (1123576661/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2088115483/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (628956041/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (619860209/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3499111479/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (41426614516503034883/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (33145193615096640697/819200000000000000) := imul_nn (41426614516503034883/1024000000000000000) (33145193615096640697/819200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2890127/1048576) (2895473/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2825/1024) (2673/1048576) (by norm_num) hx18
  have hc18r : (-290179141/312500000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9266658907/10000000000) := cos_encl2 _ (2825/1024) (isub (-290179141/312500000) (-9266658907/10000000000) (imul_py (-463810539/500000000) (-9276180639/10000000000) pt305.1 hd18.1 (by norm_num)) (imul_px (-2380433/2500000000) (2380433/2500000000) pt305.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (927891813/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1879436347/5000000000) := sin_encl2 _ (2825/1024) (iadd (927891813/2500000000) (1879436347/5000000000) (imul_nn (233450869/625000000) (1867613021/5000000000) pt305.2 hd18.1 (by norm_num)) (imul_nx (-5911663/2500000000) (5911663/2500000000) pt305.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-290179141/312500000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9266658907/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (927891813/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1879436347/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-2188669397/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-431929887/2000000000) := imul_px (-2188669397/10000000000) (-431929887/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (865002607/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (885975299/10000000000) := imul_nn (865002607/10000000000) (885975299/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-50276957/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (356174729/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (991075913/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2192543389/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (337612317790095280839/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (84413016929131168033/2048000000000000000) := imul_nn (337612317790095280839/8192000000000000000) (84413016929131168033/2048000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3683711/1048576) (3689089/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (225/64) (2689/1048576) (by norm_num) hx19
  have hc19r : (-9317985821/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9299215793/10000000000) := cos_encl2 _ (225/64) (isub (-9317985821/10000000000) (-9299215793/10000000000) (imul_py (-581788507/625000000) (-4654292751/5000000000) pt306.1 hd19.1 (by norm_num)) (imul_nx (-9369709/10000000000) (9369709/10000000000) pt306.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-735518157/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-226864761/625000000) := sin_encl2 _ (225/64) (iadd (-735518157/2000000000) (-226864761/625000000) (imul_py (-57089367/156250000) (-3653707473/10000000000) pt306.2 hd19.1 (by norm_num)) (imul_nx (-23871297/10000000000) (23871297/10000000000) pt306.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9317985821/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9299215793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-735518157/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-226864761/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-534423511/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-32952939/156250000) := imul_px (-534423511/2500000000) (-32952939/156250000) hp19 hc19 (by norm_num)
  have hi19 : (-843697777/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-411608971/5000000000) := imul_px (-843697777/10000000000) (-411608971/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1119123979/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1752813367/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (24964847/80000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (890467209/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (343493658217866151389/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (687068201207539778563/16384000000000000000) := imul_nn (343493658217866151389/8192000000000000000) (687068201207539778563/16384000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4436799/1048576) (4442305/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8671/2048) (2753/1048576) (by norm_num) hx20
  have hc20r : (-925561519/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-458117997/1000000000) := cos_encl2 _ (8671/2048) (isub (-925561519/2000000000) (-458117997/1000000000) (imul_py (-2302250859/5000000000) (-4604485847/10000000000) pt307.1 hd20.1 (by norm_num)) (imul_nx (-23305877/10000000000) (23305877/10000000000) pt307.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8888944481/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1772947193/2000000000) := sin_encl2 _ (8671/2048) (iadd (-8888944481/10000000000) (-1772947193/2000000000) (imul_py (-8876855521/10000000000) (-355072997/400000000) pt307.2 hd20.1 (by norm_num)) (imul_nx (-18889/15625000) (18889/15625000) pt307.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-925561519/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-458117997/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8888944481/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1772947193/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-206961983/2000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-506232437/5000000000) := imul_px (-206961983/2000000000) (-506232437/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-124226857/625000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-391830657/2000000000) := imul_px (-124226857/625000000) (-391830657/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-3273057873/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2765278241/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1132976163/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1602715551/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (349087987231697393941/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (4364113603560219173/102400000000000000) := imul_nn (349087987231697393941/8192000000000000000) (4364113603560219173/102400000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1288127/262144) (1289537/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (10069/2048) (705/262144) (by norm_num) hx21
  have hc21r : (200066273/1000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1026670357/5000000000) := cos_encl2 _ (10069/2048) (isub (200066273/1000000000) (1026670357/5000000000) (imul_nn (253374757/1250000000) (506751347/2500000000) pt308.1 hd21.1 (by norm_num)) (imul_nx (-13167663/5000000000) (13167663/5000000000) pt308.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4898929541/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4893460483/5000000000) := sin_encl2 _ (10069/2048) (iadd (-4898929541/5000000000) (-4893460483/5000000000) (imul_py (-9792407731/10000000000) (-9792372317/10000000000) pt308.2 hd21.1 (by norm_num)) (imul_px (-5451351/10000000000) (5451351/10000000000) pt308.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (200066273/1000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1026670357/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4898929541/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4893460483/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (215709377/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (448075963/10000000000) := imul_nn (215709377/5000000000) (448075963/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2138069493/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1055215651/5000000000) := imul_px (-2138069493/10000000000) (-1055215651/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2841639119/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1158601139/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-100509333/1000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-507715751/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (354422018744409745553/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (708927495635482142337/16384000000000000000) := imul_nn (354422018744409745553/8192000000000000000) (708927495635482142337/16384000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2917815/524288) (2920521/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11403/2048) (1353/524288) (by norm_num) hx22
  have hc22r : (3765960799/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1891449317/2500000000) := cos_encl2 _ (11403/2048) (isub (3765960799/5000000000) (1891449317/2500000000) (imul_nn (471802929/625000000) (3774436001/5000000000) pt309.1 hd22.1 (by norm_num)) (imul_nx (-8462633/5000000000) (8462633/5000000000) pt309.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-657802739/1000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1307808733/2000000000) := sin_encl2 _ (11403/2048) (iadd (-657802739/1000000000) (-1307808733/2000000000) (imul_py (-409909153/625000000) (-6558524607/10000000000) pt309.2 hd22.1 (by norm_num)) (imul_px (-9740471/5000000000) (9740471/5000000000) pt309.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3765960799/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1891449317/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-657802739/1000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1307808733/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1586537533/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1613034539/10000000000) := imul_nn (1586537533/10000000000) (1613034539/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-175305143/1250000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-43043623/312500000) := imul_px (-175305143/1250000000) (-43043623/312500000) hp22 hs22 (by norm_num)
  have hS22 : (-627550793/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-704167739/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1203767237/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1885111687/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (179759451146272014083/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (719122462929340349403/16384000000000000000) := imul_nn (179759451146272014083/4096000000000000000) (719122462929340349403/16384000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3243893/524288) (3246731/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (12677/2048) (1419/524288) (by norm_num) hx23
  have hc23r : (9954002877/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (497953969/500000000) := cos_encl2 _ (12677/2048) (isub (9954002877/10000000000) (497953969/500000000) (imul_nn (4978261447/5000000000) (9956559363/10000000000) pt310.1 hd23.1 (by norm_num)) (imul_nx (-2520017/10000000000) (2520017/10000000000) pt310.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-958036131/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-904137311/10000000000) := sin_encl2 _ (12677/2048) (iadd (-958036131/10000000000) (-904137311/10000000000) (imul_py (-931088427/10000000000) (-186217003/2000000000) pt310.2 hd23.1 (by norm_num)) (imul_px (-3368463/1250000000) (3368463/1250000000) pt310.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9954002877/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (497953969/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-958036131/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-904137311/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (512571299/2500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (2076613167/10000000000) := imul_nn (512571299/2500000000) (2076613167/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-99882247/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-186230541/10000000000) := imul_px (-99882247/5000000000) (-186230541/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (79518361/1000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (343111357/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-325912371/1250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-517835557/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (364398830241417481661/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (728883467936676793207/16384000000000000000) := imul_nn (364398830241417481661/8192000000000000000) (728883467936676793207/16384000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (523925/1048576) (529771/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (1029/2048) (2923/1048576) (by norm_num) hx24
  have hc24r : (1750127319/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1097189857/1250000000) := cos_encl2 _ (1029/2048) (isub (1750127319/2000000000) (1097189857/1250000000) (imul_nn (8764060699/10000000000) (273877961/312500000) pt311.1 hd24.1 (by norm_num)) (imul_px (-1678013/1250000000) (1678013/1250000000) pt311.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4791217017/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4840097137/10000000000) := sin_encl2 _ (1029/2048) (iadd (4791217017/10000000000) (4840097137/10000000000) (imul_nn (4815647721/10000000000) (4815666433/10000000000) pt311.2 hd24.1 (by norm_num)) (imul_px (-1526919/625000000) (1526919/625000000) pt311.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1750127319/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1097189857/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4791217017/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4840097137/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (882088749/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (895852323/5000000000) := imul_nn (882088749/5000000000) (895852323/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (965936267/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (123497663/1250000000) := imul_nn (965936267/10000000000) (123497663/1250000000) hp24 hs24 (by norm_num)
  have hS24 : (639840277/2500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1582075037/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1641362701/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-270840231/2500000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (46134940119388055027/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (738245951557902986551/16384000000000000000) := imul_nn (46134940119388055027/1024000000000000000) (738245951557902986551/16384000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (17553/16384) (17647/16384) hx25r (by norm_num)
  have hd25 := dtrig _ (275/256) (47/16384) (by norm_num) hx25
  have hc25r : (236947573/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1197353623/2500000000) := cos_encl2 _ (275/256) (isub (236947573/500000000) (1197353623/2500000000) (imul_nn (2382086587/5000000000) (2382096389/5000000000) pt312.1 hd25.1 (by norm_num)) (imul_px (-12610857/5000000000) (12610857/5000000000) pt312.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (2194619793/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (550365561/625000000) := sin_encl2 _ (275/256) (iadd (2194619793/2500000000) (550365561/625000000) (imul_nn (1758429197/2000000000) (8792182163/10000000000) pt312.2 hd25.1 (by norm_num)) (imul_px (-13666813/10000000000) (13666813/10000000000) pt312.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (236947573/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (1197353623/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (2194619793/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (550365561/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (467973411/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (478941849/5000000000) := imul_nn (467973411/5000000000) (478941849/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (866878439/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (352234253/2000000000) := imul_nn (866878439/5000000000) (352234253/2000000000) hp25 hs25 (by norm_num)
  have hS25 : (349530793/1000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (1030508443/2500000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (92394177/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (677810341/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26r : (373576607145972792957/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (747241182898895059969/16384000000000000000) := imul_nn (373576607145972792957/8192000000000000000) (747241182898895059969/16384000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1699019/1048576) (1704757/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (831/512) (2869/1048576) (by norm_num) hx26
  have hc26r : (-549591341/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-494942233/10000000000) := cos_encl2 _ (831/512) (isub (-549591341/10000000000) (-494942233/10000000000) (imul_py (-104453553/2000000000) (-522265809/10000000000) pt313.1 hd26.1 (by norm_num)) (imul_px (-3415447/1250000000) (3415447/1250000000) pt313.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9984886153/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (249694537/250000000) := sin_encl2 _ (831/512) (iadd (9984886153/10000000000) (249694537/250000000) (imul_nn (4993157563/5000000000) (9986352507/10000000000) pt313.2 hd26.1 (by norm_num)) (imul_nx (-1428973/10000000000) (1428973/10000000000) pt313.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-549591341/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-494942233/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9984886153/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (249694537/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-26945951/2500000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-19167709/2000000000) := imul_px (-26945951/2500000000) (-19167709/2000000000) hp26 hc26 (by norm_num)
  have hi26 : (1933431631/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (489691609/2500000000) := imul_nn (1933431631/10000000000) (489691609/2500000000) hp26 hs26 (by norm_num)
  have hS26 : (1693762063/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4026195227/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (126614113/625000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2636576777/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27r : (47237993861601751603/1024000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (755896889381433265921/16384000000000000000) := imul_nn (47237993861601751603/1024000000000000000) (755896889381433265921/16384000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2252919/1048576) (2258825/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (2203/1024) (2953/1048576) (by norm_num) hx27
  have hc27r : (-2754280581/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-546144411/1000000000) := cos_encl2 _ (2203/1024) (isub (-2754280581/5000000000) (-546144411/1000000000) (imul_py (-685626689/1250000000) (-68562397/125000000) pt314.1 hd27.1 (by norm_num)) (imul_px (-470953/200000000) (470953/200000000) pt314.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (2086504157/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8376943581/10000000000) := sin_encl2 _ (2203/1024) (iadd (2086504157/2500000000) (8376943581/10000000000) (imul_nn (334458541/400000000) (2090374171/2500000000) pt314.2 hd27.1 (by norm_num)) (imul_nx (-15446897/10000000000) (15446897/10000000000) pt314.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-2754280581/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-546144411/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (2086504157/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (8376943581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-1060123837/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1037609587/10000000000) := imul_px (-1060123837/10000000000) (-1037609587/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (99102759/625000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (40303617/250000000) := imul_nn (99102759/625000000) (40303617/250000000) hp27 hs27 (by norm_num)
  have hS27 : (2327400289/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (74714641/250000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (28214609/78125000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4248721457/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28r : (191036950670545298269/4096000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (95529721525547409537/2048000000000000000) := imul_nn (191036950670545298269/4096000000000000000) (95529721525547409537/2048000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (1393153/524288) (1396223/524288) hx28r (by norm_num)
  have hd28 := dtrig _ (681/256) (1535/524288) (by norm_num) hx28
  have hc28r : (-1775372847/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-884971191/1000000000) := cos_encl2 _ (681/256) (isub (-1775372847/2000000000) (-884971191/1000000000) (imul_py (-8863307067/10000000000) (-4431634539/5000000000) pt315.1 hd28.1 (by norm_num)) (imul_px (-847323/625000000) (847323/625000000) pt315.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (575569769/1250000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (465647763/1000000000) := sin_encl2 _ (681/256) (iadd (575569769/1250000000) (465647763/1000000000) (imul_nn (4630507967/10000000000) (926105563/2000000000) pt315.2 hd28.1 (by norm_num)) (imul_nx (-5189963/2000000000) (5189963/2000000000) pt315.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-1775372847/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-884971191/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (575569769/1250000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (465647763/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-83878541/500000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-825404487/5000000000) := imul_px (-83878541/500000000) (-825404487/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (214731451/2500000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (879992167/10000000000) := imul_nn (214731451/2500000000) (879992167/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (649829469/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (668888333/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (1117598939/2500000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (641089203/1250000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3115453/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29r : (48262188395246328251/1024000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (6178287450494195751/131072000000000000) := imul_nn (48262188395246328251/1024000000000000000) (6178287450494195751/131072000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (412671/131072) (413441/131072) hx29r (by norm_num)
  have hd29 := dtrig _ (3227/1024) (385/131072) (by norm_num) hx29
  have hc29r : (-4999904701/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9999192053/10000000000) := cos_encl2 _ (3227/1024) (isub (-4999904701/5000000000) (-9999192053/10000000000) (imul_py (-9999522297/10000000000) (-4999739579/5000000000) pt316.1 hd29.1 (by norm_num)) (imul_nx (-57421/2000000000) (57421/2000000000) pt316.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (-127115549/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-34185797/5000000000) := sin_encl2 _ (3227/1024) (iadd (-127115549/10000000000) (-34185797/5000000000) (imul_py (-97743783/10000000000) (-38181/3906250) pt316.2 hd29.1 (by norm_num)) (imul_nx (-14685883/5000000000) (14685883/5000000000) pt316.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-4999904701/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9999192053/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (-127115549/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-34185797/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-1856919301/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1832538591/10000000000) := imul_px (-1856919301/10000000000) (-1832538591/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-11802391/5000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1253037/1000000000) := imul_px (-11802391/5000000000) (-1253037/1000000000) hp29 hs29 (by norm_num)
  have hS29 : (-150886229/1250000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-19790477/400000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (2223395487/5000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (2558091627/5000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (3063089/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30r : (389984692978655885149/8192000000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (780061218287040459893/16384000000000000000) := imul_nn (389984692978655885149/8192000000000000000) (780061218287040459893/16384000000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (3799077/1048576) (3805147/1048576) hx30r (by norm_num)
  have hd30 := dtrig _ (3713/1024) (3035/1048576) (by norm_num) hx30
  have hc30r : (-1772619649/2000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4418052423/5000000000) := cos_encl2 _ (3713/1024) (isub (-1772619649/2000000000) (-4418052423/5000000000) (imul_py (-8849620081/10000000000) (-884958301/1000000000) pt317.1 hd30.1 (by norm_num)) (imul_nx (-3369541/2500000000) (3369541/2500000000) pt317.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-2341123331/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-926199689/2000000000) := sin_encl2 _ (3713/1024) (iadd (-2341123331/5000000000) (-926199689/2000000000) (imul_py (-4656632307/10000000000) (-2910383/6250000) pt317.2 hd30.1 (by norm_num)) (imul_nx (-5122871/2000000000) (5122871/2000000000) pt317.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-1772619649/2000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-4418052423/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-2341123331/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-926199689/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-10113589/62500000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1591951499/10000000000) := imul_px (-10113589/62500000) (-1591951499/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-106857257/1250000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-834341041/10000000000) := imul_px (-106857257/1250000000) (-834341041/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-353158009/1250000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-130419589/625000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (1795966459/5000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (4281842213/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (3013279/16777216) := rpow_mid 31 (by norm_num) rp287 rp288 h1 h2
  have hx31r : (393744406853362741539/8192000000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (24611922855052206961/512000000000000000) := imul_nn (393744406853362741539/8192000000000000000) (24611922855052206961/512000000000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (4280337/1048576) (4286447/1048576) hx31r (by norm_num)
  have hd31 := dtrig _ (4183/1024) (3055/1048576) (by norm_num) hx31
  have hc31r : (-1178846349/2000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5847035329/10000000000) := cos_encl2 _ (4183/1024) (isub (-1178846349/2000000000) (-5847035329/10000000000) (imul_py (-1467661499/2500000000) (-2935310539/5000000000) pt318.1 hd31.1 (by norm_num)) (imul_nx (-23585749/10000000000) (23585749/10000000000) pt318.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-8112504873/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8078262551/10000000000) := sin_encl2 _ (4183/1024) (iadd (-8112504873/10000000000) (-8078262551/10000000000) (imul_py (-2023850223/2500000000) (-2023841633/2500000000) pt318.2 hd31.1 (by norm_num)) (imul_nx (-17103981/10000000000) (17103981/10000000000) pt318.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-1178846349/2000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-5847035329/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-8112504873/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-8078262551/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-211727199/2000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-129520603/1250000000) := imul_px (-211727199/2000000000) (-129520603/1250000000) hp31 hc31 (by norm_num)
  have hi31 : (-1457049881/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-715782531/5000000000) := imul_px (-1457049881/10000000000) (-715782531/5000000000) hp31 hs31 (by norm_num)
  have hS31 : (-3883900067/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-390359781/1250000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (2134883037/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (2850277151/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have e1 := imul_nx (77462019/500000000) (970975017/5000000000) hM hS31 (by norm_num)
  have e2 := imul_nn (373516577/125000000) (19949591501/5000000000) hT hI31 (by norm_num)
  have e3 := icmul (-6563543169/2000000000) (-4015138693/1250000000) (((31:ℕ)):ℝ) (by positivity) hr31 (by norm_num)
  have hPR : (-277429861/2000000000) ≤ PRe 31 σ t ∧ PRe 31 σ t ≤ (2430005873/2500000000) := iadd (-277429861/2000000000) (2430005873/2500000000) (iadd (1571528327/500000000) (10460283259/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-13592050117/2500000000) (-21855001391/5000000000) hT hS31 (by norm_num)
  have f2 := imul_py (-89071161/625000000) (-1059102131/10000000000) hM hI31 (by norm_num)
  have f3 := icmul (-45168546311/10000000000) (-22189258461/5000000000) (((31:ℕ)):ℝ) (by positivity) hi31 (by norm_num)
  have hPI : (-1786116283/2000000000) ≤ PIm 31 σ t ∧ PIm 31 σ t ≤ (576736421/2000000000) := isub (-1786116283/2000000000) (576736421/2000000000) (isub (-53309098337/10000000000) (-21142432103/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (129/256) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (514034893/10000000000) (264658999/5000000000) hM hr31 (by norm_num)
  have u2 := imul_px (-2039629719/1000000000) (-10018596287/5000000000) hT hi31 (by norm_num)
  have hY := iadd (-19882262297/10000000000) (-1219242161/625000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1852394919/1250000000) (-14502892441/10000000000) hT hr31 (by norm_num)
  have v2 := imul_nx (710190479/10000000000) (728524941/10000000000) hM hi31 (by norm_num)
  have hYI := isub (-15547684293/10000000000) (-380327073/250000000) v1 v2 (by norm_num)
  have hm := imul_py (-129/512) (-127/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1962058132627/10000000000) (-245194715727/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (546810627/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (203249711573/10000000000) (207710536349/10000000000) hw hr31 (by norm_num)
  have g2 := imul_px (-19918259/1250000000) (0) hwi hi31 (by norm_num)
  have hZ := iadd (203090365501/10000000000) (207710536349/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-115774683/10000000000) (0) hwi hr31 (by norm_num)
  have g4 := imul_nx (280809750737/10000000000) (142940828433/5000000000) hw hi31 (by norm_num)
  have hZI := isub (-285997431549/10000000000) (-280809750737/10000000000) g3 g4 (by norm_num)
  have hPR2 : (356509193/400000000) ≤ PRe2 31 σ t ∧ PRe2 31 σ t ≤ (10109758149/5000000000) := PRe2_encl 31 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-418570051/2000000000) ≤ PIm2 31 σ t ∧ PIm2 31 σ t ≤ (9902659331/10000000000) := PIm2_encl 31 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (356509193/400000000)^2 ≤ PRe2 31 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 31 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 31 σ t (1/2) (129/256) (229349/16384) (3013279/16777216) (356509193/400000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp31.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (229349/16384) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (229349/16384) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (79486306357014650943/8192000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (79486306357014650943/8192000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3585849/1048576) (3587271/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (7005/2048) (711/1048576) (by norm_num) hx2
  have hc2r : (-9615681719/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9611947193/10000000000) := cos_encl2 _ (7005/2048) (isub (-9615681719/10000000000) (-9611947193/10000000000) (imul_py (-4806907781/5000000000) (-192276267/200000000) pt319.1 hd2.1 (by norm_num)) (imul_nx (-1866157/10000000000) (1866157/10000000000) pt319.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-275870887/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-27456707/100000000) := sin_encl2 _ (7005/2048) (iadd (-275870887/1000000000) (-27456707/100000000) (imul_py (-1376095051/5000000000) (-688047367/2500000000) pt319.2 hd2.1 (by norm_num)) (imul_nx (-407423/625000000) (407423/625000000) pt319.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9615681719/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9611947193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-275870887/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-27456707/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6799315353/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1694573439/2500000000) := imul_px (-6799315353/10000000000) (-1694573439/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-195070221/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-968116147/5000000000) := imul_px (-195070221/1000000000) (-968116147/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3200684647/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (805426561/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-195070221/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-968116147/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (125982814896764303561/8192000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (125982814896764303561/8192000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (737251/262144) (737821/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2881/1024) (285/262144) (by norm_num) hx3
  have hc3r : (-9470014897/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9463002147/10000000000) := cos_encl2 _ (2881/1024) (isub (-9470014897/10000000000) (-9463002147/10000000000) (imul_py (-236662783/250000000) (-2366626431/2500000000) pt320.1 hd3.1 (by norm_num)) (imul_px (-3503577/10000000000) (3503577/10000000000) pt320.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1606154089/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1616446927/5000000000) := sin_encl2 _ (2881/1024) (iadd (1606154089/5000000000) (1616446927/5000000000) (imul_nn (3222600063/10000000000) (3222601969/10000000000) pt320.2 hd3.1 (by norm_num)) (imul_nx (-2058377/2000000000) (2058377/2000000000) pt320.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9470014897/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9463002147/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1606154089/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1616446927/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2733758623/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5440069277/10000000000) := imul_px (-2733758623/5000000000) (-5440069277/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (923342231/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (933256341/5000000000) := imul_nn (923342231/5000000000) (933256341/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2266832599/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-2218363033/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-26004437/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-17429903/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (158972612714135949171/8192000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (158972612714135949171/8192000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (145825/262144) (146527/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (571/1024) (351/262144) (by norm_num) hx4
  have hc4r : (264940353/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (849226953/1000000000) := cos_encl2 _ (571/1024) (isub (264940353/312500000) (849226953/1000000000) (imul_nn (8485176609/10000000000) (8485184217/10000000000) pt321.1 hd4.1 (by norm_num)) (imul_px (-7085313/10000000000) (7085313/10000000000) pt321.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5280292361/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (530301973/1000000000) := sin_encl2 _ (571/1024) (iadd (5280292361/10000000000) (530301973/1000000000) (imul_nn (5291653673/10000000000) (2645829209/5000000000) pt321.2 hd4.1 (by norm_num)) (imul_px (-355041/312500000) (355041/312500000) pt321.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (264940353/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (849226953/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5280292361/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (530301973/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4216151003/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2123067889/5000000000) := imul_nn (4216151003/10000000000) (2123067889/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (105035481/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1325755249/5000000000) := imul_nn (105035481/400000000) (1325755249/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (487329601/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (405554549/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2521869277/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1290895443/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (369122975778634418283/16384000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (369122975778634418283/16384000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (482309/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7539/2048) (187/131072) (by norm_num) hx5
  have hc5r : (-8586679547/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2143002817/2500000000) := cos_encl2 _ (7539/2048) (isub (-8586679547/10000000000) (-2143002817/2500000000) (imul_py (-4289674887/5000000000) (-8579341041/10000000000) pt322.1 hd5.1 (by norm_num)) (imul_nx (-7329773/10000000000) (7329773/10000000000) pt322.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2574911487/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2562668741/5000000000) := sin_encl2 _ (7539/2048) (iadd (-2574911487/5000000000) (-2562668741/5000000000) (imul_py (-5137582843/10000000000) (-5137577613/10000000000) pt322.2 hd5.1 (by norm_num)) (imul_nx (-12240131/10000000000) (12240131/10000000000) pt322.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8586679547/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2143002817/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2574911487/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2562668741/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-960020331/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3809493371/10000000000) := imul_px (-960020331/2500000000) (-3809493371/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1151535871/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-569438681/2500000000) := imul_px (-1151535871/5000000000) (-569438681/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-47269073/250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-890860313/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (43759507/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (152018081/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (410938242507770974229/16384000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (410938242507770974229/16384000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1633607/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (6383/1024) (441/262144) (by norm_num) hx6
  have hc6r : (4993378777/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497111527/2500000000) := cos_encl2 _ (6383/1024) (isub (4993378777/5000000000) (2497111527/2500000000) (imul_nn (2496898691/2500000000) (4993804449/5000000000) pt323.1 hd6.1 (by norm_num)) (imul_nx (-83721/1000000000) (83721/1000000000) pt323.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-128616253/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240430183/5000000000) := sin_encl2 _ (6383/1024) (iadd (-128616253/2500000000) (-240430183/5000000000) (imul_py (-248831521/5000000000) (-3887987/78125000) pt323.2 hd6.1 (by norm_num)) (imul_px (-1680197/1000000000) (1680197/1000000000) pt323.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4993378777/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2497111527/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-128616253/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-240430183/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (506079879/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1019441847/2500000000) := imul_nn (506079879/1250000000) (1019441847/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-210029531/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-97470577/5000000000) := imul_px (-210029531/10000000000) (-97470577/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (134867257/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1148023381/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2192001/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (3409219/312500000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (446292546775472769271/16384000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (446292546775472769271/16384000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1104565/524288) (1106251/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2159/1024) (843/524288) (by norm_num) hx7
  have hc7r : (-5134589089/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-638370099/1250000000) := cos_encl2 _ (2159/1024) (isub (-5134589089/10000000000) (-638370099/1250000000) (imul_py (-5120778251/10000000000) (-512077163/1000000000) pt324.1 hd7.1 (by norm_num)) (imul_px (-6905419/5000000000) (6905419/5000000000) pt324.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8581145777/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (859762423/1000000000) := sin_encl2 _ (2159/1024) (iadd (8581145777/10000000000) (859762423/1000000000) (imul_nn (8589379451/10000000000) (2147347639/2500000000) pt324.2 hd7.1 (by norm_num)) (imul_nx (-4116837/5000000000) (4116837/5000000000) pt324.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5134589089/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-638370099/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8581145777/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (859762423/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1940692993/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-95781617/500000000) := imul_px (-1940692993/10000000000) (-95781617/500000000) hp7 hc7 (by norm_num)
  have hi7 : (3218806847/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (162479887/500000000) := imul_nn (3218806847/10000000000) (162479887/500000000) hp7 hs7 (by norm_num)
  have hS7 : (217183119/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (190207211/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3227574851/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (839673187/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (476917838142514265449/16384000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (476917838142514265449/16384000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (260547/65536) (260797/65536) hx8r (by norm_num)
  have hd8 := dtrig _ (4073/1024) (125/65536) (by norm_num) hx8
  have hc8r : (-1343781869/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-669059471/1000000000) := cos_encl2 _ (4073/1024) (isub (-1343781869/2000000000) (-669059471/1000000000) (imul_py (-3352379063/5000000000) (-6704745929/10000000000) pt325.1 hd8.1 (by norm_num)) (imul_nx (-14151219/10000000000) (14151219/10000000000) pt325.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3716051097/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7406512073/10000000000) := sin_encl2 _ (4073/1024) (iadd (-3716051097/5000000000) (-7406512073/10000000000) (imul_py (-3709656941/5000000000) (-1483860077/2000000000) pt325.2 hd8.1 (by norm_num)) (imul_nx (-1598539/1250000000) (1598539/1250000000) pt325.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1343781869/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-669059471/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3716051097/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7406512073/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2375494141/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-469269009/2000000000) := imul_px (-2375494141/10000000000) (-469269009/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2627645993/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1298706143/5000000000) := imul_px (-2627645993/10000000000) (-1298706143/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1079155511/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1965930623/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (299964429/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (380640231/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (125982814896817512529/4096000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (125982814896817512529/4096000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2948869/524288) (2950907/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11523/2048) (1019/524288) (by norm_num) hx9
  have hc9r : (3954053089/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7931853237/10000000000) := cos_encl2 _ (11523/2048) (isub (3954053089/5000000000) (7931853237/10000000000) (imul_nn (7919972227/10000000000) (1979996797/2500000000) pt326.1 hd9.1 (by norm_num)) (imul_nx (-11866049/10000000000) (11866049/10000000000) pt326.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3060310353/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6089822783/10000000000) := sin_encl2 _ (11523/2048) (iadd (-3060310353/5000000000) (-6089822783/10000000000) (imul_py (-6105227511/10000000000) (-3052607989/5000000000) pt326.2 hd9.1 (by norm_num)) (imul_px (-3078639/2000000000) (3078639/2000000000) pt326.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3954053089/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7931853237/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3060310353/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6089822783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2613506119/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (132197617/500000000) := imul_nn (2613506119/10000000000) (132197617/500000000) hp9 hc9 (by norm_num)
  have hi9 : (-16321663/80000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-503147933/2500000000) := imul_px (-16321663/80000000) (-503147933/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (455195097/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (678021717/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1440279017/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-125131127/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (52809558849287678539/1638400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (52809558849287678539/1638400000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (856107/1048576) (860117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (419/512) (2005/1048576) (by norm_num) hx10
  have hc10r : (6820226809/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (856019649/1250000000) := cos_encl2 _ (419/512) (isub (6820226809/10000000000) (856019649/1250000000) (imul_nn (6834185753/10000000000) (854274781/1250000000) pt327.1 hd10.1 (by norm_num)) (imul_px (-436217/312500000) (436217/312500000) pt327.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7287174637/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3656661779/5000000000) := sin_encl2 _ (419/512) (iadd (7287174637/10000000000) (3656661779/5000000000) (imul_nn (912530303/1250000000) (7300255771/10000000000) pt327.2 hd10.1 (by norm_num)) (imul_px (-13067787/10000000000) (13067787/10000000000) pt327.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6820226809/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (856019649/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7287174637/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3656661779/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2137432457/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2165578457/10000000000) := imul_nn (2137432457/10000000000) (2165578457/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (2283772083/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1156338523/5000000000) := imul_nn (2283772083/10000000000) (1156338523/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1296313777/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1421800087/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (421746533/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (66335361/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (274977441460409345233/8192000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (274977441460409345233/8192000000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1127561/524288) (1129847/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4409/2048) (1143/524288) (by norm_num) hx11
  have hc11r : (-1378866817/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1095806297/2000000000) := cos_encl2 _ (4409/2048) (isub (-1378866817/2500000000) (-1095806297/2000000000) (imul_py (-5497255909/10000000000) (-1374310711/2500000000) pt328.1 hd11.1 (by norm_num)) (imul_px (-18211359/10000000000) (18211359/10000000000) pt328.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (834144861/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8365437593/10000000000) := sin_encl2 _ (4409/2048) (iadd (834144861/1000000000) (8365437593/10000000000) (imul_nn (334137327/400000000) (2088363257/2500000000) pt328.2 hd11.1 (by norm_num)) (imul_nx (-2396913/2000000000) (2396913/2000000000) pt328.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1378866817/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1095806297/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (834144861/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8365437593/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-13303813/80000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1636587873/10000000000) := imul_px (-13303813/80000000) (-1636587873/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (15572453/62500000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2522275357/10000000000) := imul_nn (15572453/62500000) (2522275357/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (929650929/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1207012301/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1667542773/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3583641133/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (569910855222013111987/16384000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (569910855222013111987/16384000000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3532063/1048576) (3536609/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6903/2048) (2273/1048576) (by norm_num) hx12
  have hc12r : (-24359577/25000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9733965847/10000000000) := cos_encl2 _ (6903/2048) (isub (-24359577/25000000) (-9733965847/10000000000) (imul_py (-1947781953/2000000000) (-4869443441/5000000000) pt329.1 hd12.1 (by norm_num)) (imul_nx (-984207/2000000000) (984207/2000000000) pt329.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-572818323/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2249045853/10000000000) := sin_encl2 _ (6903/2048) (iadd (-572818323/2500000000) (-2249045853/10000000000) (imul_py (-7094257/31250000) (-454031381/2000000000) pt329.2 hd12.1 (by norm_num)) (imul_nx (-5277763/2500000000) (5277763/2500000000) pt329.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-24359577/25000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9733965847/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-572818323/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2249045853/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-17580021/62500000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2782809101/10000000000) := imul_px (-17580021/62500000) (-2782809101/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-82679253/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-642971771/10000000000) := imul_px (-82679253/1250000000) (-642971771/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1883152431/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-984873/6250000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1336825761/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1470334681/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (588268570184230920051/16384000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (588268570184230920051/16384000000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4707111/1048576) (4711641/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4599/1024) (2265/1048576) (by norm_num) hx13
  have hc13r : (-34607277/156250000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1086355781/5000000000) := cos_encl2 _ (4599/1024) (isub (-34607277/156250000) (-1086355781/5000000000) (imul_py (-438758241/2000000000) (-438757217/2000000000) pt330.1 hd13.1 (by norm_num)) (imul_nx (-21074523/10000000000) (21074523/10000000000) pt330.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-610070977/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9751635373/10000000000) := sin_encl2 _ (4599/1024) (iadd (-610070977/625000000) (-9751635373/10000000000) (imul_py (-2439099221/2500000000) (-9756374121/10000000000) pt330.2 hd13.1 (by norm_num)) (imul_nx (-1184687/2500000000) (1184687/2500000000) pt330.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-34607277/156250000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1086355781/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-610070977/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9751635373/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-614293557/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-596593893/10000000000) := imul_px (-614293557/10000000000) (-596593893/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1353626689/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2677652301/10000000000) := imul_px (-1353626689/5000000000) (-2677652301/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-624361497/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2172390693/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-525029/156250000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (263017061/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (7565814493621433471/204800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (7565814493621433471/204800000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5794979/1048576) (5799773/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11323/2048) (2397/1048576) (by norm_num) hx14
  have hc14r : (7271311261/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3651320179/5000000000) := cos_encl2 _ (11323/2048) (isub (7271311261/10000000000) (3651320179/5000000000) (imul_nn (7286966289/10000000000) (728698533/1000000000) pt331.1 hd14.1 (by norm_num)) (imul_nx (-3913757/2500000000) (3913757/2500000000) pt331.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1716250969/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1366334101/2000000000) := sin_encl2 _ (11323/2048) (iadd (-1716250969/2500000000) (-1366334101/2000000000) (imul_py (-3424173069/5000000000) (-6848328243/10000000000) pt331.2 hd14.1 (by norm_num)) (imul_px (-8328869/5000000000) (8328869/5000000000) pt331.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7271311261/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3651320179/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1716250969/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1366334101/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (384681609/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1951713783/10000000000) := imul_nn (384681609/2000000000) (1951713783/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1834750451/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-112944639/625000000) := imul_px (-1834750451/10000000000) (-112944639/625000000) hp14 hs14 (by norm_num)
  have hS14 : (-574037943/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-22067691/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1868352307/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1544097163/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (621088605572375402579/16384000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (621088605572375402579/16384000000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (109641/524288) (112055/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (433/2048) (1207/524288) (by norm_num) hx15
  have hc15r : (2443117479/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (391286329/400000000) := cos_encl2 _ (433/2048) (isub (2443117479/2500000000) (391286329/400000000) (imul_nn (1955460223/2000000000) (4888663513/5000000000) pt332.1 hd15.1 (by norm_num)) (imul_px (-4831199/10000000000) (4831199/10000000000) pt332.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1038013413/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (84842021/400000000) := sin_encl2 _ (433/2048) (iadd (1038013413/5000000000) (84842021/400000000) (imul_nn (1049267947/5000000000) (2098541457/10000000000) pt332.2 hd15.1 (by norm_num)) (imul_px (-5627267/2500000000) (5627267/2500000000) pt332.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2443117479/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (391286329/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1038013413/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (84842021/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2496688587/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (101029753/400000000) := imul_nn (2496688587/10000000000) (101029753/400000000) hp15 hc15 (by norm_num)
  have hi15 : (530387151/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (273826601/5000000000) := imul_nn (530387151/10000000000) (273826601/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (480662661/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (461013383/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-334491289/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-996443961/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (317945225428378086929/8192000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (317945225428378086929/8192000000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1166387/1048576) (1171405/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2283/2048) (2509/1048576) (by norm_num) hx16
  have hc16r : (4382559683/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2212768401/5000000000) := cos_encl2 _ (2283/2048) (isub (4382559683/10000000000) (2212768401/5000000000) (imul_nn (2202020969/5000000000) (4404054547/10000000000) pt333.1 hd16.1 (by norm_num)) (imul_px (-4296451/2000000000) (4296451/2000000000) pt333.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8967426363/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2247131959/2500000000) := sin_encl2 _ (2283/2048) (iadd (8967426363/10000000000) (2247131959/2500000000) (imul_nn (1122245531/1250000000) (8977989951/10000000000) pt333.2 hd16.1 (by norm_num)) (imul_px (-2107577/2000000000) (2107577/2000000000) pt333.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4382559683/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2212768401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8967426363/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2247131959/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (135479647/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1106384729/10000000000) := imul_nn (135479647/1250000000) (1106384729/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (443541253/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2247133031/10000000000) := imul_nn (443541253/2000000000) (2247133031/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (150324391/500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (852862911/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (879741109/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (125068907/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (162448661811433373831/4096000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (19832493408399777/500000000000000) := imul_nn (162448661811433373831/4096000000000000000) (19832493408399777/500000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1028063/524288) (1030689/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (4021/2048) (1313/524288) (by norm_num) hx17
  have hc17r : (-48111203/125000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3802607677/10000000000) := cos_encl2 _ (4021/2048) (isub (-48111203/125000000) (-3802607677/10000000000) (imul_py (-1912878979/5000000000) (-3825745959/10000000000) pt334.1 hd17.1 (by norm_num)) (imul_px (-11569141/5000000000) (11569141/5000000000) pt334.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (922963109/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9248822131/10000000000) := sin_encl2 _ (4021/2048) (iadd (922963109/1000000000) (9248822131/10000000000) (imul_nn (9239212123/10000000000) (4619620549/5000000000) pt334.2 hd17.1 (by norm_num)) (imul_nx (-9581033/10000000000) (9581033/10000000000) pt334.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-48111203/125000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3802607677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (922963109/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9248822131/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-933495013/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-912116589/10000000000) := imul_px (-933495013/10000000000) (-912116589/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (221387541/1000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2243170197/10000000000) := imul_nn (221387541/1000000000) (2243170197/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2072992807/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (499867011/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (3093616519/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3493859267/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (82862984037688966147/2048000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1011630115263971/25000000000000) := imul_nn (82862984037688966147/2048000000000000000) (1011630115263971/25000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2895373/1048576) (2900467/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1415/512) (2547/1048576) (by norm_num) hx18
  have hc18r : (-1162912663/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4642674173/5000000000) := cos_encl2 _ (1415/512) (isub (-1162912663/1250000000) (-4642674173/5000000000) (imul_py (-1858867707/2000000000) (-1858862223/2000000000) pt335.1 hd18.1 (by norm_num)) (imul_px (-8962769/10000000000) (8962769/10000000000) pt335.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1833650391/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (148498549/400000000) := sin_encl2 _ (1415/512) (iadd (1833650391/5000000000) (148498549/400000000) (imul_nn (368987681/1000000000) (3689887697/10000000000) pt335.2 hd18.1 (by norm_num)) (imul_nx (-5644007/2500000000) (5644007/2500000000) pt335.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1162912663/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4642674173/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1833650391/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (148498549/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-2192810403/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2164005119/10000000000) := imul_px (-2192810403/10000000000) (-2164005119/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (427343023/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (875036593/10000000000) := imul_nn (427343023/5000000000) (875036593/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-29954399/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (20958121/625000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (789660513/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (218444793/500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (675304135432628030151/16384000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2576384106771419/62500000000000) := imul_nn (675304135432628030151/16384000000000000000) (2576384106771419/62500000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3688863/1048576) (3694177/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (3605/1024) (2657/1048576) (by norm_num) hx19
  have hc19r : (-9300038057/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9281261693/10000000000) := cos_encl2 _ (3605/1024) (isub (-9300038057/10000000000) (-9281261693/10000000000) (imul_py (-9290664789/10000000000) (-9290634961/10000000000) pt336.1 hd19.1 (by norm_num)) (imul_nx (-2343317/2500000000) (2343317/2500000000) pt336.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-232666857/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3675574367/10000000000) := sin_encl2 _ (3605/1024) (iadd (-232666857/625000000) (-3675574367/10000000000) (imul_py (-1849563989/5000000000) (-3699116101/10000000000) pt336.2 hd19.1 (by norm_num)) (imul_nx (-11770867/5000000000) (11770867/5000000000) pt336.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9300038057/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9281261693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-232666857/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3675574367/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2133576541/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2104916249/10000000000) := imul_px (-2133576541/10000000000) (-2104916249/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-854039599/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-833590999/10000000000) := imul_px (-854039599/10000000000) (-833590999/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-2253394137/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1769586313/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1547131483/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3535304861/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (687068201207118235101/16384000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (20970125914884209/500000000000000) := imul_nn (687068201207118235101/16384000000000000000) (20970125914884209/500000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (555247/131072) (555921/131072) hx20r (by norm_num)
  have hd20 := dtrig _ (8681/2048) (337/131072) (by norm_num) hx20
  have hc20r : (-91679677/200000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4538207033/10000000000) := cos_encl2 _ (8681/2048) (isub (-91679677/200000000) (-4538207033/10000000000) (imul_py (-228055149/500000000) (-4561087903/10000000000) pt337.1 hd20.1 (by norm_num)) (imul_nx (-2288087/1000000000) (2288087/1000000000) pt337.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-891095961/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4443738017/5000000000) := sin_encl2 _ (8681/2048) (iadd (-891095961/1000000000) (-4443738017/5000000000) (imul_py (-889923253/1000000000) (-4449601557/5000000000) pt337.2 hd20.1 (by norm_num)) (imul_nx (-293177/250000000) (293177/250000000) pt337.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-91679677/200000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4538207033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-891095961/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4443738017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1025010621/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1002967629/10000000000) := imul_px (-1025010621/10000000000) (-1002967629/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1945852/9765625) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-24552237/125000000) := imul_px (-1945852/9765625) (-24552237/125000000) hp20 hs20 (by norm_num)
  have hS20 : (-1639202379/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1386276971/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (550855259/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1571125901/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (698258176569213294869/16384000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (133197856650439/3125000000000) := imul_nn (698258176569213294869/16384000000000000000) (133197856650439/3125000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5158135/1048576) (5163785/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (315/64) (2825/1048576) (by norm_num) hx21
  have hc21r : (2053211981/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (131620259/625000000) := cos_encl2 _ (315/64) (isub (2053211981/10000000000) (131620259/625000000) (imul_nn (4061649/19531250) (2079571837/10000000000) pt338.1 hd21.1 (by norm_num)) (imul_nx (-26352307/10000000000) (26352307/10000000000) pt338.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-611686371/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4887870581/5000000000) := sin_encl2 _ (315/64) (iadd (-611686371/625000000) (-4887870581/5000000000) (imul_py (-9781379299/10000000000) (-9781343799/10000000000) pt338.2 hd21.1 (by norm_num)) (imul_px (-5602637/10000000000) (5602637/10000000000) pt338.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (2053211981/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (131620259/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-611686371/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4887870581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (88550073/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (91910123/2000000000) := imul_nn (88550073/2000000000) (91910123/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-66740497/312500000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-65875641/312500000) := imul_px (-66740497/312500000) (-65875641/312500000) hp21 hs21 (by norm_num)
  have hS21 : (-2835654393/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2313003327/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-516992693/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-536894611/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (708927495635060140177/16384000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (21637297173514491/500000000000000) := imul_nn (708927495635060140177/16384000000000000000) (21637297173514491/500000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2920293/524288) (2923163/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11413/2048) (1435/524288) (by norm_num) hx22
  have hc22r : (3781463851/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7598655977/10000000000) := cos_encl2 _ (11413/2048) (isub (3781463851/5000000000) (7598655977/10000000000) (imul_nn (7580777641/10000000000) (3790403019/5000000000) pt339.1 hd22.1 (by norm_num)) (imul_nx (-17849939/10000000000) (17849939/10000000000) pt339.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3271178847/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1625208811/2500000000) := sin_encl2 _ (11413/2048) (iadd (-3271178847/5000000000) (-1625208811/2500000000) (imul_py (-1630402171/2500000000) (-3260792127/5000000000) pt339.2 hd22.1 (by norm_num)) (imul_px (-2074901/1000000000) (2074901/1000000000) pt339.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3781463851/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7598655977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3271178847/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1625208811/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (796534357/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (405010011/2500000000) := imul_nn (796534357/5000000000) (405010011/2500000000) hp22 hc22 (by norm_num)
  have hi22 : (-697418167/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-684673823/5000000000) := imul_px (-697418167/5000000000) (-684673823/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1242585679/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-692963283/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-60720543/250000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1906242257/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (359561231464459058947/8192000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (21948459511510329/500000000000000) := imul_nn (359561231464459058947/8192000000000000000) (21948459511510329/500000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6493449/1048576) (6499063/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (793/128) (2807/1048576) (by norm_num) hx23
  have hc23r : (4979515847/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (311367687/312500000) := cos_encl2 _ (793/128) (isub (4979515847/5000000000) (311367687/312500000) (imul_nn (77823289/78125000) (4980708343/5000000000) pt340.1 hd23.1 (by norm_num)) (imul_nx (-1174649/5000000000) (1174649/5000000000) pt340.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-113032999/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-425464071/5000000000) := sin_encl2 _ (793/128) (iadd (-113032999/1250000000) (-425464071/5000000000) (imul_py (-21939941/250000000) (-438797247/5000000000) pt340.2 hd23.1 (by norm_num)) (imul_px (-1666647/625000000) (1666647/625000000) pt340.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4979515847/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (311367687/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-113032999/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-425464071/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (2051321011/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (259698799/1250000000) := imul_nn (2051321011/10000000000) (259698799/1250000000) hp23 hc23 (by norm_num)
  have hi23 : (-188552219/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-43817683/2500000000) := imul_px (-188552219/10000000000) (-43817683/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (202183833/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1384627109/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2617373939/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-2081512989/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (728883467936254332349/16384000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (22246376812441901/500000000000000) := imul_nn (728883467936254332349/16384000000000000000) (22246376812441901/500000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (529697/1048576) (535263/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (65/128) (2783/1048576) (by norm_num) hx24
  have hc24r : (4362583197/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4375504479/5000000000) := cos_encl2 _ (65/128) (isub (4362583197/5000000000) (4375504479/5000000000) (imul_nn (8738072287/10000000000) (1747620613/2000000000) pt341.1 hd24.1 (by norm_num)) (imul_px (-12905893/10000000000) (12905893/10000000000) pt341.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4839460803/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (977172221/2000000000) := sin_encl2 _ (65/128) (iadd (4839460803/10000000000) (977172221/2000000000) (imul_nn (486265239/1000000000) (2431334759/5000000000) pt341.2 hd24.1 (by norm_num)) (imul_px (-23191587/10000000000) (23191587/10000000000) pt341.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4362583197/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4375504479/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4839460803/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (977172221/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1759042563/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (446573333/2500000000) := imul_nn (1759042563/10000000000) (446573333/2500000000) hp24 hc24 (by norm_num)
  have hi24 : (195132497/2000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (997322841/10000000000) := imul_nn (195132497/2000000000) (997322841/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (513555579/2000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3170920441/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-820855727/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-271047537/2500000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (92280743944685037043/2048000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (22532130774083693/500000000000000) := imul_nn (92280743944685037043/2048000000000000000) (22532130774083693/500000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (282127/262144) (283633/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (1105/1024) (753/262144) (by norm_num) hx25
  have hc25r : (2347932163/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4746527353/10000000000) := cos_encl2 _ (1105/1024) (isub (2347932163/5000000000) (4746527353/10000000000) (imul_nn (47211861/100000000) (4721205579/10000000000) pt342.1 hd25.1 (by norm_num)) (imul_px (-12660887/5000000000) (12660887/5000000000) pt342.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8801742043/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2207225357/2500000000) := sin_encl2 _ (1105/1024) (iadd (8801742043/10000000000) (2207225357/2500000000) (imul_nn (8815303551/10000000000) (110191749/125000000) pt342.2 hd25.1 (by norm_num)) (imul_px (-3390377/2500000000) (3390377/2500000000) pt342.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (2347932163/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (4746527353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8801742043/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (2207225357/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (463718539/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (949306263/10000000000) := imul_nn (463718539/5000000000) (949306263/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (869175657/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1379517/7812500) := imul_nn (869175657/5000000000) (1379517/7812500) hp25 hs25 (by norm_num)
  have hS25 : (3495214973/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (257514169/625000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (4831993/500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (170397903/2500000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26r : (747241182898472140413/16384000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (22806675766156667/500000000000000) := imul_nn (747241182898472140413/16384000000000000000) (22806675766156667/500000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1704649/1048576) (1710391/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3335/2048) (2871/1048576) (by norm_num) hx26
  have hc26r : (-603232157/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548560901/10000000000) := cos_encl2 _ (3335/2048) (isub (-603232157/10000000000) (-548560901/10000000000) (imul_py (-575897609/10000000000) (-575895449/10000000000) pt343.1 hd26.1 (by norm_num)) (imul_px (-6833637/2500000000) (6833637/2500000000) pt343.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (1996357819/2000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9984980133/10000000000) := sin_encl2 _ (3335/2048) (iadd (1996357819/2000000000) (9984980133/10000000000) (imul_nn (9983365903/10000000000) (399336133/400000000) pt343.2 hd26.1 (by norm_num)) (imul_nx (-197101/1250000000) (197101/1250000000) pt343.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-603232157/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-548560901/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (1996357819/2000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9984980133/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-2957591/250000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1327763/125000000) := imul_px (-2957591/250000000) (-1327763/125000000) hp26 hc26 (by norm_num)
  have hi26 : (1932831929/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1958217047/10000000000) := imul_nn (1932831929/10000000000) (1958217047/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (3376911333/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (125437677/312500000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (2029471789/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2639808659/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27r : (94487111172626264627/2048000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (23070858062036603/500000000000000) := imul_nn (94487111172626264627/2048000000000000000) (23070858062036603/500000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (1129307/524288) (1132197/524288) hx27r (by norm_num)
  have hd27 := dtrig _ (4417/2048) (1445/524288) (by norm_num) hx27
  have hc27r : (-5552808311/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5506859807/10000000000) := cos_encl2 _ (4417/2048) (isub (-5552808311/10000000000) (-5506859807/10000000000) (imul_py (-5529844561/10000000000) (-5529823557/10000000000) pt344.1 hd27.1 (by norm_num)) (imul_px (-18371/8000000) (18371/8000000) pt344.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8316643139/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2086789151/2500000000) := sin_encl2 _ (4417/2048) (iadd (8316643139/10000000000) (2086789151/2500000000) (imul_nn (520742753/625000000) (1666383139/2000000000) pt344.2 hd27.1 (by norm_num)) (imul_nx (-15240909/10000000000) (15240909/10000000000) pt344.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-5552808311/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-5506859807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8316643139/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (2086789151/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-1068639211/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1046238031/10000000000) := imul_px (-1068639211/10000000000) (-1046238031/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (158006353/1000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (160641217/1000000000) := imul_nn (158006353/1000000000) (160641217/1000000000) hp27 hs27 (by norm_num)
  have hS27 : (1154136061/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (2967767633/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3609535319/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4246220829/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28r : (382118886101977949021/8192000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2915678946404091/62500000000000) := imul_nn (382118886101977949021/8192000000000000000) (2915678946404091/62500000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (2792431/1048576) (2798609/1048576) hx28r (by norm_num)
  have hd28 := dtrig _ (1365/512) (3089/1048576) (by norm_num) hx28
  have hc28r : (-8903774611/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8876760337/10000000000) := cos_encl2 _ (1365/512) (isub (-8903774611/10000000000) (-8876760337/10000000000) (imul_py (-8890286763/10000000000) (-1778049637/2000000000) pt345.1 hd28.1 (by norm_num)) (imul_px (-1685981/1250000000) (1685981/1250000000) pt345.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (227615271/500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (115117627/250000000) := sin_encl2 _ (1365/512) (iadd (227615271/500000000) (115117627/250000000) (imul_nn (1144623829/2500000000) (286157199/625000000) pt345.2 hd28.1 (by norm_num)) (imul_nx (-3273737/1250000000) (3273737/1250000000) pt345.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-8903774611/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-8876760337/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (227615271/500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (115117627/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-841328203/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-827927269/5000000000) := imul_px (-841328203/5000000000) (-827927269/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (212294669/2500000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (217552017/2500000000) := imul_nn (212294669/2500000000) (217552017/2500000000) hp28 hs28 (by norm_num)
  have hS28 : (156403929/2500000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (262382619/2000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (891742799/2000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (5116428897/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3115453/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29r : (96535741413918857659/2048000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (188568566479293/4000000000000) := imul_nn (96535741413918857659/2048000000000000000) (188568566479293/4000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (3307513/1048576) (3313671/1048576) hx29r (by norm_num)
  have hd29 := dtrig _ (3233/1024) (3079/1048576) (by norm_num) hx29
  have hc29r : (-499961849/500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9998275773/10000000000) := cos_encl2 _ (3233/1024) (isub (-499961849/500000000) (-9998275773/10000000000) (imul_py (-999877793/1000000000) (-9998734823/10000000000) pt346.1 hd29.1 (by norm_num)) (imul_nx (-9181/200000000) (9181/200000000) pt346.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (-37138553/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-63486001/5000000000) := sin_encl2 _ (3233/1024) (iadd (-37138553/2000000000) (-63486001/5000000000) (imul_py (-156332721/10000000000) (-78166023/5000000000) pt346.2 hd29.1 (by norm_num)) (imul_nx (-7340011/2500000000) (7340011/2500000000) pt346.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-499961849/500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9998275773/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (-37138553/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-63486001/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-371362601/2000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-366474133/2000000000) := imul_px (-371362601/2000000000) (-366474133/2000000000) hp29 hc29 (by norm_num)
  have hi29 : (-17241153/5000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-23269989/10000000000) := imul_px (-17241153/5000000000) (-23269989/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-1231197289/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-52045757/1000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (4424231689/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (1273289727/2500000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (3063089/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30r : (780061218286616622941/16384000000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (23808381671641399/500000000000000) := imul_nn (780061218286616622941/16384000000000000000) (23808381671641399/500000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (3805131/1048576) (3811381/1048576) hx30r (by norm_num)
  have hd30 := dtrig _ (3719/1024) (3125/1048576) (by norm_num) hx30
  have hc30r : (-883621551/1000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404056023/5000000000) := cos_encl2 _ (3719/1024) (isub (-883621551/1000000000) (-4404056023/5000000000) (imul_py (-1102772921/1250000000) (-2205536047/2500000000) pt347.1 hd30.1 (by norm_num)) (imul_nx (-7016071/5000000000) (7016071/5000000000) pt347.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-4734697473/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18728369/40000000) := sin_encl2 _ (3719/1024) (iadd (-4734697473/10000000000) (-18728369/40000000) (imul_py (-4708405317/10000000000) (-2354192203/5000000000) pt347.2 hd30.1 (by norm_num)) (imul_nx (-6573039/2500000000) (6573039/2500000000) pt347.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-883621551/1000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-4404056023/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-4734697473/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-18728369/40000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-1613266143/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1586908193/10000000000) := imul_px (-1613266143/10000000000) (-1586908193/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-216108557/2500000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-33741853/400000000) := imul_px (-216108557/2500000000) (-33741853/400000000) hp30 hs30 (by norm_num)
  have hS30 : (-355557929/1250000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-2107365763/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (3559797461/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (4249612583/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (3013279/16777216) := rpow_mid 31 (by norm_num) rp287 rp288 h1 h2
  have hx31r : (787581531361246556451/16384000000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (751184700981323/15625000000000) := imul_nn (787581531361246556451/16384000000000000000) (751184700981323/15625000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (4286431/1048576) (4292641/1048576) hx31r (by norm_num)
  have hd31 := dtrig _ (4189/1024) (3105/1048576) (by norm_num) hx31
  have hc31r : (-1461796179/2500000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5799012757/10000000000) := cos_encl2 _ (4189/1024) (isub (-1461796179/2500000000) (-5799012757/10000000000) (imul_py (-2911555751/5000000000) (-5823085971/10000000000) pt348.1 hd31.1 (by norm_num)) (imul_nx (-12036607/5000000000) (12036607/5000000000) pt348.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-8146903203/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8112381243/10000000000) := sin_encl2 _ (4189/1024) (iadd (-8146903203/10000000000) (-8112381243/10000000000) (imul_py (-1625932009/2000000000) (-8129624401/10000000000) pt348.2 hd31.1 (by norm_num)) (imul_nx (-8621579/5000000000) (8621579/5000000000) pt348.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-1461796179/2500000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-5799012757/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-8146903203/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-8112381243/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-1050186093/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-128456831/1250000000) := imul_px (-1050186093/10000000000) (-128456831/1250000000) hp31 hc31 (by norm_num)
  have hi31 : (-182903501/1250000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1437611303/10000000000) := imul_px (-182903501/1250000000) (-1437611303/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-155785981/400000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-3135020411/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (2096569453/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (549219/1953125) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 32 (by norm_num) rp350 rp351 h1 h2
  have hx32r : (794863063570997164871/16384000000000000000) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (24260151319604403/500000000000000) := imul_nn (794863063570997164871/16384000000000000000) (24260151319604403/500000000000000) hT hL32 (by norm_num)
  have hx32 := ared 7 (4752449/1048576) (4758463/1048576) hx32r (by norm_num)
  have hd32 := dtrig _ (1161/256) (3007/1048576) (by norm_num) hx32
  have hc32r : (-1791291079/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-433707071/2500000000) := cos_encl2 _ (1161/256) (isub (-1791291079/10000000000) (-433707071/2500000000) (imul_py (-1763063307/10000000000) (-220382007/1250000000) pt349.1 hd32.1 (by norm_num)) (imul_nx (-7056943/2500000000) (7056943/2500000000) pt349.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32r : (-4924204709/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-614891067/625000000) := sin_encl2 _ (1161/256) (iadd (-4924204709/5000000000) (-614891067/625000000) (imul_py (-9843353483/10000000000) (-9843313007/10000000000) pt349.2 hd32.1 (by norm_num)) (imul_nx (-1011187/2000000000) (1011187/2000000000) pt349.1 hd32.2 (by norm_num)) (by norm_num))
  have hc32 : (-1791291079/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-433707071/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc32r; exact hc32r
  have hs32 : (-4924204709/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-614891067/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs32r; exact hs32r
  have hr32 : (-316658753/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-302553073/10000000000) := imul_px (-316658753/10000000000) (-302553073/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-870485281/5000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1715786479/10000000000) := imul_px (-870485281/5000000000) (-1715786479/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-2105654139/5000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-859393371/2500000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (355598891/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (1096214801/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have e1 := imul_nx (2664623/15625000) (2105654139/10000000000) hM hS32 (by norm_num)
  have e2 := imul_nn (995559693/2000000000) (7673503607/5000000000) hT hI32 (by norm_num)
  have e3 := icmul (-316658753/312500000) (-302553073/312500000) (((32:ℕ)):ℝ) (by positivity) hr32 (by norm_num)
  have hPR : (-3449922911/10000000000) ≤ PRe 32 σ t ∧ PRe 32 σ t ≤ (7770963017/10000000000) := iadd (-3449922911/10000000000) (7770963017/10000000000) (iadd (1336631437/2000000000) (17452661353/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-14739578973/2500000000) (-48120363829/10000000000) hT hS32 (by norm_num)
  have f2 := imul_py (-548107401/10000000000) (-176410387/10000000000) hM hI32 (by norm_num)
  have f3 := icmul (-870485281/156250000) (-1715786479/312500000) (((32:ℕ)):ℝ) (by positivity) hi32 (by norm_num)
  have hPI : (-3876738177/10000000000) ≤ PIm 32 σ t ∧ PIm 32 σ t ≤ (2034700389/2500000000) := isub (-3876738177/10000000000) (2034700389/2500000000) (isub (-11756381101/2000000000) (-11893064107/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (129/256) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (4690459/312500000) (158329377/10000000000) hM hr32 (by norm_num)
  have u2 := imul_px (-6093396967/2500000000) (-24018183177/10000000000) hT hi32 (by norm_num)
  have hY := iadd (-1211174659/500000000) (-119299269/50000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2216611271/5000000000) (-4235244429/10000000000) hT hr32 (by norm_num)
  have v2 := imul_nx (212797737/2500000000) (870485281/10000000000) hM hi32 (by norm_num)
  have hYI := isub (-5303707823/10000000000) (-5086435377/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-129/512) (-127/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-100481/512) (-981009535063/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (7/64) hT h2s (by norm_num)
  have g1 := imul_nx (11872297979/2000000000) (62144898751/10000000000) hw hr32 (by norm_num)
  have g2 := imul_px (-5950583/312500000) (0) hwi hi32 (by norm_num)
  have hZ := iadd (59171071239/10000000000) (62144898751/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-4329319/1250000000) (0) hwi hr32 (by norm_num)
  have g4 := imul_nx (168320289603/5000000000) (170834436563/5000000000) hw hi32 (by norm_num)
  have hZI := isub (-170851753839/5000000000) (-168320289603/5000000000) g3 g4 (by norm_num)
  have hPR2 : (215852383/250000000) ≤ PRe2 32 σ t ∧ PRe2 32 σ t ≤ (20044545281/10000000000) := PRe2_encl 32 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-1111686687/5000000000) ≤ PIm2 32 σ t ∧ PIm2 32 σ t ≤ (9913987293/10000000000) := PIm2_encl 32 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (215852383/250000000)^2 ≤ PRe2 32 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 32 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 32 σ t (1/2) (129/256) (14) (2965823/16777216) (215852383/250000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp32.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (57317/4096) ≤ t) (h4 : t ≤ (229295/16384)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57317/4096) ≤ t ∧ t ≤ (229295/16384) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp88 rp89 h1 h2
  have hx2r : (19864558474050502719/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (15893518276669643203/1638400000000000000) := imul_nn (19864558474050502719/2048000000000000000) (15893518276669643203/1638400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3582255/1048576) (3583697/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3499/1024) (721/1048576) (by norm_num) hx2
  have hc2r : (-4812518043/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2405323553/2500000000) := cos_encl2 _ (3499/1024) (isub (-4812518043/5000000000) (-2405323553/2500000000) (imul_py (-9623166287/10000000000) (-9623164011/10000000000) pt229.1 hd2.1 (by norm_num)) (imul_nx (-1869799/10000000000) (1869799/10000000000) pt229.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-436149/1600000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1356348421/5000000000) := sin_encl2 _ (3499/1024) (iadd (-436149/1600000) (-1356348421/5000000000) (imul_py (-42489287/156250000) (-679828431/2500000000) pt229.2 hd2.1 (by norm_num)) (imul_nx (-3308441/5000000000) (3308441/5000000000) pt229.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4812518043/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2405323553/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-436149/1600000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1356348421/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6787526843/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6766539223/10000000000) := imul_px (-6787526843/10000000000) (-6766539223/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-240289119/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-953903351/5000000000) := imul_px (-240289119/1250000000) (-953903351/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3212473157/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3233460777/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-240289119/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-953903351/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp91 rp92 h1 h2
  have hx3r : (31484580274768320713/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (50381260946071625141/3276800000000000000) := imul_nn (31484580274768320713/2048000000000000000) (50381260946071625141/3276800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2943309/1048576) (2945715/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5751/2048) (1203/1048576) (by norm_num) hx3
  have hc3r : (-4726410717/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4722652131/5000000000) := cos_encl2 _ (5751/2048) (isub (-4726410717/5000000000) (-4722652131/5000000000) (imul_py (-4724532979/5000000000) (-4724529869/5000000000) pt230.1 hd3.1 (by norm_num)) (imul_px (-938869/2500000000) (938869/2500000000) pt230.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (815639493/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (205265087/625000000) := sin_encl2 _ (5751/2048) (iadd (815639493/2500000000) (205265087/625000000) (imul_nn (818349651/2500000000) (81835019/250000000) pt230.2 hd3.1 (by norm_num)) (imul_nx (-1355079/1250000000) (1355079/1250000000) pt230.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4726410717/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4722652131/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (815639493/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (205265087/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-543421943/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1081328671/2000000000) := imul_px (-543421943/1000000000) (-1081328671/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (233442551/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (377607649/2000000000) := imul_nn (233442551/1250000000) (377607649/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2221746273/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1086591289/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-855821/156250000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-19768457/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp94 rp95 h1 h2
  have hx4r : (39729116948127657843/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3178703655331892501/163840000000000000) := imul_nn (39729116948127657843/2048000000000000000) (3178703655331892501/163840000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (576113/1048576) (578959/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (141/256) (1423/1048576) (by norm_num) hx4
  have hc4r : (1702809793/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8528261439/10000000000) := cos_encl2 _ (141/256) (isub (1702809793/2000000000) (8528261439/10000000000) (imul_nn (4260575639/5000000000) (4260579563/5000000000) pt231.1 hd4.1 (by norm_num)) (imul_px (-7102313/10000000000) (7102313/10000000000) pt231.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2610981169/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (209803797/400000000) := sin_encl2 _ (141/256) (iadd (2610981169/5000000000) (209803797/400000000) (imul_nn (5233526221/10000000000) (2616765521/5000000000) pt231.2 hd4.1 (by norm_num)) (imul_px (-11563883/10000000000) (11563883/10000000000) pt231.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1702809793/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8528261439/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2610981169/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (209803797/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4211166843/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (848220627/2000000000) := imul_nn (4211166843/10000000000) (848220627/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (2582855083/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (65209623/250000000) := imul_nn (2582855083/10000000000) (65209623/250000000) hp4 hs4 (by norm_num)
  have hS4 : (198942057/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2067920557/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2528082539/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2588616463/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp97 rp98 h1 h2
  have hx5r : (92248152826931832939/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (7380721322635620641/327680000000000000) := imul_nn (92248152826931832939/4096000000000000000) (7380721322635620641/327680000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (962583/262144) (963305/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7523/2048) (361/262144) (by norm_num) hx5
  have hc5r : (-862620739/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-430611713/500000000) := cos_encl2 _ (7523/2048) (isub (-862620739/1000000000) (-430611713/500000000) (imul_py (-538701557/625000000) (-4309608369/5000000000) pt232.1 hd5.1 (by norm_num)) (imul_nx (-3491239/5000000000) (3491239/5000000000) pt232.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5082270153/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-158078943/312500000) := sin_encl2 _ (7523/2048) (iadd (-5082270153/10000000000) (-158078943/312500000) (imul_py (-5070400569/10000000000) (-63379947/125000000) pt232.2 hd5.1 (by norm_num)) (imul_nx (-741849/625000000) (741849/625000000) pt232.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-862620739/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-430611713/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5082270153/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-158078943/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1916790639/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1901691283/5000000000) := imul_px (-1916790639/5000000000) (-1901691283/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2258616659/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2233974331/10000000000) := imul_px (-2258616659/10000000000) (-2233974331/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-461040177/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1735462009/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (6736647/250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (88660533/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp100 rp101 h1 h2
  have hx6r : (102698277497690894357/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (16433659499874037751/655360000000000000) := imul_nn (102698277497690894357/4096000000000000000) (16433659499874037751/655360000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1631321/262144) (1632167/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (3187/512) (423/262144) (by norm_num) hx6
  have hc6r : (9981891557/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9983793857/10000000000) := cos_encl2 _ (3187/512) (isub (9981891557/10000000000) (9983793857/10000000000) (imul_nn (623927263/625000000) (4991424603/5000000000) pt233.1 hd6.1 (by norm_num)) (imul_nx (-944651/10000000000) (944651/10000000000) pt233.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-75191613/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-11386303/200000000) := sin_encl2 _ (3187/512) (iadd (-75191613/1250000000) (-11386303/200000000) (imul_py (-585424409/10000000000) (-117084729/2000000000) pt233.2 hd6.1 (by norm_num)) (imul_px (-3221699/2000000000) (3221699/2000000000) pt233.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9981891557/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9983793857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-75191613/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-11386303/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (62788161/156250000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1011860131/2500000000) := imul_nn (62788161/156250000) (1011860131/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-30482759/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-229191037/10000000000) := imul_px (-30482759/1250000000) (-229191037/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (543570399/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (462395703/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (800119/312500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (25090219/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp103 rp104 h1 h2
  have hx7r : (111533732013349841143/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (22309373381392114809/819200000000000000) := imul_nn (111533732013349841143/4096000000000000000) (22309373381392114809/819200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2198737/1048576) (2202415/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2149/1024) (1839/1048576) (by norm_num) hx7
  have hc7r : (-5051805759/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-156921743/312500000) := cos_encl2 _ (2149/1024) (isub (-5051805759/10000000000) (-156921743/312500000) (imul_py (-5036654641/10000000000) (-2518323447/5000000000) pt234.1 hd7.1 (by norm_num)) (imul_px (-7575559/5000000000) (7575559/5000000000) pt234.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8630141181/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8647821111/10000000000) := sin_encl2 _ (2149/1024) (iadd (8630141181/10000000000) (8647821111/10000000000) (imul_nn (4319487251/5000000000) (863898779/1000000000) pt234.2 hd7.1 (by norm_num)) (imul_nx (-8833321/10000000000) (8833321/10000000000) pt234.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5051805759/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-156921743/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8630141181/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8647821111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1894945071/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1869311167/10000000000) := imul_px (-1894945071/10000000000) (-1869311167/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1606336041/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (810954873/2500000000) := imul_nn (1606336041/5000000000) (810954873/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (11173461/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (110666837/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (323827589/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3369270587/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp106 rp107 h1 h2
  have hx8r : (119187350844409568617/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (95361109659936459493/3276800000000000000) := imul_nn (119187350844409568617/4096000000000000000) (95361109659936459493/3276800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1039507/262144) (1040493/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8125/2048) (493/262144) (by norm_num) hx8
  have hc8r : (-6794304343/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6766646199/10000000000) := cos_encl2 _ (8125/2048) (isub (-6794304343/10000000000) (-6766646199/10000000000) (imul_py (-6780481267/10000000000) (-271218771/400000000) pt235.1 hd8.1 (by norm_num)) (imul_nx (-3455769/2500000000) (3455769/2500000000) pt235.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-736292677/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3668705201/5000000000) := sin_encl2 _ (8125/2048) (iadd (-736292677/1000000000) (-3668705201/5000000000) (imul_py (-3675087543/5000000000) (-3675081043/5000000000) pt235.2 hd8.1 (by norm_num)) (imul_nx (-3187921/2500000000) (3187921/2500000000) pt235.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6794304343/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6766646199/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-736292677/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3668705201/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1191358659/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-294227247/1250000000) := imul_px (-1191358659/5000000000) (-294227247/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-2582129419/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1276180843/5000000000) := imul_px (-2582129419/10000000000) (-1276180843/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-2103380793/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-477787657/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (656146471/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (816908901/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp109 rp110 h1 h2
  have hx9r : (31484580274781618257/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (100762521892102573349/3276800000000000000) := imul_nn (31484580274781618257/1024000000000000000) (100762521892102573349/3276800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (735825/131072) (736303/131072) hx9r (by norm_num)
  have hd9 := dtrig _ (11501/2048) (239/131072) (by norm_num) hx9
  have hc9r : (392132401/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1966308727/2500000000) := cos_encl2 _ (11501/2048) (isub (392132401/500000000) (1966308727/2500000000) (imul_nn (1570786987/2000000000) (7853947993/10000000000) pt236.1 hd9.1 (by norm_num)) (imul_nx (-2257383/2000000000) (2257383/2000000000) pt236.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3102136349/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-617562023/1000000000) := sin_encl2 _ (11501/2048) (iadd (-3102136349/5000000000) (-617562023/1000000000) (imul_py (-618995161/1000000000) (-3094970659/5000000000) pt236.2 hd9.1 (by norm_num)) (imul_px (-223767/156250000) (223767/156250000) pt236.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (392132401/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1966308727/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3102136349/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-617562023/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2569722707/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (162458761/625000000) := imul_nn (2569722707/10000000000) (162458761/625000000) hp9 hc9 (by norm_num)
  have hi9 : (-2050417499/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2023504241/10000000000) := imul_px (-2050417499/10000000000) (-2023504241/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (233170957/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (172047387/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-348567757/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-60329767/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp112 rp113 h1 h2
  have hx10r : (13197726977508608587/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (52797124889827430871/1638400000000000000) := imul_nn (13197726977508608587/409600000000000000) (52797124889827430871/1638400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (422095/524288) (424241/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1653/2048) (1073/524288) (by norm_num) hx10
  have hc10r : (862619223/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (277221337/400000000) := cos_encl2 _ (1653/2048) (isub (862619223/1250000000) (277221337/400000000) (imul_nn (3457868181/5000000000) (6915750847/10000000000) pt237.1 hd10.1 (by norm_num)) (imul_px (-7391289/5000000000) (7391289/5000000000) pt237.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1802219243/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3618599723/5000000000) := sin_encl2 _ (1653/2048) (iadd (1802219243/2500000000) (3618599723/5000000000) (imul_nn (1444606129/2000000000) (7223045773/10000000000) pt237.2 hd10.1 (by norm_num)) (imul_px (-14153673/10000000000) (14153673/10000000000) pt237.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (862619223/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (277221337/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1802219243/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3618599723/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (10716831/50000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1086002093/5000000000) := imul_nn (10716831/50000000) (1086002093/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (2239004017/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2268112211/10000000000) := imul_nn (2239004017/10000000000) (2268112211/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1304854057/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1430096867/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (844732989/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1061516871/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp115 rp116 h1 h2
  have hx11r : (68720081675465262289/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (109965079315301401917/3276800000000000000) := imul_nn (68720081675465262289/2048000000000000000) (109965079315301401917/3276800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1121185/524288) (1123423/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (137/64) (1119/524288) (by norm_num) hx11
  have hc11r : (-1353212217/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5376894857/10000000000) := cos_encl2 _ (137/64) (isub (-1353212217/2500000000) (-5376894857/10000000000) (imul_py (-5394878007/10000000000) (-2697432859/5000000000) pt238.1 hd11.1 (by norm_num)) (imul_px (-17970861/10000000000) (17970861/10000000000) pt238.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8408400571/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (16467673/19531250) := sin_encl2 _ (137/64) (iadd (8408400571/10000000000) (16467673/19531250) (imul_nn (1052489373/1250000000) (8419934163/10000000000) pt238.2 hd11.1 (by norm_num)) (imul_nx (-11514413/10000000000) (11514413/10000000000) pt238.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1353212217/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5376894857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8408400571/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (16467673/19531250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-808410363/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-318221161/2000000000) := imul_px (-808410363/5000000000) (-318221161/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (99526997/400000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1259239001/5000000000) := imul_nn (99526997/400000000) (1259239001/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (248221847/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1269087929/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1666453957/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3579994873/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp118 rp119 h1 h2
  have hx12r : (142427394445845089971/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (113955334052668844087/3276800000000000000) := imul_nn (142427394445845089971/4096000000000000000) (113955334052668844087/3276800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (219959/65536) (220233/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (3439/1024) (137/65536) (by norm_num) hx12
  have hc12r : (-390815689/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9761377279/10000000000) := cos_encl2 _ (3439/1024) (isub (-390815689/400000000) (-9761377279/10000000000) (imul_py (-4882947711/5000000000) (-4882937041/5000000000) pt239.1 hd12.1 (by norm_num)) (imul_nx (-4496803/10000000000) (4496803/10000000000) pt239.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-434305607/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2130693019/10000000000) := sin_encl2 _ (3439/1024) (iadd (-434305607/2000000000) (-2130693019/10000000000) (imul_py (-1075556439/5000000000) (-134444261/625000000) pt239.2 hd12.1 (by norm_num)) (imul_nx (-20415157/10000000000) (20415157/10000000000) pt239.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-390815689/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9761377279/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-434305607/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2130693019/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1396612911/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-552737723/2000000000) := imul_px (-1396612911/5000000000) (-552737723/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-4966489/80000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-603252171/10000000000) := imul_px (-4966489/80000000) (-603252171/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-900169217/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-747300343/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2712096789/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1488371351/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp121 rp122 h1 h2
  have hx13r : (147015202321569152883/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (11762601258386957737/327680000000000000) := imul_nn (147015202321569152883/4096000000000000000) (11762601258386957737/327680000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4693783/1048576) (4698345/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2293/512) (2281/1048576) (by norm_num) hx13
  have hc13r : (-2338632701/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1148152507/5000000000) := cos_encl2 _ (2293/512) (isub (-2338632701/10000000000) (-1148152507/5000000000) (imul_py (-5793679/25000000) (-463493223/2000000000) pt240.1 hd13.1 (by norm_num)) (imul_nx (-21161101/10000000000) (21161101/10000000000) pt240.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9732801823/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9722696267/10000000000) := sin_encl2 _ (2293/512) (iadd (-9732801823/10000000000) (-9722696267/10000000000) (imul_py (-4863880277/5000000000) (-151995899/156250000) pt240.2 hd13.1 (by norm_num)) (imul_nx (-5041269/10000000000) (5041269/10000000000) pt240.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2338632701/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1148152507/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9732801823/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9722696267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-321077019/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-624244883/10000000000) := imul_px (-321077019/5000000000) (-624244883/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2672483793/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2643091121/10000000000) := imul_px (-2672483793/10000000000) (-2643091121/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-305311559/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2118845569/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (9903249/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (333651581/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp124 rp125 h1 h2
  have hx14r : (1890785612018799743/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (15128066259858389321/409600000000000000) := imul_nn (1890785612018799743/51200000000000000) (15128066259858389321/409600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2890617/524288) (2892935/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (353/64) (1159/524288) (by norm_num) hx14
  have hc14r : (7180701171/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7211418997/10000000000) := cos_encl2 _ (353/64) (isub (7180701171/10000000000) (7211418997/10000000000) (imul_nn (1799012823/2500000000) (1799017219/2500000000) pt241.1 hd14.1 (by norm_num)) (imul_nx (-15350121/10000000000) (15350121/10000000000) pt241.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-55677797/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6927892151/10000000000) := sin_encl2 _ (353/64) (iadd (-55677797/80000000) (-6927892151/10000000000) (imul_py (-867977109/1250000000) (-216993747/312500000) pt241.2 hd14.1 (by norm_num)) (imul_px (-15907753/10000000000) (15907753/10000000000) pt241.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7180701171/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7211418997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-55677797/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-6927892151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1879959291/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1907567487/10000000000) := imul_nn (1879959291/10000000000) (1907567487/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1840989189/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-453443017/2500000000) := imul_px (-1840989189/10000000000) (-453443017/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-562533181/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-105639041/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1801376193/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1480120487/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp127 rp128 h1 h2
  have hx15r : (155217313376521549907/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (485111227235887681/12800000000000000) := imul_nn (155217313376521549907/4096000000000000000) (485111227235887681/12800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (204783/1048576) (209937/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (405/2048) (2577/1048576) (by norm_num) hx15
  have hc15r : (4900122659/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (19160023/19531250) := cos_encl2 _ (405/2048) (isub (4900122659/5000000000) (19160023/19531250) (imul_nn (9805073741/10000000000) (9805103353/10000000000) pt242.1 hd15.1 (by norm_num)) (imul_px (-4828423/10000000000) (4828423/10000000000) pt242.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (48514299/250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1988772307/10000000000) := sin_encl2 _ (405/2048) (iadd (48514299/250000000) (1988772307/10000000000) (imul_nn (982334583/5000000000) (1964675101/10000000000) pt242.2 hd15.1 (by norm_num)) (imul_px (-12048603/5000000000) (12048603/5000000000) pt242.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4900122659/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (19160023/19531250) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (48514299/250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1988772307/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (99097529/400000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (39160349/156250000) := imul_nn (99097529/400000000) (39160349/156250000) hp15 hc15 (by norm_num)
  have hi15 : (12264099/250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (2540479/50000000) := imul_nn (12264099/250000000) (2540479/50000000) hp15 hs15 (by norm_num)
  have hS15 : (478726261/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1147492127/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1310812233/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-972024687/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp130 rp131 h1 h2
  have hx16r : (79458233896281853457/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (31787036553308790171/819200000000000000) := imul_nn (79458233896281853457/2048000000000000000) (31787036553308790171/819200000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (144011/131072) (144629/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (2255/2048) (309/131072) (by norm_num) hx16
  have hc16r : (2252675483/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (227370331/500000000) := cos_encl2 _ (2255/2048) (isub (2252675483/5000000000) (227370331/500000000) (imul_nn (4526372503/10000000000) (4526385083/10000000000) pt243.1 hd16.1 (by norm_num)) (imul_px (-21021537/10000000000) (21021537/10000000000) pt243.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8906245417/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8927611949/10000000000) := sin_encl2 _ (2255/2048) (iadd (8906245417/10000000000) (8927611949/10000000000) (imul_nn (8916916293/10000000000) (8916941073/10000000000) pt243.2 hd16.1 (by norm_num)) (imul_px (-2667719/2500000000) (2667719/2500000000) pt243.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2252675483/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (227370331/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8906245417/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8927611949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1102201917/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (562303157/5000000000) := imul_nn (1102201917/10000000000) (562303157/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1089424647/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (551965637/2500000000) := imul_nn (1089424647/5000000000) (551965637/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (3017106961/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (427448821/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (868037061/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1235837861/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp133 rp134 h1 h2
  have hx17r : (40597822310304063623/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (129928330745115053349/3276800000000000000) := imul_nn (40597822310304063623/1024000000000000000) (129928330745115053349/3276800000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2041781/1048576) (2047051/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3993/2048) (2635/1048576) (by norm_num) hx17
  have hc17r : (-3722433443/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-57433251/156250000) := cos_encl2 _ (3993/2048) (isub (-3722433443/10000000000) (-57433251/156250000) (imul_py (-1849543297/5000000000) (-3699074913/10000000000) pt244.1 hd17.1 (by norm_num)) (imul_px (-23346849/10000000000) (23346849/10000000000) pt244.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9281356377/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9299976819/10000000000) := sin_encl2 _ (3993/2048) (iadd (9281356377/10000000000) (9299976819/10000000000) (imul_nn (929065193/1000000000) (4645340633/5000000000) pt244.2 hd17.1 (by norm_num)) (imul_nx (-9295553/10000000000) (9295553/10000000000) pt244.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3722433443/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-57433251/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9281356377/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9299976819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-44644331/500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-871978519/10000000000) := imul_px (-44644331/500000000) (-871978519/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (275222461/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (278843967/1250000000) := imul_nn (275222461/1250000000) (278843967/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (2124220341/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2547612049/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (3069816749/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3466589597/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp136 rp137 h1 h2
  have hx18r : (20708429755910069251/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (6627477922270063727/163840000000000000) := imul_nn (20708429755910069251/512000000000000000) (6627477922270063727/163840000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2880475/1048576) (2885669/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5631/2048) (2597/1048576) (by norm_num) hx18
  have hc18r : (-9250622851/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9231667017/10000000000) := cos_encl2 _ (5631/2048) (isub (-9250622851/10000000000) (-9231667017/10000000000) (imul_py (-4620579553/5000000000) (-4620565381/5000000000) pt245.1 hd18.1 (by norm_num)) (imul_px (-1892749/2000000000) (1892749/2000000000) pt245.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (3798223433/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (480501271/1250000000) := sin_encl2 _ (5631/2048) (iadd (3798223433/10000000000) (480501271/1250000000) (imul_nn (191055547/500000000) (3821122661/10000000000) pt245.2 hd18.1 (by norm_num)) (imul_nx (-22887507/10000000000) (22887507/10000000000) pt245.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9250622851/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9231667017/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (3798223433/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (480501271/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-431182979/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-531834871/2500000000) := imul_px (-431182979/2000000000) (-531834871/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (175052039/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (179174071/2000000000) := imul_nn (175052039/2000000000) (179174071/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (-15847277/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (84054513/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (246567309/625000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (272653747/625000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp139 rp140 h1 h2
  have hx19r : (168766408968828906183/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (16878628393204357703/409600000000000000) := imul_nn (168766408968828906183/4096000000000000000) (16878628393204357703/409600000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1836703/524288) (1839457/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1795/512) (1377/524288) (by norm_num) hx19
  have hc19r : (-374128381/400000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-583403957/625000000) := cos_encl2 _ (1795/512) (isub (-374128381/400000000) (-583403957/625000000) (imul_py (-9343852533/10000000000) (-583988769/625000000) pt246.1 hd19.1 (by norm_num)) (imul_nx (-146203/156250000) (146203/156250000) pt246.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-358718313/1000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-707617819/2000000000) := sin_encl2 _ (1795/512) (iadd (-358718313/1000000000) (-707617819/2000000000) (imul_py (-3562642257/10000000000) (-222664373/625000000) pt246.2 hd19.1 (by norm_num)) (imul_nx (-24540873/10000000000) (24540873/10000000000) pt246.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-374128381/400000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-583403957/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-358718313/1000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-707617819/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2121236233/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-130798269/625000000) := imul_px (-2121236233/10000000000) (-130798269/625000000) hp19 hc19 (by norm_num)
  have hi19 : (-20338641/250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-49577133/625000000) := imul_px (-20338641/250000000) (-49577133/625000000) hp19 hs19 (by norm_num)
  have hS19 : (-2152930787/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1672499739/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (391441413/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (111538307/312500000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp142 rp143 h1 h2
  have hx20r : (171706386723240109533/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (137381286332953562933/3276800000000000000) := imul_nn (171706386723240109533/4096000000000000000) (137381286332953562933/3276800000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1106491/262144) (1107909/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (4325/1024) (709/262144) (by norm_num) hx20
  have hc20r : (-4719160073/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4671383763/10000000000) := cos_encl2 _ (4325/1024) (isub (-4719160073/10000000000) (-4671383763/10000000000) (imul_py (-939056101/2000000000) (-4695263331/10000000000) pt247.1 hd20.1 (by norm_num)) (imul_nx (-1492473/625000000) (1492473/625000000) pt247.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-2210468627/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-881644431/1000000000) := sin_encl2 _ (4325/1024) (iadd (-2210468627/2500000000) (-881644431/1000000000) (imul_py (-2207293889/2500000000) (-4414571631/5000000000) pt247.2 hd20.1 (by norm_num)) (imul_nx (-1587369/1250000000) (1587369/1250000000) pt247.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4719160073/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4671383763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-2210468627/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-881644431/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-104296061/1000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-510194743/5000000000) := imul_px (-104296061/1000000000) (-510194743/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-977051709/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1925812037/10000000000) := imul_px (-977051709/5000000000) (-1925812037/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-3195891397/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-107715569/400000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (588713943/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1643413787/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp145 rp146 h1 h2
  have hx21r : (174502892562939443477/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (872617215447497443/20480000000000000) := imul_nn (174502892562939443477/4096000000000000000) (872617215447497443/20480000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (321397/65536) (321739/65536) hx21r (by norm_num)
  have hd21 := dtrig _ (10049/2048) (171/65536) (by norm_num) hx21
  have hc21r : (476418349/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (489220643/2500000000) := cos_encl2 _ (10049/2048) (isub (476418349/2500000000) (489220643/2500000000) (imul_nn (241409337/1250000000) (241410159/1250000000) pt248.1 hd21.1 (by norm_num)) (imul_nx (-256013/100000000) (256013/100000000) pt248.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4908387329/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2451665713/2500000000) := sin_encl2 _ (10049/2048) (iadd (-4908387329/5000000000) (-2451665713/2500000000) (imul_py (-306616733/312500000) (-4905851027/5000000000) pt248.2 hd21.1 (by norm_num)) (imul_px (-2519601/5000000000) (2519601/5000000000) pt248.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (476418349/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (489220643/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4908387329/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2451665713/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (203038611/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (105494669/2500000000) := imul_nn (203038611/5000000000) (105494669/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-2116871817/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2089687783/10000000000) := imul_px (-2116871817/10000000000) (-2089687783/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-111592567/400000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2270910549/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-939443931/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-111568499/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp148 rp149 h1 h2
  have hx22r : (177169280299084548241/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (141752115868600148967/3276800000000000000) := imul_nn (177169280299084548241/4096000000000000000) (141752115868600148967/3276800000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2912433/524288) (2915151/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5691/1024) (1359/524288) (by norm_num) hx22
  have hc22r : (7464000409/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (299937027/400000000) := cos_encl2 _ (5691/1024) (isub (7464000409/10000000000) (299937027/400000000) (imul_nn (299248019/400000000) (7481225609/10000000000) pt249.1 hd22.1 (by norm_num)) (imul_nx (-8600033/5000000000) (8600033/5000000000) pt249.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1663749429/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-827023931/1250000000) := sin_encl2 _ (5691/1024) (iadd (-1663749429/2500000000) (-827023931/1250000000) (imul_py (-6635605729/10000000000) (-1327116687/2000000000) pt249.2 hd22.1 (by norm_num)) (imul_px (-19391987/10000000000) (19391987/10000000000) pt249.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7464000409/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (299937027/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1663749429/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-827023931/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (310672193/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1579484127/10000000000) := imul_nn (310672193/2000000000) (1579484127/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1401822691/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-34423007/250000000) := imul_px (-1401822691/10000000000) (-34423007/250000000) hp22 hs22 (by norm_num)
  have hS22 : (-123645321/1000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-345713211/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1170633311/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-455798569/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (863927/4194304) := rpow_mid 23 (by norm_num) rp151 rp152 h1 h2
  have hx23r : (89858560987178491651/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (143790629248336025373/3276800000000000000) := imul_nn (89858560987178491651/2048000000000000000) (143790629248336025373/3276800000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3238559/524288) (3241313/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (791/128) (1377/524288) (by norm_num) hx23
  have hc23r : (9943741069/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1243650281/1250000000) := cos_encl2 _ (791/128) (isub (9943741069/10000000000) (1243650281/1250000000) (imul_nn (1989290901/2000000000) (2486622203/2500000000) pt250.1 hd23.1 (by norm_num)) (imul_nx (-678359/2500000000) (678359/2500000000) pt250.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-264813741/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1007004103/10000000000) := sin_encl2 _ (791/128) (iadd (-264813741/2500000000) (-1007004103/10000000000) (imul_py (-258282829/2500000000) (-1033127751/10000000000) pt250.2 hd23.1 (by norm_num)) (imul_px (-204091/78125000) (204091/78125000) pt250.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9943741069/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (1243650281/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-264813741/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1007004103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (2023238687/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (512324837/2500000000) := imul_nn (2023238687/10000000000) (512324837/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-218181363/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-8195747/400000000) := imul_px (-218181363/10000000000) (-8195747/400000000) hp23 hs23 (by norm_num)
  have hS23 : (786785477/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (678936463/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-511889597/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-2028087951/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1691193/8388608) := rpow_mid 24 (by norm_num) rp154 rp155 h1 h2
  have hx24r : (182156511393999056317/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (145742370605967591137/3276800000000000000) := imul_nn (182156511393999056317/4096000000000000000) (145742370605967591137/3276800000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (2005/4096) (2027/4096) hx24r (by norm_num)
  have hd24 := dtrig _ (63/128) (11/4096) (by norm_num) hx24
  have hc24r : (4400145039/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4412851613/5000000000) := cos_encl2 _ (63/128) (isub (4400145039/5000000000) (4412851613/5000000000) (imul_nn (8812980761/10000000000) (8813012543/10000000000) pt251.1 hd24.1 (by norm_num)) (imul_px (-12690683/10000000000) (12690683/10000000000) pt251.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4701863837/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4749216397/10000000000) := sin_encl2 _ (63/128) (iadd (4701863837/10000000000) (4749216397/10000000000) (imul_nn (1181382899/2500000000) (2362774319/5000000000) pt251.2 hd24.1 (by norm_num)) (imul_px (-23667759/10000000000) (23667759/10000000000) pt251.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4400145039/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4412851613/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4701863837/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4749216397/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (876149471/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (27801781/156250000) := imul_nn (876149471/5000000000) (27801781/156250000) hp24 hc24 (by norm_num)
  have hi24 : (93622721/1000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (957470123/10000000000) := imul_nn (93622721/1000000000) (957470123/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2539084419/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (313718691/1000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-64928831/400000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-267654457/2500000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3313519/16777216) := rpow_mid 25 (by norm_num) rp157 rp158 h1 h2
  have hx25r : (23062038206739564019/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (147614426452672011041/3276800000000000000) := imul_nn (23062038206739564019/512000000000000000) (147614426452672011041/3276800000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1112267/1048576) (1118005/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (1089/1024) (2869/1048576) (by norm_num) hx25
  have hc25r : (2417215181/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4882278157/10000000000) := cos_encl2 _ (1089/1024) (isub (2417215181/5000000000) (4882278157/10000000000) (imul_nn (2429172583/5000000000) (4858363353/10000000000) pt252.1 hd25.1 (by norm_num)) (imul_px (-5978701/2500000000) (5978701/2500000000) pt252.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8727172369/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8753790943/10000000000) := sin_encl2 _ (1089/1024) (iadd (8727172369/10000000000) (8753790943/10000000000) (imul_nn (8740465297/10000000000) (1748099603/2000000000) pt252.2 hd25.1 (by norm_num)) (imul_px (-103851/78125000) (103851/78125000) pt252.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (2417215181/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (4882278157/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8727172369/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8753790943/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (942873811/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (964255419/10000000000) := imul_nn (942873811/10000000000) (964255419/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (1702087249/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (864441771/5000000000) := imul_nn (1702087249/10000000000) (864441771/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (348195823/1000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4101442329/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (39433237/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (329132857/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3248675/16777216) := rpow_mid 26 (by norm_num) rp160 rp161 h1 h2
  have hx26r : (186744319269723119229/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (149413049137168370279/3276800000000000000) := imul_nn (186744319269723119229/4096000000000000000) (149413049137168370279/3276800000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1687759/1048576) (1693489/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (1651/1024) (2865/1048576) (by norm_num) hx26
  have hc26r : (-442263659/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-387663639/10000000000) := cos_encl2 _ (1651/1024) (isub (-442263659/10000000000) (-387663639/10000000000) (imul_py (-51870553/1250000000) (-207481437/5000000000) pt253.1 hd26.1 (by norm_num)) (imul_px (-5459847/2000000000) (5459847/2000000000) pt253.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9990215423/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1998504063/2000000000) := sin_encl2 _ (1651/1024) (iadd (9990215423/10000000000) (1998504063/2000000000) (imul_nn (9991349221/10000000000) (9991386517/10000000000) pt253.2 hd26.1 (by norm_num)) (imul_nx (-566899/5000000000) (566899/5000000000) pt253.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-442263659/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-387663639/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9990215423/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (1998504063/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-85638219/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1852907/250000000) := imul_px (-85638219/10000000000) (-1852907/250000000) hp26 hc26 (by norm_num)
  have hi26 : (238750019/1250000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1934912857/10000000000) := imul_nn (238750019/1250000000) (1934912857/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (3396320011/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4027326049/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (994433313/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2593178571/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3187477/16777216) := rpow_mid 27 (by norm_num) rp163 rp164 h1 h2
  have hx27r : (23613435206089495091/512000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (151143782838133796711/3276800000000000000) := imul_nn (23613435206089495091/512000000000000000) (151143782838133796711/3276800000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2241529/1048576) (2247687/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (137/64) (3079/1048576) (by norm_num) hx27
  have hc27r : (-677450249/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5370130763/10000000000) := cos_encl2 _ (137/64) (isub (-677450249/1250000000) (-5370130763/10000000000) (imul_py (-5394878007/10000000000) (-1348713687/2500000000) pt238.1 hd27.1 (by norm_num)) (imul_px (-4944797/2000000000) (4944797/2000000000) pt238.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (420202827/500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1687155097/2000000000) := sin_encl2 _ (137/64) (iadd (420202827/500000000) (1687155097/2000000000) (imul_nn (4209948931/5000000000) (8419934163/10000000000) pt238.2 hd27.1 (by norm_num)) (imul_nx (-7920661/5000000000) (7920661/5000000000) pt238.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-677450249/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-5370130763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (420202827/500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (1687155097/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-514830849/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-12590129/125000000) := imul_px (-514830849/5000000000) (-12590129/125000000) hp27 hc27 (by norm_num)
  have hi27 : (315249399/2000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1602699777/10000000000) := imul_nn (315249399/2000000000) (1602699777/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (2366658313/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3020115729/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3565113621/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (1048969587/2500000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (782399/4194304) := rpow_mid 28 (by norm_num) rp166 rp167 h1 h2
  have hx28r : (95495982954828972893/2048000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (19101445829020744167/409600000000000000) := imul_nn (95495982954828972893/2048000000000000000) (19101445829020744167/409600000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (693789/262144) (695267/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (2713/1024) (739/262144) (by norm_num) hx28
  have hc28r : (-275824251/312500000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8799698231/10000000000) := cos_encl2 _ (2713/1024) (isub (-275824251/312500000) (-8799698231/10000000000) (imul_py (-4406527321/5000000000) (-8813019621/10000000000) pt254.1 hd28.1 (by norm_num)) (imul_px (-1332139/1000000000) (1332139/1000000000) pt254.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (4700606803/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (950062933/2000000000) := sin_encl2 _ (2713/1024) (iadd (4700606803/10000000000) (950062933/2000000000) (imul_nn (945090269/2000000000) (4725470123/10000000000) pt254.2 hd28.1 (by norm_num)) (imul_nx (-12422271/5000000000) (12422271/5000000000) pt254.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-275824251/312500000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-8799698231/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (4700606803/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (950062933/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-823229287/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-810125917/5000000000) := imul_px (-823229287/5000000000) (-810125917/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (865503179/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (886116373/10000000000) := imul_nn (865503179/10000000000) (886116373/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (720199739/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (279972779/2000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (5538271/12500000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (5081994721/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3074743/16777216) := rpow_mid 29 (by norm_num) rp169 rp170 h1 h2
  have hx29r : (24125411885910063547/512000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (1235366555739128241/26214400000000000) := imul_nn (24125411885910063547/512000000000000000) (1235366555739128241/26214400000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (3290057/1048576) (3296311/1048576) hx29r (by norm_num)
  have hd29 := dtrig _ (201/64) (3127/1048576) (by norm_num) hx29
  have hc29r : (-625001511/625000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1999984399/2000000000) := cos_encl2 _ (201/64) (isub (-625001511/625000000) (-1999984399/2000000000) (imul_py (-9999995319/10000000000) (-2499987713/2500000000) pt255.1 hd29.1 (by norm_num)) (imul_px (-28857/10000000000) (28857/10000000000) pt255.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (-5036223/2500000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (39497917/10000000000) := sin_encl2 _ (201/64) (iadd (-5036223/2500000000) (39497917/10000000000) (imul_nn (967649/1000000000) (1935307/2000000000) pt255.2 hd29.1 (by norm_num)) (imul_nx (-14910691/5000000000) (14910691/5000000000) pt255.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-625001511/625000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-1999984399/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (-5036223/2500000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (39497917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-916347037/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1808724003/10000000000) := imul_px (-916347037/5000000000) (-1808724003/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-1845967/5000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (7238743/10000000000) := imul_px (-1845967/5000000000) (7238743/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-222498867/2000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-102215027/2500000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (2213462433/5000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (636154183/1250000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (745691/4194304) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1511331/8388608) := rpow_mid 30 (by norm_num) rp172 rp173 h1 h2
  have hx30r : (194946430324675516253/4096000000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (155975510725686130963/3276800000000000000) := imul_nn (194946430324675516253/4096000000000000000) (155975510725686130963/3276800000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (236705/65536) (237087/65536) hx30r (by norm_num)
  have hd30 := dtrig _ (7403/2048) (191/65536) (by norm_num) hx30
  have hc30r : (-8914638001/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-555502397/625000000) := cos_encl2 _ (7403/2048) (isub (-8914638001/10000000000) (-555502397/625000000) (imul_py (-8901357079/10000000000) (-4450659637/5000000000) pt256.1 hd30.1 (by norm_num)) (imul_nx (-6640461/5000000000) (6640461/5000000000) pt256.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-4582897733/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1132748409/2500000000) := sin_encl2 _ (7403/2048) (iadd (-4582897733/10000000000) (-1132748409/2500000000) (imul_py (-2278477681/5000000000) (-4556936007/10000000000) pt256.2 hd30.1 (by norm_num)) (imul_nx (-25942371/10000000000) (25942371/10000000000) pt256.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-8914638001/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-555502397/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-4582897733/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1132748409/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-321220607/2000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-790087009/5000000000) := imul_px (-321220607/2000000000) (-790087009/5000000000) hp30 hc30 (by norm_num)
  have hi30 : (-206419093/2500000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-805549901/10000000000) := imul_px (-206419093/2500000000) (-805549901/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-271859737/1000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-994517063/5000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (1800624247/5000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (4283683563/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have e1 := imul_nx (978977733/10000000000) (269735833/2000000000) hM hS30 (by norm_num)
  have e2 := imul_nn (50393740217/10000000000) (14987598001/2500000000) hT hI30 (by norm_num)
  have e3 := icmul (-963661821/200000000) (-2370261027/500000000) (((30:ℕ)):ℝ) (by positivity) hr30 (by norm_num)
  have hPR : (31896269/100000000) ≤ PRe 30 σ t ∧ PRe 30 σ t ≤ (13893850629/10000000000) := iadd (31896269/100000000) (13893850629/10000000000) (iadd (1027454359/200000000) (61299071169/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-38046922849/10000000000) (-5566673291/2000000000) hT hS30 (by norm_num)
  have f2 := imul_py (-2125108643/10000000000) (-1772489493/10000000000) hM hI30 (by norm_num)
  have f3 := icmul (-619257279/250000000) (-2416649703/1000000000) (((30:ℕ)):ℝ) (by positivity) hi30 (by norm_num)
  have hPI : (-6053968163/5000000000) ≤ PIm 30 σ t ∧ PIm 30 σ t ≤ (-234491663/2500000000) := isub (-6053968163/5000000000) (-234491663/2500000000) (isub (-9068608339/2500000000) (-6427064453/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (129/256) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (1/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (777741899/10000000000) (398388839/5000000000) hM hr30 (by norm_num)
  have u2 := imul_px (-1155538719/1000000000) (-704524287/625000000) hT hi30 (by norm_num)
  have hY := iadd (-10777645291/10000000000) (-5237805457/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-11238751081/5000000000) (-4422404013/2000000000) hT hr30 (by norm_num)
  have v2 := imul_nx (396481591/10000000000) (51201611/1250000000) hM hi30 (by norm_num)
  have hYI := isub (-457742301/200000000) (-2813562707/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-100769043/400000000) (-1240081787/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-490283798287/2500000000) (-980317447483/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (218647003/2000000000) (546681881/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (15490721599/500000000) (314978518577/10000000000) hw hr30 (by norm_num)
  have g2 := imul_px (-7222117/400000000) (-17613107/2000000000) hwi hi30 (by norm_num)
  have hZ := iadd (61926775811/2000000000) (157445226521/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-87802743/2500000000) (-43187539/2500000000) hwi hr30 (by norm_num)
  have g4 := imul_nx (157938924553/10000000000) (20240787391/1250000000) hw hi30 (by norm_num)
  have hZI := isub (-1622775101/100000000) (-158111674709/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1857505293/2000000000) ≤ PRe2 30 σ t ∧ PRe2 30 σ t ≤ (10078684489/5000000000) := PRe2_encl 30 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-32611409/250000000) ≤ PIm2 30 σ t ∧ PIm2 30 σ t ≤ (10066391777/10000000000) := PIm2_encl 30 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1857505293/2000000000)^2 ≤ PRe2 30 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 30 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 30 σ t (129/256) (65/128) (229295/16384) (1511331/8388608) (1857505293/2000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp30.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (229295/16384) ≤ t) (h4 : t ≤ (114661/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (229295/16384) ≤ t ∧ t ≤ (114661/8192) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp88 rp89 h1 h2
  have hx2r : (15893518276627911513/1638400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39738474435142893637/4096000000000000000) := imul_nn (15893518276627911513/1638400000000000000) (39738474435142893637/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1791673/524288) (1792327/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (875/256) (327/524288) (by norm_num) hx2
  have hc2r : (-1202776003/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9618802339/10000000000) := cos_encl2 _ (875/256) (isub (-1202776003/1250000000) (-9618802339/10000000000) (imul_py (-4810253059/5000000000) (-1924100849/2000000000) pt257.1 hd2.1 (by norm_num)) (imul_nx (-850953/5000000000) (850953/5000000000) pt257.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-341838879/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1361354911/5000000000) := sin_encl2 _ (875/256) (iadd (-341838879/1250000000) (-1361354911/5000000000) (imul_py (-2728710693/10000000000) (-2728710161/10000000000) pt257.2 hd2.1 (by norm_num)) (imul_nx (-6000339/10000000000) (6000339/10000000000) pt257.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1202776003/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9618802339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-341838879/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1361354911/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1696383127/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6764786719/10000000000) := imul_px (-1696383127/2500000000) (-6764786719/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-192850441/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1914848709/10000000000) := imul_px (-192850441/1000000000) (-1914848709/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (803616873/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3235213281/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-192850441/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1914848709/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp91 rp92 h1 h2
  have hx3r : (25190630472994057951/1638400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125967983631076094339/8192000000000000000) := imul_nn (25190630472994057951/1638400000000000000) (125967983631076094339/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2944985/1048576) (2947111/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2877/1024) (1063/1048576) (by norm_num) hx3
  have hc3r : (-9457155233/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4725270793/5000000000) := cos_encl2 _ (2877/1024) (isub (-9457155233/10000000000) (-4725270793/5000000000) (imul_py (-9453850839/10000000000) (-472692299/500000000) pt258.1 hd3.1 (by norm_num)) (imul_px (-1652197/5000000000) (1652197/5000000000) pt258.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (129998811/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (653827949/2000000000) := sin_encl2 _ (2877/1024) (iadd (129998811/400000000) (653827949/2000000000) (imul_nn (814888543/2500000000) (407444481/1250000000) pt258.2 hd3.1 (by norm_num)) (imul_nx (-9583897/10000000000) (9583897/10000000000) pt258.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9457155233/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4725270793/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (129998811/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (653827949/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1359177709/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5409641283/10000000000) := imul_px (-1359177709/2500000000) (-5409641283/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1860335009/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (11745979/62500000) := imul_nn (1860335009/10000000000) (11745979/62500000) hp3 hs3 (by norm_num)
  have hS3 : (-138890209/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1087214001/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-68169401/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-35492069/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp94 rp95 h1 h2
  have hx4r : (31787036553277147461/1638400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7947694887023487779/409600000000000000) := imul_nn (31787036553277147461/1638400000000000000) (7947694887023487779/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (36141/65536) (36307/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (283/512) (83/65536) (by norm_num) hx4
  have hc4r : (8504265087/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2129392591/2500000000) := cos_encl2 _ (283/512) (isub (8504265087/10000000000) (2129392591/2500000000) (imul_nn (1063864289/1250000000) (8510921139/10000000000) pt259.1 hd4.1 (by norm_num)) (imul_px (-265969/400000000) (265969/400000000) pt259.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2619690409/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2630471423/5000000000) := sin_encl2 _ (283/512) (iadd (2619690409/5000000000) (2630471423/5000000000) (imul_nn (2625079863/5000000000) (2625081969/5000000000) pt259.2 hd4.1 (by norm_num)) (imul_px (-2694727/2500000000) (2694727/2500000000) pt259.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8504265087/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2129392591/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2619690409/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2630471423/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4206327601/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (847157293/2000000000) := imul_nn (4206327601/10000000000) (847157293/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (518294101/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2616266089/10000000000) := imul_nn (518294101/2000000000) (2616266089/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1984084257/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2061358463/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (157706319/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (129038701/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp97 rp98 h1 h2
  have hx5r : (73807213226272605453/3276800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18453976047770838839/819200000000000000) := imul_nn (73807213226272605453/3276800000000000000) (18453976047770838839/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1926385/524288) (1927951/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (941/256) (783/524288) (by norm_num) hx5
  have hc5r : (-538401509/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4299603457/5000000000) := cos_encl2 _ (941/256) (isub (-538401509/625000000) (-4299603457/5000000000) (imul_py (-8606820329/10000000000) (-8606810729/10000000000) pt260.1 hd5.1 (by norm_num)) (imul_nx (-1520763/2000000000) (1520763/2000000000) pt260.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2552141179/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5078568897/10000000000) := sin_encl2 _ (941/256) (iadd (-2552141179/5000000000) (-5078568897/10000000000) (imul_py (-5091428467/10000000000) (-1272855697/2500000000) pt260.2 hd5.1 (by norm_num)) (imul_nx (-12853891/10000000000) (12853891/10000000000) pt260.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-538401509/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4299603457/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2552141179/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-5078568897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1914172337/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1898814679/5000000000) := imul_px (-1914172337/5000000000) (-1898814679/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-567099781/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-560706427/2500000000) := imul_px (-567099781/2500000000) (-560706427/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-1844260417/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-347254179/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (12745099/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (42243539/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp100 rp101 h1 h2
  have hx6r : (82168297499286541939/3276800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41088986500252012529/1638400000000000000) := imul_nn (82168297499286541939/3276800000000000000) (41088986500252012529/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1632083/262144) (1632941/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (6377/1024) (429/262144) (by norm_num) hx6
  have hc6r : (2495899479/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1248178957/1250000000) := cos_encl2 _ (6377/1024) (isub (2495899479/2500000000) (1248178957/1250000000) (imul_nn (99845081/100000000) (39002037/39062500) pt261.1 hd6.1 (by norm_num)) (imul_nx (-113773/1250000000) (113773/1250000000) pt261.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-572515031/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-539834843/10000000000) := sin_encl2 _ (6377/1024) (iadd (-572515031/10000000000) (-539834843/10000000000) (imul_py (-55617531/1000000000) (-139043641/2500000000) pt261.2 hd6.1 (by norm_num)) (imul_px (-16339721/10000000000) (16339721/10000000000) pt261.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2495899479/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1248178957/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-572515031/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-539834843/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2009564619/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (4048104489/10000000000) := imul_nn (2009564619/5000000000) (4048104489/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-58024549/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-43464611/2000000000) := imul_px (-58024549/2500000000) (-43464611/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2174868821/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1155916797/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2850473/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (120625257/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp103 rp104 h1 h2
  have hx7r : (89237493525484766561/3276800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55780000900233351711/2048000000000000000) := imul_nn (89237493525484766561/3276800000000000000) (55780000900233351711/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2202405/1048576) (2205915/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4305/2048) (1755/1048576) (by norm_num) hx7
  have hc7r : (-5080583117/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2525857847/5000000000) := cos_encl2 _ (4305/2048) (isub (-5080583117/10000000000) (-2525857847/5000000000) (imul_py (-2533076477/5000000000) (-5066145857/10000000000) pt262.1 hd7.1 (by norm_num)) (imul_px (-14430163/10000000000) (14430163/10000000000) pt262.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8613230943/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4315100723/5000000000) := sin_encl2 _ (4305/2048) (iadd (8613230943/10000000000) (4315100723/5000000000) (imul_nn (2155427539/2500000000) (8621722233/10000000000) pt262.2 hd7.1 (by norm_num)) (imul_nx (-8479213/10000000000) (8479213/10000000000) pt262.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5080583117/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2525857847/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8613230943/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4315100723/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1905739531/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1880560889/10000000000) := imul_px (-1905739531/10000000000) (-1880560889/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1603188523/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3237210311/10000000000) := imul_nn (1603188523/5000000000) (3237210311/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (26912929/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (86254541/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (322918083/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (209864723/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp106 rp107 h1 h2
  have hx8r : (95361109659852720959/3276800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238430846610653838547/8192000000000000000) := imul_nn (95361109659852720959/3276800000000000000) (238430846610653838547/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4161603/1048576) (4165565/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2033/512) (1981/1048576) (by norm_num) hx8
  have hc8r : (-6769248907/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3370688559/5000000000) := cos_encl2 _ (2033/512) (isub (-6769248907/10000000000) (-3370688559/5000000000) (imul_py (-6755319041/10000000000) (-844413373/1250000000) pt263.1 hd8.1 (by norm_num)) (imul_nx (-6964933/5000000000) (6964933/5000000000) pt263.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1846517481/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1840133019/2500000000) := sin_encl2 _ (2033/512) (iadd (-1846517481/2500000000) (-1840133019/2500000000) (imul_py (-368665379/500000000) (-368664721/500000000) pt263.2 hd8.1 (by norm_num)) (imul_nx (-1595293/1250000000) (1595293/1250000000) pt263.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6769248907/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3370688559/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1846517481/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1840133019/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2373930543/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-293128497/1250000000) := imul_px (-2373930543/10000000000) (-293128497/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-2590245569/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2560404697/10000000000) := imul_px (-2590245569/10000000000) (-2560404697/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-2104801253/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1913755271/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (638935261/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (797430871/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp109 rp110 h1 h2
  have hx9r : (25190630473004697239/819200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251935967262050484371/8192000000000000000) := imul_nn (25190630473004697239/819200000000000000) (251935967262050484371/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5889971/1048576) (5894221/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2877/512) (2125/1048576) (by norm_num) hx9
  have hc9r : (3931276571/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7887548957/10000000000) := cos_encl2 _ (2877/512) (isub (3931276571/5000000000) (7887548957/10000000000) (imul_nn (7875042963/10000000000) (123047799/156250000) pt264.1 hd9.1 (by norm_num)) (imul_nx (-12489821/10000000000) (12489821/10000000000) pt264.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6179030221/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1536774759/2500000000) := sin_encl2 _ (2877/512) (iadd (-6179030221/10000000000) (-1536774759/2500000000) (imul_py (-6163070957/10000000000) (-61630583/100000000) pt264.2 hd9.1 (by norm_num)) (imul_px (-498727/312500000) (498727/312500000) pt264.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3931276571/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7887548957/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6179030221/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1536774759/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2576244821/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2606714629/10000000000) := imul_nn (2576244821/10000000000) (2606714629/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-408415049/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-402831797/2000000000) := imul_px (-408415049/2000000000) (-402831797/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (29465223/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (346479679/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-87696249/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-608364057/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp112 rp113 h1 h2
  have hx10r : (10559424977957103149/327680000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (132008354673946293009/4096000000000000000) := imul_nn (10559424977957103149/327680000000000000) (132008354673946293009/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (13245/16384) (13315/16384) hx10r (by norm_num)
  have hd10 := dtrig _ (415/512) (35/16384) (by norm_num) hx10
  have hc10r : (1718881533/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6906502851/10000000000) := cos_encl2 _ (415/512) (isub (1718881533/2500000000) (6906502851/10000000000) (imul_nn (6891006629/10000000000) (3445511177/5000000000) pt265.1 hd10.1 (by norm_num)) (imul_px (-15480497/10000000000) (15480497/10000000000) pt265.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7231904007/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7261362167/10000000000) := sin_encl2 _ (415/512) (iadd (7231904007/10000000000) (7261362167/10000000000) (imul_nn (7246624819/10000000000) (1449328271/2000000000) pt265.2 hd10.1 (by norm_num)) (imul_px (-3680203/2500000000) (3680203/2500000000) pt265.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1718881533/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (6906502851/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7231904007/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7261362167/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2135468629/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2164473091/10000000000) := imul_nn (2135468629/10000000000) (2164473091/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (112307799/500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2275684721/10000000000) := imul_nn (112307799/500000000) (2275684721/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2606912197/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2857432449/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (210753999/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1058956607/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp115 rp116 h1 h2
  have hx11r : (54982539657608762903/1638400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274945069874436294843/8192000000000000000) := imul_nn (54982539657608762903/1638400000000000000) (274945069874436294843/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1123209/524288) (1125495/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (549/256) (1143/524288) (by norm_num) hx11
  have hc11r : (-5446037343/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5409404019/10000000000) := cos_encl2 _ (549/256) (isub (-5446037343/10000000000) (-5409404019/10000000000) (imul_py (-5427727131/10000000000) (-5427714231/10000000000) pt266.1 hd11.1 (by norm_num)) (imul_px (-4577553/2500000000) (4577553/2500000000) pt266.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1048367911/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8410629221/10000000000) := sin_encl2 _ (549/256) (iadd (1048367911/1250000000) (8410629221/10000000000) (imul_nn (4199388137/5000000000) (1679759247/2000000000) pt266.2 hd11.1 (by norm_num)) (imul_nx (-5916493/5000000000) (5916493/5000000000) pt266.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5446037343/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5409404019/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1048367911/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8410629221/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-81336707/500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-320145153/2000000000) := imul_px (-81336707/500000000) (-320145153/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (1240912693/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (10049037/40000000) := imul_nn (1240912693/5000000000) (10049037/40000000) hp11 hs11 (by norm_num)
  have hS11 : (980178057/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (314176671/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1662420691/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3571215857/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp118 rp119 h1 h2
  have hx12r : (113955334052584922117/3276800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284921881371444260273/8192000000000000000) := imul_nn (113955334052584922117/3276800000000000000) (284921881371444260273/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1761621/524288) (1764011/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3443/1024) (1195/524288) (by norm_num) hx12
  have hc12r : (-1220301007/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9752402899/10000000000) := cos_encl2 _ (3443/1024) (isub (-1220301007/1250000000) (-9752402899/10000000000) (imul_py (-9757418151/10000000000) (-2439348201/2500000000) pt267.1 hd12.1 (by norm_num)) (imul_nx (-997981/2000000000) (997981/2000000000) pt267.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1105742151/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1083499403/5000000000) := sin_encl2 _ (3443/1024) (iadd (-1105742151/5000000000) (-1083499403/5000000000) (imul_py (-1094622199/5000000000) (-218923871/1000000000) pt267.2 hd12.1 (by norm_num)) (imul_nx (-694997/312500000) (694997/312500000) pt267.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1220301007/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9752402899/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1105742151/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1083499403/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1395471627/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-552229549/2000000000) := imul_px (-1395471627/5000000000) (-552229549/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-158058523/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-306765621/5000000000) := imul_px (-158058523/2500000000) (-306765621/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1810765197/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1504441061/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (269260729/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (591536923/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp121 rp122 h1 h2
  have hx13r : (117626012583785609541/3276800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29409965827599968623/819200000000000000) := imul_nn (117626012583785609541/3276800000000000000) (29409965827599968623/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4698333/1048576) (4703011/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9181/2048) (2339/1048576) (by norm_num) hx13
  have hc13r : (-2296422093/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-225297307/1000000000) := cos_encl2 _ (9181/2048) (isub (-2296422093/10000000000) (-225297307/1000000000) (imul_py (-568675103/2500000000) (-2274694751/10000000000) pt268.1 hd13.1 (by norm_num)) (imul_nx (-21721681/10000000000) (21721681/10000000000) pt268.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-243573121/250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2433188129/2500000000) := sin_encl2 _ (9181/2048) (iadd (-243573121/250000000) (-2433188129/2500000000) (imul_py (-1217231349/1250000000) (-2434456641/2500000000) pt268.2 hd13.1 (by norm_num)) (imul_nx (-39641/78125000) (39641/78125000) pt268.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2296422093/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-225297307/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-243573121/250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2433188129/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-157640907/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1531163/25000000) := imul_px (-157640907/2500000000) (-1531163/25000000) hp13 hc13 (by norm_num)
  have hi13 : (-107010537/400000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-330728111/1250000000) := imul_px (-107010537/400000000) (-330728111/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-97653153/400000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2116906261/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3468773/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (311859727/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp124 rp125 h1 h2
  have hx14r : (1512806625984788761/40960000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37824619058889700559/1024000000000000000) := imul_nn (1512806625984788761/40960000000000000) (37824619058889700559/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5785859/1048576) (5790461/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11305/2048) (2301/1048576) (by norm_num) hx14
  have hc14r : (7211328709/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1810420529/2500000000) := cos_encl2 _ (11305/2048) (isub (7211328709/10000000000) (1810420529/2500000000) (imul_nn (903312089/1250000000) (7226514113/10000000000) pt269.1 hd14.1 (by norm_num)) (imul_nx (-15168003/10000000000) (15168003/10000000000) pt269.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-6927984471/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1379250407/2000000000) := sin_encl2 _ (11305/2048) (iadd (-6927984471/10000000000) (-1379250407/2000000000) (imul_py (-276485063/400000000) (-6912109931/10000000000) pt269.2 hd14.1 (by norm_num)) (imul_px (-1982237/1250000000) (1982237/1250000000) pt269.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7211328709/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1810420529/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-6927984471/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1379250407/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1887977801/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1915572699/10000000000) := imul_nn (1887977801/10000000000) (1915572699/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1832593271/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-902744229/5000000000) := imul_px (-1832593271/10000000000) (-902744229/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-34584439/625000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-100666781/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-907624703/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1493628731/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp127 rp128 h1 h2
  have hx15r : (124188474172303186789/3276800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1212920875424542999/32000000000000000) := imul_nn (124188474172303186789/3276800000000000000) (1212920875424542999/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (209923/1048576) (215037/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (415/2048) (2557/1048576) (by norm_num) hx15
  have hc15r : (4895228299/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4900150503/5000000000) := cos_encl2 _ (415/2048) (isub (4895228299/5000000000) (4900150503/5000000000) (imul_nn (9795364239/10000000000) (1959078673/2000000000) pt270.1 hd15.1 (by norm_num)) (imul_px (-4907641/10000000000) (4907641/10000000000) pt270.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1988635477/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1018207241/5000000000) := sin_encl2 _ (415/2048) (iadd (1988635477/10000000000) (1018207241/5000000000) (imul_nn (2012521987/10000000000) (503131993/2500000000) pt270.2 hd15.1 (by norm_num)) (imul_px (-2388651/1000000000) (2388651/1000000000) pt270.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4895228299/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4900150503/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1988635477/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1018207241/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (24749637/100000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2503801847/10000000000) := imul_nn (24749637/100000000) (2503801847/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (62839263/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (20810701/400000000) := imul_nn (62839263/1250000000) (20810701/400000000) hp15 hs15 (by norm_num)
  have hS15 : (480403169/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (460493657/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-656267651/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-486680603/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp130 rp131 h1 h2
  have hx16r : (63574073106575527639/1638400000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79476948870209537709/2048000000000000000) := imul_nn (63574073106575527639/1638400000000000000) (79476948870209537709/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1156513/1048576) (1161823/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (283/256) (2655/1048576) (by norm_num) hx16
  have hc16r : (1116128363/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (901956723/2000000000) := cos_encl2 _ (283/256) (isub (1116128363/2500000000) (901956723/2000000000) (imul_nn (4487141341/10000000000) (2243577863/5000000000) pt271.1 hd16.1 (by norm_num)) (imul_px (-22627889/10000000000) (22627889/10000000000) pt271.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8925356097/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8948107751/10000000000) := sin_encl2 _ (283/256) (iadd (8925356097/10000000000) (8948107751/10000000000) (imul_nn (11170897/12500000) (1117093281/1250000000) pt271.2 hd16.1 (by norm_num)) (imul_px (-11361503/10000000000) (11361503/10000000000) pt271.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1116128363/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (901956723/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8925356097/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8948107751/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1092211311/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1784483/16000000) := imul_nn (1092211311/10000000000) (1784483/16000000) hp16 hc16 (by norm_num)
  have hi16 : (1091762293/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2212931307/10000000000) := imul_nn (1091762293/5000000000) (2212931307/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (3013823987/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (42722127/125000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (217747321/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1239570101/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp133 rp134 h1 h2
  have hx17r : (32482082686257725521/819200000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324859075242932404371/8192000000000000000) := imul_nn (32482082686257725521/819200000000000000) (324859075242932404371/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1023231/524288) (1025793/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (2001/1024) (1281/524288) (by norm_num) hx17
  have hc17r : (-940634761/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3717207657/10000000000) := cos_encl2 _ (2001/1024) (isub (-940634761/2500000000) (-3717207657/10000000000) (imul_py (-3739878933/10000000000) (-467483471/1250000000) pt272.1 hd17.1 (by norm_num)) (imul_px (-22660111/10000000000) (22660111/10000000000) pt272.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4632585237/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4641736777/5000000000) := sin_encl2 _ (2001/1024) (iadd (4632585237/5000000000) (4641736777/5000000000) (imul_nn (2318577043/2500000000) (579645991/625000000) pt272.2 hd17.1 (by norm_num)) (imul_nx (-4568849/5000000000) (4568849/5000000000) pt272.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-940634761/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3717207657/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4632585237/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4641736777/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-180501321/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2755683/31250000) := imul_px (-180501321/2000000000) (-2755683/31250000) hp17 hc17 (by norm_num)
  have hi17 : (2197939969/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1113396579/5000000000) := imul_nn (2197939969/10000000000) (1113396579/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (1055658691/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (6339879/25000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (3068929253/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3466363259/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp136 rp137 h1 h2
  have hx18r : (16568694805664634677/409600000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16570645806611739833/409600000000000000) := imul_nn (16568694805664634677/409600000000000000) (16570645806611739833/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1442735/524288) (1445457/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5641/2048) (1361/524288) (by norm_num) hx18
  have hc18r : (-92695087/100000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9249873487/10000000000) := cos_encl2 _ (5641/2048) (isub (-92695087/100000000) (-9249873487/10000000000) (imul_py (-4629853347/5000000000) (-9259675493/10000000000) pt273.1 hd18.1 (by norm_num)) (imul_px (-4901003/5000000000) (4901003/5000000000) pt273.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (3751904431/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3799991729/10000000000) := sin_encl2 _ (5641/2048) (iadd (3751904431/10000000000) (3799991729/10000000000) (imul_nn (1887970859/5000000000) (1887977221/5000000000) pt273.2 hd18.1 (by norm_num)) (imul_nx (-24037287/10000000000) (24037287/10000000000) pt273.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-92695087/100000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9249873487/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (3751904431/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3799991729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-2160316359/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2131534971/10000000000) := imul_px (-2160316359/10000000000) (-2131534971/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (432293237/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (442805793/5000000000) := imul_nn (432293237/5000000000) (442805793/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (-48998977/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (404416629/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3933515727/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (870394969/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp139 rp140 h1 h2
  have hx19r : (135029027145550618641/3276800000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42201539723788239137/1024000000000000000) := imul_nn (135029027145550618641/3276800000000000000) (42201539723788239137/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1839279/524288) (1842001/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3595/1024) (1361/524288) (by norm_num) hx19
  have hc19r : (-1867142419/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4658473741/5000000000) := cos_encl2 _ (3595/1024) (isub (-1867142419/2000000000) (-4658473741/5000000000) (imul_py (-9326345501/10000000000) (-2331578519/2500000000) pt274.1 hd19.1 (by norm_num)) (imul_nx (-4683297/5000000000) (4683297/5000000000) pt274.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-45405427/125000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3584001451/10000000000) := sin_encl2 _ (3595/1024) (iadd (-45405427/125000000) (-3584001451/10000000000) (imul_py (-721644777/2000000000) (-1804105863/5000000000) pt274.2 hd19.1 (by norm_num)) (imul_nx (-968411/400000000) (968411/400000000) pt274.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1867142419/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4658473741/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-45405427/125000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3584001451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-42345359/200000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1044422641/5000000000) := imul_px (-42345359/200000000) (-1044422641/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-823808227/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-100440951/1250000000) := imul_px (-823808227/10000000000) (-100440951/1250000000) hp19 hs19 (by norm_num)
  have hS19 : (-2166266927/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1684428653/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1243883/4000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3548447237/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp142 rp143 h1 h2
  have hx20r : (137381286332869274091/3276800000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343493658218076898307/8192000000000000000) := imul_nn (137381286332869274091/3276800000000000000) (343493658218076898307/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4431623/1048576) (4437241/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8661/2048) (2809/1048576) (by norm_num) hx20
  have hc20r : (-2335755059/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4624054557/10000000000) := cos_encl2 _ (8661/2048) (isub (-2335755059/5000000000) (-4624054557/10000000000) (imul_py (-4647790677/10000000000) (-2323886999/5000000000) pt275.1 hd20.1 (by norm_num)) (imul_nx (-23719441/10000000000) (23719441/10000000000) pt275.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1773343541/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8841784267/10000000000) := sin_encl2 _ (8661/2048) (iadd (-1773343541/2000000000) (-8841784267/10000000000) (imul_py (-1106783359/1250000000) (-88542351/100000000) pt275.2 hd20.1 (by norm_num)) (imul_nx (-12450833/10000000000) (12450833/10000000000) pt275.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2335755059/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4624054557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1773343541/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8841784267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-206485941/2000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-505025587/5000000000) := imul_px (-206485941/2000000000) (-505025587/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1959593903/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1931347147/10000000000) := imul_px (-1959593903/10000000000) (-1931347147/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-399837079/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2694479827/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1150113597/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (161710009/1000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp145 rp146 h1 h2
  have hx21r : (139618754471515256179/3276800000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2181799920199426597/51200000000000000) := imul_nn (139618754471515256179/3276800000000000000) (2181799920199426597/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5147529/1048576) (5152887/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (10059/2048) (2679/1048576) (by norm_num) hx21
  have hc21r : (977058457/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2004210471/10000000000) := cos_encl2 _ (10059/2048) (isub (977058457/5000000000) (2004210471/10000000000) (imul_nn (989580231/5000000000) (1979166923/10000000000) pt276.1 hd21.1 (by norm_num)) (imul_nx (-6260887/2500000000) (6260887/2500000000) pt276.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4903622503/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9797099891/10000000000) := sin_encl2 _ (10059/2048) (iadd (-4903622503/5000000000) (-9797099891/10000000000) (imul_py (-1960437689/2000000000) (-2450539113/2500000000) pt276.2 hd21.1 (by norm_num)) (imul_px (-5056561/10000000000) (5056561/10000000000) pt276.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (977058457/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (2004210471/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4903622503/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9797099891/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (208199991/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (21609219/500000000) := imul_nn (208199991/5000000000) (21609219/500000000) hp21 hc21 (by norm_num)
  have hi21 : (-105740843/500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-83506001/400000000) := imul_px (-105740843/500000000) (-83506001/400000000) hp21 hs21 (by norm_num)
  have hS21 : (-55645933/200000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2262295447/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-964703263/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-94109987/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp148 rp149 h1 h2
  have hx22r : (141752115868515768407/3276800000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354422018744620721793/8192000000000000000) := imul_nn (141752115868515768407/3276800000000000000) (354422018744620721793/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (364393/65536) (364759/65536) hx22r (by norm_num)
  have hd22 := dtrig _ (11393/2048) (183/65536) (by norm_num) hx22
  have hc22r : (46864451/62500000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7535174507/10000000000) := cos_encl2 _ (11393/2048) (isub (46864451/62500000) (7535174507/10000000000) (imul_nn (187918217/250000000) (7516757987/10000000000) pt277.1 hd22.1 (by norm_num)) (imul_nx (-460413/250000000) (460413/250000000) pt277.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6616317327/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6574312647/10000000000) := sin_encl2 _ (11393/2048) (iadd (-6616317327/10000000000) (-6574312647/10000000000) (imul_py (-1648831961/2500000000) (-659530213/1000000000) pt277.2 hd22.1 (by norm_num)) (imul_px (-20989483/10000000000) (20989483/10000000000) pt277.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (46864451/62500000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7535174507/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6616317327/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6574312647/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1560501711/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (793612489/5000000000) := imul_nn (1560501711/10000000000) (793612489/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-348418743/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-684102363/5000000000) := imul_px (-348418743/2500000000) (-684102363/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1221794939/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-675070469/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-471675647/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1838754661/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (863927/4194304) := rpow_mid 23 (by norm_num) rp151 rp152 h1 h2
  have hx23r : (71895314624125799477/1638400000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359518902292755119067/8192000000000000000) := imul_nn (71895314624125799477/1638400000000000000) (359518902292755119067/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6482613/1048576) (6488395/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12667/2048) (2891/1048576) (by norm_num) hx23
  have hc23r : (9949155449/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1990919089/2000000000) := cos_encl2 _ (12667/2048) (isub (9949155449/10000000000) (1990919089/2000000000) (imul_nn (4975928267/5000000000) (248797359/250000000) pt278.1 hd23.1 (by norm_num)) (imul_nx (-540217/2000000000) (540217/2000000000) pt278.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1007131241/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-14878927/156250000) := sin_encl2 _ (12667/2048) (iadd (-1007131241/10000000000) (-14878927/156250000) (imul_py (-979693147/10000000000) (-489844711/5000000000) pt278.2 hd23.1 (by norm_num)) (imul_px (-13719047/5000000000) (13719047/5000000000) pt278.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9949155449/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (1990919089/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1007131241/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-14878927/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (253042543/1250000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (2050410219/10000000000) := imul_nn (253042543/1250000000) (2050410219/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-41489023/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-193753207/10000000000) := imul_px (-41489023/2000000000) (-193753207/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (160509081/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (5501359/40000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-51316467/200000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-508126967/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1691193/8388608) := rpow_mid 24 (by norm_num) rp154 rp155 h1 h2
  have hx24r : (145742370605883118859/3276800000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (364398830241628687223/8192000000000000000) := imul_nn (145742370605883118859/3276800000000000000) (364398830241628687223/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (129693/262144) (131171/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (1019/2048) (739/262144) (by norm_num) hx24
  have hc24r : (8774014399/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (27502997/31250000) := cos_encl2 _ (1019/2048) (isub (8774014399/10000000000) (27502997/31250000) (imul_nn (439373463/500000000) (8787504179/10000000000) pt279.1 hd24.1 (by norm_num)) (imul_px (-13454861/10000000000) (13454861/10000000000) pt279.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1187006071/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4797588277/10000000000) := sin_encl2 _ (1019/2048) (iadd (1187006071/2500000000) (4797588277/10000000000) (imul_nn (4772796797/10000000000) (1193203941/2500000000) pt279.2 hd24.1 (by norm_num)) (imul_px (-24772513/10000000000) (24772513/10000000000) pt279.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (8774014399/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (27502997/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1187006071/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4797588277/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1747066973/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (177432541/1000000000) := imul_nn (1747066973/10000000000) (177432541/1000000000) hp24 hc24 (by norm_num)
  have hi24 : (4727093/50000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (48361109/500000000) := imul_nn (4727093/50000000) (48361109/500000000) hp24 hs24 (by norm_num)
  have hS24 : (1274806189/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (78741629/250000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-6481619/40000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-133160711/1250000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3313519/16777216) := rpow_mid 25 (by norm_num) rp157 rp158 h1 h2
  have hx25r : (18451803306573436613/409600000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (369079520955315760439/8192000000000000000) := imul_nn (18451803306573436613/409600000000000000) (369079520955315760439/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (558915/524288) (561853/524288) hx25r (by norm_num)
  have hd25 := dtrig _ (2189/2048) (1469/524288) (by norm_num) hx25
  have hc25r : (4786765857/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4835910187/10000000000) := cos_encl2 _ (2189/2048) (isub (4786765857/10000000000) (4835910187/10000000000) (imul_nn (2405664289/5000000000) (2405673733/5000000000) pt280.1 hd25.1 (by norm_num)) (imul_px (-24562721/10000000000) (24562721/10000000000) pt280.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (4376475617/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8779947431/10000000000) := sin_encl2 _ (2189/2048) (iadd (4376475617/5000000000) (8779947431/10000000000) (imul_nn (4383216063/5000000000) (8766466539/10000000000) pt280.2 hd25.1 (by norm_num)) (imul_px (-3370223/2500000000) (3370223/2500000000) pt280.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (4786765857/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (4835910187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (4376475617/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8779947431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (116697207/1250000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (955097693/10000000000) := imul_nn (116697207/1250000000) (955097693/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (85355749/500000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (867024739/5000000000) := imul_nn (85355749/500000000) (867024739/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (1741595017/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4104762853/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (8671023/1000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (66876379/1000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3248675/16777216) := rpow_mid 26 (by norm_num) rp160 rp161 h1 h2
  have hx26r : (149413049137083806283/3276800000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373576607146184227841/8192000000000000000) := imul_nn (149413049137083806283/3276800000000000000) (373576607146184227841/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1693389/1048576) (1699123/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3313/2048) (2867/1048576) (by norm_num) hx26
  have hc26r : (-247967329/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-441309297/10000000000) := cos_encl2 _ (3313/2048) (isub (-247967329/5000000000) (-441309297/10000000000) (imul_py (-234311427/5000000000) (-468621101/10000000000) pt281.1 hd26.1 (by norm_num)) (imul_px (-6827951/2500000000) (6827951/2500000000) pt281.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (2496923739/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9990294899/10000000000) := sin_encl2 _ (3313/2048) (iadd (2496923739/2500000000) (9990294899/10000000000) (imul_nn (4994488129/5000000000) (9989013597/10000000000) pt281.2 hd26.1 (by norm_num)) (imul_nx (-640651/5000000000) (640651/5000000000) pt281.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-247967329/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-441309297/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (2496923739/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9990294899/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-96030863/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-84372637/10000000000) := imul_px (-96030863/10000000000) (-84372637/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (1909518271/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (120905121/625000000) := imul_nn (1909518271/10000000000) (120905121/625000000) hp26 hs26 (by norm_num)
  have hS26 : (3387159171/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (502548777/1250000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1996228501/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1301622863/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3187477/16777216) := rpow_mid 27 (by norm_num) rp163 rp164 h1 h2
  have hx27r : (18892972854756148357/409600000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (377903950893025562369/8192000000000000000) := imul_nn (18892972854756148357/409600000000000000) (377903950893025562369/8192000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (280903/131072) (281657/131072) hx27r (by norm_num)
  have hd27 := dtrig _ (4395/2048) (377/131072) (by norm_num) hx27
  have hc27r : (-2732079319/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2707933657/5000000000) := cos_encl2 _ (4395/2048) (isub (-2732079319/5000000000) (-2707933657/5000000000) (imul_py (-1360006057/2500000000) (-1360000431/2500000000) pt282.1 hd27.1 (by norm_num)) (imul_px (-2413441/1000000000) (2413441/1000000000) pt282.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (4187577351/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4203241749/5000000000) := sin_encl2 _ (4395/2048) (iadd (4187577351/5000000000) (4203241749/5000000000) (imul_nn (1678160349/2000000000) (1678167291/2000000000) pt282.2 hd27.1 (by norm_num)) (imul_nx (-15647043/10000000000) (15647043/10000000000) pt282.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-2732079319/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-2707933657/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (4187577351/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (4203241749/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-207625389/2000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-101578857/1000000000) := imul_px (-207625389/2000000000) (-101578857/1000000000) hp27 hc27 (by norm_num)
  have hi27 : (392706557/2500000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (798567319/5000000000) := imul_nn (392706557/2500000000) (798567319/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (1174516113/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (1502300823/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3567054729/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (1050095091/2500000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (782399/4194304) := rpow_mid 28 (by norm_num) rp166 rp167 h1 h2
  have hx28r : (76405783316040648811/1638400000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (47759237667662782593/1024000000000000000) := imul_nn (76405783316040648811/1638400000000000000) (47759237667662782593/1024000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (21725/8192) (21771/8192) hx28r (by norm_num)
  have hd28 := dtrig _ (5437/2048) (23/8192) (by norm_num) hx28
  have hc28r : (-8851442561/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1765027857/2000000000) := cos_encl2 _ (5437/2048) (isub (-8851442561/10000000000) (-1765027857/2000000000) (imul_py (-8838308341/10000000000) (-1767654701/2000000000) pt283.1 hd28.1 (by norm_num)) (imul_px (-656711/500000000) (656711/500000000) pt283.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (4653233421/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2351440517/5000000000) := sin_encl2 _ (5437/2048) (iadd (4653233421/10000000000) (2351440517/5000000000) (imul_nn (584756001/1250000000) (4678066447/10000000000) pt283.2 hd28.1 (by norm_num)) (imul_nx (-24814587/10000000000) (24814587/10000000000) pt283.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-8851442561/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1765027857/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (4653233421/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (2351440517/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-825567223/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1624936189/10000000000) := imul_px (-825567223/5000000000) (-1624936189/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (171356103/2000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (54829261/625000000) := imul_nn (171356103/2000000000) (54829261/625000000) hp28 hs28 (by norm_num)
  have hS28 : (34894889/500000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (1379665457/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (1105958811/2500000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (253882427/500000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3074743/16777216) := rpow_mid 29 (by norm_num) rp169 rp170 h1 h2
  have hx29r : (19302602433413291069/409600000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (3088780057297459239/65536000000000000) := imul_nn (19302602433413291069/409600000000000000) (3088780057297459239/65536000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (3295875/1048576) (3301757/1048576) hx29r (by norm_num)
  have hd29 := dtrig _ (6443/2048) (2941/1048576) (by norm_num) hx29
  have hc29r : (-2000005311/2000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9999740209/10000000000) := cos_encl2 _ (6443/2048) (isub (-2000005311/2000000000) (-9999740209/10000000000) (imul_py (-9999903049/10000000000) (-1999972743/2000000000) pt284.1 hd29.1 (by norm_num)) (imul_nx (-61753/5000000000) (61753/5000000000) pt284.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (-1441631/200000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3197359/2000000000) := sin_encl2 _ (6443/2048) (iadd (-1441631/200000000) (-3197359/2000000000) (imul_py (-2201713/500000000) (-8806817/2000000000) pt284.2 hd29.1 (by norm_num)) (imul_nx (-2804729/1000000000) (2804729/1000000000) pt284.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-2000005311/2000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9999740209/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (-1441631/200000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3197359/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-183269451/1000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1808691123/10000000000) := imul_px (-183269451/1000000000) (-1808691123/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-1651289/1250000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-361449/1250000000) := imul_px (-1651289/1250000000) (-361449/1250000000) hp29 hs29 (by norm_num)
  have hS29 : (-113479673/1000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-214512833/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (1102656233/2500000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (1268689237/2500000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (745691/4194304) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1511331/8388608) := rpow_mid 30 (by norm_num) rp172 rp173 h1 h2
  have hx30r : (155975510725601383531/3276800000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (389984692978867778677/8192000000000000000) := imul_nn (155975510725601383531/3276800000000000000) (389984692978867778677/8192000000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (3793377/1048576) (3799583/1048576) hx30r (by norm_num)
  have hd30 := dtrig _ (7415/2048) (3103/1048576) (by norm_num) hx30
  have hc30r : (-8888142809/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2215206343/2500000000) := cos_encl2 _ (7415/2048) (isub (-8888142809/10000000000) (-2215206343/2500000000) (imul_py (-55465647/62500000) (-8874464661/10000000000) pt285.1 hd30.1 (by norm_num)) (imul_nx (-13639289/10000000000) (13639289/10000000000) pt285.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-927059023/2000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2291375579/5000000000) := sin_encl2 _ (7415/2048) (iadd (-927059023/2000000000) (-2291375579/5000000000) (imul_py (-1152258307/2500000000) (-921802609/2000000000) pt285.2 hd30.1 (by norm_num)) (imul_nx (-26261887/10000000000) (26261887/10000000000) pt285.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-8888142809/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-2215206343/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-927059023/2000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-2291375579/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-1601329537/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-315067183/2000000000) := imul_px (-1601329537/10000000000) (-315067183/2000000000) hp30 hc30 (by norm_num)
  have hi30 : (-83511653/1000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-162950339/2000000000) := imul_px (-83511653/1000000000) (-162950339/2000000000) hp30 hs30 (by norm_num)
  have hS30 : (-2736126267/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-2004361581/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (1787754201/5000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (4260005253/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2933509/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2973129/16777216) := rpow_mid 31 (by norm_num) rp175 rp176 h1 h2
  have hx31r : (157479219210440881941/3276800000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (12304512714174210929/256000000000000000) := imul_nn (157479219210440881941/3276800000000000000) (12304512714174210929/256000000000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (4274563/1048576) (4280957/1048576) hx31r (by norm_num)
  have hd31 := dtrig _ (8355/2048) (3197/1048576) (by norm_num) hx31
  have hc31r : (-2969313907/5000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-235577169/400000000) := cos_encl2 _ (8355/2048) (isub (-2969313907/5000000000) (-235577169/400000000) (imul_py (-739255283/1250000000) (-236560591/400000000) pt286.1 hd31.1 (by norm_num)) (imul_nx (-491711/200000000) (491711/200000000) pt286.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-2020445947/2500000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8045683697/10000000000) := sin_encl2 _ (8355/2048) (iadd (-2020445947/2500000000) (-8045683697/10000000000) (imul_py (-8063752483/10000000000) (-4031857501/5000000000) pt286.2 hd31.1 (by norm_num)) (imul_nx (-3606261/2000000000) (3606261/2000000000) pt286.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-2969313907/5000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-235577169/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-2020445947/2500000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-8045683697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-526198941/5000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-1029771187/10000000000) := imul_px (-526198941/5000000000) (-1029771187/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-1432191477/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-351698481/2500000000) := imul_px (-1432191477/10000000000) (-351698481/2500000000) hp31 hs31 (by norm_num)
  have hS31 : (-3788524149/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-94816649/312500000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (85732677/400000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (2853211329/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have e1 := imul_nx (1493362221/10000000000) (1879463153/10000000000) hM hS31 (by norm_num)
  have e2 := imul_nn (29995840717/10000000000) (4991944339/1250000000) hT hI31 (by norm_num)
  have e3 := icmul (-16312167171/5000000000) (-31922906797/10000000000) (((31:ℕ)):ℝ) (by positivity) hr31 (by norm_num)
  have hPR : (-283782851/2500000000) ≤ PRe 31 σ t ∧ PRe 31 σ t ≤ (2473027767/2500000000) := iadd (-283782851/2500000000) (2473027767/2500000000) (iadd (15744601469/5000000000) (8363003573/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-6628356437/1250000000) (-42462858461/10000000000) hT hS31 (by norm_num)
  have f2 := imul_py (-353865077/2500000000) (-1054913799/10000000000) hM hI31 (by norm_num)
  have f3 := icmul (-44397935787/10000000000) (-10902652911/2500000000) (((31:ℕ)):ℝ) (by positivity) hi31 (by norm_num)
  have hPI : (-8361326053/10000000000) ≤ PIm 31 σ t ∧ PIm 31 σ t ≤ (1675268817/5000000000) := isub (-8361326053/10000000000) (1675268817/5000000000) (isub (-51971937697/10000000000) (-41047398153/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (129/256) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (1/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (253420253/5000000000) (130522003/2500000000) hM hr31 (by norm_num)
  have u2 := imul_px (-20045960321/10000000000) (-19688159961/10000000000) hT hi31 (by norm_num)
  have hY := iadd (-3907823963/2000000000) (-19166071949/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1841262719/1250000000) (-7205852793/5000000000) hT hr31 (by norm_num)
  have v2 := imul_nx (43275399/625000000) (710501241/10000000000) hM hi31 (by norm_num)
  have hYI := isub (-15440602993/10000000000) (-1510411197/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-100769043/400000000) (-1240081787/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-980798241571/5000000000) (-980548065323/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1093363761/10000000000) (273373127/1250000000) hT h2s (by norm_num)
  have g1 := imul_nx (201948029027/10000000000) (10321899921/500000000) hw hr31 (by norm_num)
  have g2 := imul_px (-313218131/10000000000) (-153813749/10000000000) hwi hi31 (by norm_num)
  have hZ := iadd (12602175681/625000000) (206284184671/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2876973/125000000) (-112591449/10000000000) hwi hr31 (by norm_num)
  have g4 := imul_nx (275885812097/10000000000) (280938176447/10000000000) hw hi31 (by norm_num)
  have hZI := isub (-281168334287/10000000000) (-137999201773/5000000000) g3 g4 (by norm_num)
  have hPR2 : (8989933631/10000000000) ≤ PRe2 31 σ t ∧ PRe2 31 σ t ≤ (4043239671/2000000000) := PRe2_encl 31 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-391274731/2500000000) ≤ PIm2 31 σ t ∧ PIm2 31 σ t ≤ (10328907939/10000000000) := PIm2_encl 31 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8989933631/10000000000)^2 ≤ PRe2 31 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 31 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 31 σ t (129/256) (65/128) (114661/8192) (2973129/16777216) (8989933631/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp31.2 hdR hdI (by norm_num)

end RB2_H_c53
end EM

#print axioms EM.RB2_H_c53.tile0
#print axioms EM.RB2_H_c53.tile1
#print axioms EM.RB2_H_c53.tile2
#print axioms EM.RB2_H_c53.tile3
#print axioms EM.RB2_H_c53.tile4
#print axioms EM.RB2_H_c53.tile5
#print axioms EM.RB2_H_c53.tile6
#print axioms EM.RB2_H_c53.tile7
#print axioms EM.RB2_H_c53.tile8
#print axioms EM.RB2_H_c53.tile9
