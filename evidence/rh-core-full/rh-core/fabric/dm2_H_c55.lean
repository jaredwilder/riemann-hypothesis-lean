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
namespace RB2_H_c55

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

theorem pt0 : ((-4806907781/5000000000) ≤ Real.cos (7005/2048) ∧ Real.cos (7005/2048) ≤ (-9613815561/10000000000)) ∧ ((-1376095051/5000000000) ≤ Real.sin (7005/2048) ∧ Real.sin (7005/2048) ≤ (-2752190101/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (131/256) 131 256 (2941827/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 130 256 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-236662783/250000000) ≤ Real.cos (2881/1024) ∧ Real.cos (2881/1024) ≤ (-9466511319/10000000000)) ∧ ((201412623/625000000) ≤ Real.sin (2881/1024) ∧ Real.sin (2881/1024) ≤ (3222601969/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (131/256) 131 256 (4781211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 130 256 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1060648027/1250000000) ≤ Real.cos (571/1024) ∧ Real.cos (571/1024) ≤ (8485184217/10000000000)) ∧ ((5291658417/10000000000) ≤ Real.sin (571/1024) ∧ Real.sin (571/1024) ≤ (2645829209/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (131/256) 131 256 (2063357/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 130 256 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-4289674887/5000000000) ≤ Real.cos (7539/2048) ∧ Real.cos (7539/2048) ≤ (-8579349773/10000000000)) ∧ ((-5137582843/10000000000) ≤ Real.sin (7539/2048) ∧ Real.sin (7539/2048) ≤ (-2568791421/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (131/256) 131 256 (1840703/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 130 256 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9987608897/10000000000) ≤ Real.cos (6383/1024) ∧ Real.cos (6383/1024) ≤ (4993804449/5000000000)) ∧ ((-248831521/5000000000) ≤ Real.sin (6383/1024) ∧ Real.sin (6383/1024) ≤ (-497663041/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (131/256) 131 256 (6706951/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 130 256 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-5120778251/10000000000) ≤ Real.cos (2159/1024) ∧ Real.cos (2159/1024) ≤ (-20483113/40000000)) ∧ ((1717878111/2000000000) ≤ Real.sin (2159/1024) ∧ Real.sin (2159/1024) ≤ (2147347639/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (131/256) 131 256 (6198223/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 130 256 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-3352379063/5000000000) ≤ Real.cos (4073/1024) ∧ Real.cos (4073/1024) ≤ (-10727613/16000000)) ∧ ((-3709656941/5000000000) ≤ Real.sin (4073/1024) ∧ Real.sin (4073/1024) ≤ (-7419313881/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (131/256) 131 256 (5788841/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 130 256 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((7919987187/10000000000) ≤ Real.cos (11523/2048) ∧ Real.cos (11523/2048) ≤ (1979996797/2500000000)) ∧ ((-6105227511/10000000000) ≤ Real.sin (11523/2048) ∧ Real.sin (11523/2048) ≤ (-610522751/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (131/256) 131 256 (1362561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 130 256 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((6834198247/10000000000) ≤ Real.cos (419/512) ∧ Real.cos (419/512) ≤ (854274781/1250000000)) ∧ ((730025577/1000000000) ≤ Real.sin (419/512) ∧ Real.sin (419/512) ≤ (7300255771/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (131/256) 131 256 (5164175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 130 256 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-5497255909/10000000000) ≤ Real.cos (4409/2048) ∧ Real.cos (4409/2048) ≤ (-1374313977/2500000000)) ∧ ((8353453027/10000000000) ≤ Real.sin (4409/2048) ∧ Real.sin (4409/2048) ≤ (2088363257/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (131/256) 131 256 (4918351/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 130 256 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-1947781953/2000000000) ≤ Real.cos (6903/2048) ∧ Real.cos (6903/2048) ≤ (-2434727441/2500000000)) ∧ ((-7094257/31250000) ≤ Real.sin (6903/2048) ∧ Real.sin (6903/2048) ≤ (-2270162239/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (131/256) 131 256 (4704163/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 130 256 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-438758241/2000000000) ≤ Real.cos (4599/1024) ∧ Real.cos (4599/1024) ≤ (-548447801/2500000000)) ∧ ((-2439099221/2500000000) ≤ Real.sin (4599/1024) ∧ Real.sin (4599/1024) ≤ (-9756396883/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (131/256) 131 256 (282211/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 130 256 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((7286985329/10000000000) ≤ Real.cos (11323/2048) ∧ Real.cos (11323/2048) ≤ (728698533/1000000000)) ∧ ((-3424173069/5000000000) ≤ Real.sin (11323/2048) ∧ Real.sin (11323/2048) ≤ (-6848346137/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (131/256) 131 256 (1086837/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 130 256 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((391093081/400000000) ≤ Real.cos (433/2048) ∧ Real.cos (433/2048) ≤ (4888663513/5000000000)) ∧ ((131158841/625000000) ≤ Real.sin (433/2048) ∧ Real.sin (433/2048) ≤ (2098541457/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (131/256) 131 256 (4196543/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 130 256 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((2202027273/5000000000) ≤ Real.cos (2283/2048) ∧ Real.cos (2283/2048) ≤ (4404054547/10000000000)) ∧ ((179559799/200000000) ≤ Real.sin (2283/2048) ∧ Real.sin (2283/2048) ≤ (8977989951/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (131/256) 131 256 (4060213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 130 256 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-1912878979/5000000000) ≤ Real.cos (4021/2048) ∧ Real.cos (4021/2048) ≤ (-3825757957/10000000000)) ∧ ((9239241097/10000000000) ≤ Real.sin (4021/2048) ∧ Real.sin (4021/2048) ≤ (4619620549/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (131/256) 131 256 (984047/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1989999/8388608) :=
  rpow_hi 17 (by norm_num) (65/128) 130 256 (1989999/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-1858867707/2000000000) ≤ Real.cos (1415/512) ∧ Real.cos (1415/512) ≤ (-4647169267/5000000000)) ∧ ((230617981/625000000) ≤ Real.sin (1415/512) ∧ Real.sin (1415/512) ≤ (3689887697/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (131/256) 131 256 (1911363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (483267/2097152) :=
  rpow_hi 18 (by norm_num) (65/128) 130 256 (483267/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9290664789/10000000000) ≤ Real.cos (3605/1024) ∧ Real.cos (3605/1024) ≤ (-2322666197/2500000000)) ∧ ((-1849563989/5000000000) ≤ Real.sin (3605/1024) ∧ Real.sin (3605/1024) ≤ (-3699127977/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (131/256) 131 256 (3718411/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3761431/16777216) :=
  rpow_hi 19 (by norm_num) (65/128) 130 256 (3761431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-228055149/500000000) ≤ Real.cos (8681/2048) ∧ Real.cos (8681/2048) ≤ (-4561102979/10000000000)) ∧ ((-889923253/1000000000) ≤ Real.sin (8681/2048) ∧ Real.sin (8681/2048) ≤ (-8899232529/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (131/256) 131 256 (3622081/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3664721/16777216) :=
  rpow_hi 20 (by norm_num) (65/128) 130 256 (3664721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((519892959/2500000000) ≤ Real.cos (315/64) ∧ Real.cos (315/64) ≤ (2079571837/10000000000)) ∧ ((-9781379299/10000000000) ≤ Real.sin (315/64) ∧ Real.sin (315/64) ≤ (-4890689649/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (131/256) 131 256 (3532769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1787519/8388608) :=
  rpow_hi 21 (by norm_num) (65/128) 130 256 (1787519/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((7580806037/10000000000) ≤ Real.cos (11413/2048) ∧ Real.cos (11413/2048) ≤ (3790403019/5000000000)) ∧ ((-1630402171/2500000000) ≤ Real.sin (11413/2048) ∧ Real.sin (11413/2048) ≤ (-6521608683/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (131/256) 131 256 (3449663/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1745787/8388608) :=
  rpow_hi 22 (by norm_num) (65/128) 130 256 (1745787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((1992283337/2000000000) ≤ Real.cos (793/128) ∧ Real.cos (793/128) ≤ (4980708343/5000000000)) ∧ ((-21939941/250000000) ≤ Real.sin (793/128) ∧ Real.sin (793/128) ≤ (-877597639/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (131/256) 131 256 (210755/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3413641/16777216) :=
  rpow_hi 23 (by norm_num) (65/128) 130 256 (3413641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((1092262883/1250000000) ≤ Real.cos (65/128) ∧ Real.cos (65/128) ≤ (1747620613/2000000000)) ∧ ((4862669517/10000000000) ≤ Real.sin (65/128) ∧ Real.sin (65/128) ≤ (2431334759/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (131/256) 131 256 (3299435/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (208791/1048576) :=
  rpow_hi 24 (by norm_num) (65/128) 130 256 (208791/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((2360602789/5000000000) ≤ Real.cos (1105/1024) ∧ Real.cos (1105/1024) ≤ (4721205579/10000000000)) ∧ ((8815339919/10000000000) ≤ Real.sin (1105/1024) ∧ Real.sin (1105/1024) ≤ (110191749/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (131/256) 131 256 (3231227/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3272117/16777216) :=
  rpow_hi 25 (by norm_num) (65/128) 130 256 (3272117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-575897609/10000000000) ≤ Real.cos (3335/2048) ∧ Real.cos (3335/2048) ≤ (-71987201/1250000000)) ∧ ((2495850831/2500000000) ≤ Real.sin (3335/2048) ∧ Real.sin (3335/2048) ≤ (399336133/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (131/256) 131 256 (3167023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (400949/2097152) :=
  rpow_hi 26 (by norm_num) (65/128) 130 256 (400949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-5529844561/10000000000) ≤ Real.cos (4417/2048) ∧ Real.cos (4417/2048) ≤ (-69123057/125000000)) ∧ ((4165957847/5000000000) ≤ Real.sin (4417/2048) ∧ Real.sin (4417/2048) ≤ (1666383139/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (1553223/8388608) ≤ (((27:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (131/256) 131 256 (1553223/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((27:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (196669/1048576) :=
  rpow_hi 27 (by norm_num) (65/128) 130 256 (196669/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-8890286763/10000000000) ≤ Real.cos (1365/512) ∧ Real.cos (1365/512) ≤ (-4445143381/5000000000)) ∧ ((4578515183/10000000000) ≤ Real.sin (1365/512) ∧ Real.sin (1365/512) ≤ (286157199/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (1524585/8388608) ≤ (((28:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (131/256) 131 256 (1524585/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((28:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (772281/4194304) :=
  rpow_hi 28 (by norm_num) (65/128) 130 256 (772281/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-999877793/1000000000) ≤ Real.cos (3233/1024) ∧ Real.cos (3233/1024) ≤ (-9998777929/10000000000)) ∧ ((-156332721/10000000000) ≤ Real.sin (3233/1024) ∧ Real.sin (3233/1024) ≤ (-1954159/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (2994905/16777216) ≤ (((29:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (131/256) 131 256 (2994905/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((29:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (758641/4194304) :=
  rpow_hi 29 (by norm_num) (65/128) 130 256 (758641/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-1102772921/1250000000) ≤ Real.cos (3719/1024) ∧ Real.cos (3719/1024) ≤ (-8822183367/10000000000)) ∧ ((-4708405317/10000000000) ≤ Real.sin (3719/1024) ∧ Real.sin (3719/1024) ≤ (-1177101329/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (2943397/16777216) ≤ (((30:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (131/256) 131 256 (2943397/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((30:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2982769/16777216) :=
  rpow_hi 30 (by norm_num) (65/128) 130 256 (2982769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-2911555751/5000000000) ≤ Real.cos (4189/1024) ∧ Real.cos (4189/1024) ≤ (-5823111501/10000000000)) ∧ ((-1625932009/2000000000) ≤ Real.sin (4189/1024) ∧ Real.sin (4189/1024) ≤ (-2032415011/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (1447211/8388608) ≤ (((31:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (131/256) 131 256 (1447211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((31:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1466757/8388608) :=
  rpow_hi 31 (by norm_num) (65/128) 130 256 (1466757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-1763063307/10000000000) ≤ Real.cos (1161/256) ∧ Real.cos (1161/256) ≤ (-881531653/5000000000)) ∧ ((-9843353483/10000000000) ≤ Real.sin (1161/256) ∧ Real.sin (1161/256) ≤ (-4921676741/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (2847777/16777216) ≤ (((32:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 32 (by norm_num) (131/256) 131 256 (2847777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((32:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1443299/8388608) :=
  rpow_hi 32 (by norm_num) (65/128) 130 256 (1443299/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-9623166287/10000000000) ≤ Real.cos (3499/1024) ∧ Real.cos (3499/1024) ≤ (-4811583143/5000000000)) ∧ ((-42489287/156250000) ≤ Real.sin (3499/1024) ∧ Real.sin (3499/1024) ≤ (-2719314367/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 132 256 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((2:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (11767313/16777216) :=
  rpow_hi 2 (by norm_num) (131/256) 131 256 (11767313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-4724532979/5000000000) ≤ Real.cos (5751/2048) ∧ Real.cos (5751/2048) ≤ (-9449065957/10000000000)) ∧ ((3273400759/10000000000) ≤ Real.sin (5751/2048) ∧ Real.sin (5751/2048) ≤ (81835019/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 132 256 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((3:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (9562427/16777216) :=
  rpow_hi 3 (by norm_num) (131/256) 131 256 (9562427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((68169273/80000000) ≤ Real.cos (141/256) ∧ Real.cos (141/256) ≤ (4260579563/5000000000)) ∧ ((5233531041/10000000000) ≤ Real.sin (141/256) ∧ Real.sin (141/256) ≤ (2616765521/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 132 256 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((4:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (8253433/16777216) :=
  rpow_hi 4 (by norm_num) (131/256) 131 256 (8253433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-538701557/625000000) ≤ Real.cos (7523/2048) ∧ Real.cos (7523/2048) ≤ (-8619224911/10000000000)) ∧ ((-5070400569/10000000000) ≤ Real.sin (7523/2048) ∧ Real.sin (7523/2048) ≤ (-633800071/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 132 256 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((5:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (7362817/16777216) :=
  rpow_hi 5 (by norm_num) (131/256) 131 256 (7362817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((1996569841/2000000000) ≤ Real.cos (3187/512) ∧ Real.cos (3187/512) ≤ (4991424603/5000000000)) ∧ ((-585424409/10000000000) ≤ Real.sin (3187/512) ∧ Real.sin (3187/512) ≤ (-73178051/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 132 256 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((6:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1676739/4194304) :=
  rpow_hi 6 (by norm_num) (131/256) 131 256 (1676739/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-5036654641/10000000000) ≤ Real.cos (2149/1024) ∧ Real.cos (2149/1024) ≤ (-62958183/125000000)) ∧ ((8638987789/10000000000) ≤ Real.sin (2149/1024) ∧ Real.sin (2149/1024) ≤ (863898779/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 132 256 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((7:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1549557/4194304) :=
  rpow_hi 7 (by norm_num) (131/256) 131 256 (1549557/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-6780481267/10000000000) ≤ Real.cos (8125/2048) ∧ Real.cos (8125/2048) ≤ (-3390240633/5000000000)) ∧ ((-3675087543/5000000000) ≤ Real.sin (8125/2048) ∧ Real.sin (8125/2048) ≤ (-1470035017/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 132 256 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((8:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2894423/8388608) :=
  rpow_hi 8 (by norm_num) (131/256) 131 256 (2894423/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((981743499/1250000000) ≤ Real.cos (11501/2048) ∧ Real.cos (11501/2048) ≤ (7853947993/10000000000)) ∧ ((-618995161/1000000000) ≤ Real.sin (11501/2048) ∧ Real.sin (11501/2048) ≤ (-6189951609/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 132 256 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((9:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (5450249/16777216) :=
  rpow_hi 9 (by norm_num) (131/256) 131 256 (5450249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((3457875423/5000000000) ≤ Real.cos (1653/2048) ∧ Real.cos (1653/2048) ≤ (6915750847/10000000000)) ∧ ((1805761443/2500000000) ≤ Real.sin (1653/2048) ∧ Real.sin (1653/2048) ≤ (7223045773/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 132 256 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((10:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1291045/4194304) :=
  rpow_hi 10 (by norm_num) (131/256) 131 256 (1291045/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-5394878007/10000000000) ≤ Real.cos (137/64) ∧ Real.cos (137/64) ≤ (-2697439003/5000000000)) ∧ ((4209967081/5000000000) ≤ Real.sin (137/64) ∧ Real.sin (137/64) ≤ (8419934163/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 132 256 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((11:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1229589/4194304) :=
  rpow_hi 11 (by norm_num) (131/256) 131 256 (1229589/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-4882947711/5000000000) ≤ Real.cos (3439/1024) ∧ Real.cos (3439/1024) ≤ (-9765895421/10000000000)) ∧ ((-1075556439/5000000000) ≤ Real.sin (3439/1024) ∧ Real.sin (3439/1024) ≤ (-2151112877/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 132 256 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((12:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (588021/2097152) :=
  rpow_hi 12 (by norm_num) (131/256) 131 256 (588021/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((-5793679/25000000) ≤ Real.cos (2293/512) ∧ Real.cos (2293/512) ≤ (-2317471599/10000000000)) ∧ ((-4863880277/5000000000) ≤ Real.sin (2293/512) ∧ Real.sin (2293/512) ≤ (-9727760553/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 132 256 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((13:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4515381/16777216) :=
  rpow_hi 13 (by norm_num) (131/256) 131 256 (4515381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((57568551/80000000) ≤ Real.cos (353/64) ∧ Real.cos (353/64) ≤ (1799017219/2500000000)) ∧ ((-867977109/1250000000) ≤ Real.sin (353/64) ∧ Real.sin (353/64) ≤ (-6943816871/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 132 256 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((14:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4347353/16777216) :=
  rpow_hi 14 (by norm_num) (131/256) 131 256 (4347353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((1225637919/1250000000) ≤ Real.cos (405/2048) ∧ Real.cos (405/2048) ≤ (9805103353/10000000000)) ∧ ((19646751/100000000) ≤ Real.sin (405/2048) ∧ Real.sin (405/2048) ≤ (1964675101/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 132 256 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((15:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1049137/4194304) :=
  rpow_hi 15 (by norm_num) (131/256) 131 256 (1049137/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((2263192541/5000000000) ≤ Real.cos (2255/2048) ∧ Real.cos (2255/2048) ≤ (4526385083/10000000000)) ∧ ((557308817/625000000) ≤ Real.sin (2255/2048) ∧ Real.sin (2255/2048) ≤ (8916941073/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 132 256 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((16:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2030109/8388608) :=
  rpow_hi 16 (by norm_num) (131/256) 131 256 (2030109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((-1849543297/5000000000) ≤ Real.cos (3993/2048) ∧ Real.cos (3993/2048) ≤ (-3699086593/10000000000)) ∧ ((1858136253/2000000000) ≤ Real.sin (3993/2048) ∧ Real.sin (3993/2048) ≤ (4645340633/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 132 256 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((17:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3936193/16777216) :=
  rpow_hi 17 (by norm_num) (131/256) 131 256 (3936193/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((-4620579553/5000000000) ≤ Real.cos (5631/2048) ∧ Real.cos (5631/2048) ≤ (-1848231821/2000000000)) ∧ ((191056133/500000000) ≤ Real.sin (5631/2048) ∧ Real.sin (5631/2048) ≤ (3821122661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (33/64) 132 256 (118119/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((18:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3822731/16777216) :=
  rpow_hi 18 (by norm_num) (131/256) 131 256 (3822731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((-9343852533/10000000000) ≤ Real.cos (1795/512) ∧ Real.cos (1795/512) ≤ (-2335963133/2500000000)) ∧ ((-3562642257/10000000000) ≤ Real.sin (1795/512) ∧ Real.sin (1795/512) ≤ (-222665141/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (33/64) 132 256 (229743/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((19:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (232401/1048576) :=
  rpow_hi 19 (by norm_num) (131/256) 131 256 (232401/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((-939056101/2000000000) ≤ Real.cos (4325/1024) ∧ Real.cos (4325/1024) ≤ (-586910063/1250000000)) ∧ ((-2207293889/2500000000) ≤ Real.sin (4325/1024) ∧ Real.sin (4325/1024) ≤ (-1765835111/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (33/64) 132 256 (1789971/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((20:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1811043/8388608) :=
  rpow_hi 20 (by norm_num) (131/256) 131 256 (1811043/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((1931281271/10000000000) ≤ Real.cos (10049/2048) ∧ Real.cos (10049/2048) ≤ (241410159/1250000000)) ∧ ((-306616733/312500000) ≤ Real.sin (10049/2048) ∧ Real.sin (10049/2048) ≤ (-1962347091/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp151 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (33/64) 132 256 (3491003/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((21:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1766387/8388608) :=
  rpow_hi 21 (by norm_num) (131/256) 131 256 (1766387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt153 : ((935153201/1250000000) ≤ Real.cos (5691/1024) ∧ Real.cos (5691/1024) ≤ (7481225609/10000000000)) ∧ ((-6635605729/10000000000) ≤ Real.sin (5691/1024) ∧ Real.sin (5691/1024) ≤ (-207362679/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp154 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (33/64) 132 256 (3408261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((22:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (862417/4194304) :=
  rpow_hi 22 (by norm_num) (131/256) 131 256 (862417/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt156 : ((9946488811/10000000000) ≤ Real.cos (791/128) ∧ Real.cos (791/128) ≤ (2486622203/2500000000)) ∧ ((-258282829/2500000000) ≤ Real.sin (791/128) ∧ Real.sin (791/128) ≤ (-206626263/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp157 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 23 (by norm_num) (33/64) 132 256 (3331031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((23:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3372085/16777216) :=
  rpow_hi 23 (by norm_num) (131/256) 131 256 (3372085/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt159 : ((4406506271/5000000000) ≤ Real.cos (63/128) ∧ Real.cos (63/128) ≤ (8813012543/10000000000)) ∧ ((4725548637/10000000000) ≤ Real.sin (63/128) ∧ Real.sin (63/128) ≤ (2362774319/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp160 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 24 (by norm_num) (33/64) 132 256 (407341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((24:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (206215/1048576) :=
  rpow_hi 24 (by norm_num) (131/256) 131 256 (206215/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt162 : ((607295419/1250000000) ≤ Real.cos (1089/1024) ∧ Real.cos (1089/1024) ≤ (4858363353/10000000000)) ∧ ((4370249007/5000000000) ≤ Real.sin (1089/1024) ∧ Real.sin (1089/1024) ≤ (1748099603/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp163 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 25 (by norm_num) (33/64) 132 256 (3190853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((25:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (6311/32768) :=
  rpow_hi 25 (by norm_num) (131/256) 131 256 (6311/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt165 : ((-51870553/1250000000) ≤ Real.cos (1651/1024) ∧ Real.cos (1651/1024) ≤ (-414964423/10000000000)) ∧ ((2497846629/2500000000) ≤ Real.sin (1651/1024) ∧ Real.sin (1651/1024) ≤ (9991386517/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp166 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 26 (by norm_num) (33/64) 132 256 (3126971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((26:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (791757/4194304) :=
  rpow_hi 26 (by norm_num) (131/256) 131 256 (791757/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 27 (by norm_num) (33/64) 132 256 (3066709/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((27:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3106451/16777216) :=
  rpow_hi 27 (by norm_num) (131/256) 131 256 (3106451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt170 : ((-4406527321/5000000000) ≤ Real.cos (2713/1024) ∧ Real.cos (2713/1024) ≤ (-8813054641/10000000000)) ∧ ((2362735061/5000000000) ≤ Real.sin (2713/1024) ∧ Real.sin (2713/1024) ≤ (4725470123/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp171 : (1504869/8388608) ≤ (((28:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 28 (by norm_num) (33/64) 132 256 (1504869/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((28:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3049175/16777216) :=
  rpow_hi 28 (by norm_num) (131/256) 131 256 (3049175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt173 : ((-9999995319/10000000000) ≤ Real.cos (201/64) ∧ Real.cos (201/64) ≤ (-4999997659/5000000000)) ∧ ((4838267/5000000000) ≤ Real.sin (201/64) ∧ Real.sin (201/64) ≤ (1935307/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp174 : (2955769/16777216) ≤ (((29:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 29 (by norm_num) (33/64) 132 256 (2955769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((29:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1497455/8388608) :=
  rpow_hi 29 (by norm_num) (131/256) 131 256 (1497455/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt176 : ((-4810253059/5000000000) ≤ Real.cos (875/256) ∧ Real.cos (875/256) ≤ (-9620506117/10000000000)) ∧ ((-2728710693/10000000000) ≤ Real.sin (875/256) ∧ Real.sin (875/256) ≤ (-682177673/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt177 : ((-9453850839/10000000000) ≤ Real.cos (2877/1024) ∧ Real.cos (2877/1024) ≤ (-4726925419/5000000000)) ∧ ((3259555847/10000000000) ≤ Real.sin (2877/1024) ∧ Real.sin (2877/1024) ≤ (407444481/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt178 : ((4255460569/5000000000) ≤ Real.cos (283/512) ∧ Real.cos (283/512) ≤ (8510921139/10000000000)) ∧ ((5250163937/10000000000) ≤ Real.sin (283/512) ∧ Real.sin (283/512) ≤ (2625081969/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt179 : ((-8606820329/10000000000) ≤ Real.cos (941/256) ∧ Real.cos (941/256) ≤ (-1075852541/1250000000)) ∧ ((-5091428467/10000000000) ≤ Real.sin (941/256) ∧ Real.sin (941/256) ≤ (-2545714233/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt180 : ((9984521471/10000000000) ≤ Real.cos (6377/1024) ∧ Real.cos (6377/1024) ≤ (39002037/39062500)) ∧ ((-55617531/1000000000) ≤ Real.sin (6377/1024) ∧ Real.sin (6377/1024) ≤ (-556175309/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt181 : ((-2533076477/5000000000) ≤ Real.cos (4305/2048) ∧ Real.cos (4305/2048) ≤ (-5066152953/10000000000)) ∧ ((1077715279/1250000000) ≤ Real.sin (4305/2048) ∧ Real.sin (4305/2048) ≤ (8621722233/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt182 : ((-6755319041/10000000000) ≤ Real.cos (2033/512) ∧ Real.cos (2033/512) ≤ (-5277593/7812500)) ∧ ((-368665379/500000000) ≤ Real.sin (2033/512) ∧ Real.sin (2033/512) ≤ (-7373307579/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt183 : ((1575011827/2000000000) ≤ Real.cos (2877/512) ∧ Real.cos (2877/512) ≤ (123047799/156250000)) ∧ ((-6163070957/10000000000) ≤ Real.sin (2877/512) ∧ Real.sin (2877/512) ≤ (-1540767739/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt184 : ((6891022353/10000000000) ≤ Real.cos (415/512) ∧ Real.cos (415/512) ≤ (3445511177/5000000000)) ∧ ((3623320677/5000000000) ≤ Real.sin (415/512) ∧ Real.sin (415/512) ≤ (1449328271/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt185 : ((-5427727131/10000000000) ≤ Real.cos (549/256) ∧ Real.cos (549/256) ≤ (-542772713/1000000000)) ∧ ((4199398117/5000000000) ≤ Real.sin (549/256) ∧ Real.sin (549/256) ≤ (1679759247/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt186 : ((-9757418151/10000000000) ≤ Real.cos (3443/1024) ∧ Real.cos (3443/1024) ≤ (-195148363/200000000)) ∧ ((-1094622199/5000000000) ≤ Real.sin (3443/1024) ∧ Real.sin (3443/1024) ≤ (-2189244397/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt187 : ((-568675103/2500000000) ≤ Real.cos (9181/2048) ∧ Real.cos (9181/2048) ≤ (-2274700411/10000000000)) ∧ ((-1217231349/1250000000) ≤ Real.sin (9181/2048) ∧ Real.sin (9181/2048) ≤ (-9737850791/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt188 : ((112914283/156250000) ≤ Real.cos (11305/2048) ∧ Real.cos (11305/2048) ≤ (7226514113/10000000000)) ∧ ((-276485063/400000000) ≤ Real.sin (11305/2048) ∧ Real.sin (11305/2048) ≤ (-3456063287/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt189 : ((2448848341/2500000000) ≤ Real.cos (415/2048) ∧ Real.cos (415/2048) ≤ (1959078673/2000000000)) ∧ ((2012527971/10000000000) ≤ Real.sin (415/2048) ∧ Real.sin (415/2048) ≤ (503131993/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt190 : ((179486229/400000000) ≤ Real.cos (283/256) ∧ Real.cos (283/256) ≤ (2243577863/5000000000)) ∧ ((8936746247/10000000000) ≤ Real.sin (283/256) ∧ Real.sin (283/256) ≤ (1117093281/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt191 : ((-3739878933/10000000000) ≤ Real.cos (2001/1024) ∧ Real.cos (2001/1024) ≤ (-934969733/2500000000)) ∧ ((1854867171/2000000000) ≤ Real.sin (2001/1024) ∧ Real.sin (2001/1024) ≤ (579645991/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt192 : ((-4629853347/5000000000) ≤ Real.cos (5641/2048) ∧ Real.cos (5641/2048) ≤ (-9259706693/10000000000)) ∧ ((3775954441/10000000000) ≤ Real.sin (5641/2048) ∧ Real.sin (5641/2048) ≤ (1887977221/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt193 : ((-9326345501/10000000000) ≤ Real.cos (3595/1024) ∧ Real.cos (3595/1024) ≤ (-18652691/20000000)) ∧ ((-721644777/2000000000) ≤ Real.sin (3595/1024) ∧ Real.sin (3595/1024) ≤ (-902055971/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt194 : ((-4647790677/10000000000) ≤ Real.cos (8661/2048) ∧ Real.cos (8661/2048) ≤ (-1161947669/2500000000)) ∧ ((-1106783359/1250000000) ≤ Real.sin (8661/2048) ∧ Real.sin (8661/2048) ≤ (-8854266871/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt195 : ((989583461/5000000000) ≤ Real.cos (10059/2048) ∧ Real.cos (10059/2048) ≤ (1979166923/10000000000)) ∧ ((-1960437689/2000000000) ≤ Real.sin (10059/2048) ∧ Real.sin (10059/2048) ≤ (-2450547111/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt196 : ((3758378993/5000000000) ≤ Real.cos (11393/2048) ∧ Real.cos (11393/2048) ≤ (7516757987/10000000000)) ∧ ((-1648831961/2500000000) ≤ Real.sin (11393/2048) ∧ Real.sin (11393/2048) ≤ (-6595327843/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt197 : ((9951894359/10000000000) ≤ Real.cos (12667/2048) ∧ Real.cos (12667/2048) ≤ (248797359/250000000)) ∧ ((-979693147/10000000000) ≤ Real.sin (12667/2048) ∧ Real.sin (12667/2048) ≤ (-489846573/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt198 : ((4393752089/5000000000) ≤ Real.cos (1019/2048) ∧ Real.cos (1019/2048) ≤ (8787504179/10000000000)) ∧ ((4772815763/10000000000) ≤ Real.sin (1019/2048) ∧ Real.sin (1019/2048) ≤ (1193203941/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt199 : ((962269493/2000000000) ≤ Real.cos (2189/2048) ∧ Real.cos (2189/2048) ≤ (2405673733/5000000000)) ∧ ((4383233269/5000000000) ≤ Real.sin (2189/2048) ∧ Real.sin (2189/2048) ≤ (8766466539/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt200 : ((-234311427/5000000000) ≤ Real.cos (3313/2048) ∧ Real.cos (3313/2048) ≤ (-468622853/10000000000)) ∧ ((2497253399/2500000000) ≤ Real.sin (3313/2048) ∧ Real.sin (3313/2048) ≤ (9989013597/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt201 : ((-1360006057/2500000000) ≤ Real.cos (4395/2048) ∧ Real.cos (4395/2048) ≤ (-5440024227/10000000000)) ∧ ((4195418227/5000000000) ≤ Real.sin (4395/2048) ∧ Real.sin (4395/2048) ≤ (1678167291/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt202 : ((-8838308341/10000000000) ≤ Real.cos (5437/2048) ∧ Real.cos (5437/2048) ≤ (-441915417/500000000)) ∧ ((2339033223/5000000000) ≤ Real.sin (5437/2048) ∧ Real.sin (5437/2048) ≤ (4678066447/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt203 : ((-9999903049/10000000000) ≤ Real.cos (6443/2048) ∧ Real.cos (6443/2048) ≤ (-1249987881/1250000000)) ∧ ((-2201713/500000000) ≤ Real.sin (6443/2048) ∧ Real.sin (6443/2048) ≤ (-44034259/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt204 : ((-55465647/62500000) ≤ Real.cos (7415/2048) ∧ Real.cos (7415/2048) ≤ (-8874503519/10000000000)) ∧ ((-1152258307/2500000000) ≤ Real.sin (7415/2048) ∧ Real.sin (7415/2048) ≤ (-4609033227/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp205 : (1452275/8388608) ≤ (((30:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 30 (by norm_num) (33/64) 132 256 (1452275/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (((30:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1471701/8388608) :=
  rpow_hi 30 (by norm_num) (131/256) 131 256 (1471701/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt207 : ((-4808918387/5000000000) ≤ Real.cos (3501/1024) ∧ Real.cos (3501/1024) ≤ (-9617836773/10000000000)) ∧ ((-85565763/312500000) ≤ Real.sin (3501/1024) ∧ Real.sin (3501/1024) ≤ (-547620883/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt208 : ((-9460199123/10000000000) ≤ Real.cos (2879/1024) ∧ Real.cos (2879/1024) ≤ (-4730099561/5000000000)) ∧ ((3241085089/10000000000) ≤ Real.sin (2879/1024) ∧ Real.sin (2879/1024) ≤ (324108509/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt209 : ((8498078003/10000000000) ≤ Real.cos (1137/2048) ∧ Real.cos (1137/2048) ≤ (2124519501/2500000000)) ∧ ((2635463443/5000000000) ≤ Real.sin (1137/2048) ∧ Real.sin (1137/2048) ≤ (5270926887/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt210 : ((-107398339/125000000) ≤ Real.cos (3767/1024) ∧ Real.cos (3767/1024) ≤ (-8591867119/10000000000)) ∧ ((-1637319/3200000) ≤ Real.sin (3767/1024) ∧ Real.sin (3767/1024) ≤ (-2558310937/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt211 : ((249652701/250000000) ≤ Real.cos (1595/256) ∧ Real.cos (1595/256) ≤ (9986108041/10000000000)) ∧ ((-263460719/5000000000) ≤ Real.sin (1595/256) ∧ Real.sin (1595/256) ≤ (-526921437/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt212 : ((-318211883/625000000) ≤ Real.cos (4311/2048) ∧ Real.cos (4311/2048) ≤ (-5091390127/10000000000)) ∧ ((67240961/78125000) ≤ Real.sin (4311/2048) ∧ Real.sin (4311/2048) ≤ (8606843009/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt213 : ((-841259737/1250000000) ≤ Real.cos (8139/2048) ∧ Real.cos (8139/2048) ≤ (-1346015579/2000000000)) ∧ ((-1479270787/2000000000) ≤ Real.sin (8139/2048) ∧ Real.sin (8139/2048) ≤ (-3698176967/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt214 : ((493692093/625000000) ≤ Real.cos (2879/512) ∧ Real.cos (2879/512) ≤ (7899073489/10000000000)) ∧ ((-1226452413/2000000000) ≤ Real.sin (2879/512) ∧ Real.sin (2879/512) ≤ (-383266379/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt215 : ((3431331329/5000000000) ≤ Real.cos (417/512) ∧ Real.cos (417/512) ≤ (6862662659/10000000000)) ∧ ((1454700811/2000000000) ≤ Real.sin (417/512) ∧ Real.sin (417/512) ≤ (909188007/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt216 : ((-1092098687/2000000000) ≤ Real.cos (275/128) ∧ Real.cos (275/128) ≤ (-2730246717/5000000000)) ∧ ((8377530151/10000000000) ≤ Real.sin (275/128) ∧ Real.sin (275/128) ≤ (1047191269/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt217 : ((-4873851631/5000000000) ≤ Real.cos (6895/2048) ∧ Real.cos (6895/2048) ≤ (-9747703261/10000000000)) ∧ ((-174383/781250) ≤ Real.sin (6895/2048) ∧ Real.sin (6895/2048) ≤ (-2232102399/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt218 : ((-89465787/400000000) ≤ Real.cos (9189/2048) ∧ Real.cos (9189/2048) ≤ (-1118322337/5000000000)) ∧ ((-1218332753/1250000000) ≤ Real.sin (9189/2048) ∧ Real.sin (9189/2048) ≤ (-9746662023/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt219 : ((453551237/625000000) ≤ Real.cos (5657/1024) ∧ Real.cos (5657/1024) ≤ (7256819793/10000000000)) ∧ ((-860037849/1250000000) ≤ Real.sin (5657/1024) ∧ Real.sin (5657/1024) ≤ (-6880302791/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt220 : ((2446613673/2500000000) ≤ Real.cos (53/256) ∧ Real.cos (53/256) ≤ (9786454693/10000000000)) ∧ ((1027777281/5000000000) ≤ Real.sin (53/256) ∧ Real.sin (53/256) ≤ (2055554563/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt221 : ((4443465951/10000000000) ≤ Real.cos (1137/1024) ∧ Real.cos (1137/1024) ≤ (138858311/312500000)) ∧ ((4479274783/5000000000) ≤ Real.sin (1137/1024) ∧ Real.sin (1137/1024) ≤ (8958549567/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt222 : ((-3785119013/10000000000) ≤ Real.cos (1003/512) ∧ Real.cos (1003/512) ≤ (-946279753/2500000000)) ∧ ((4627982121/5000000000) ≤ Real.sin (1003/512) ∧ Real.sin (1003/512) ≤ (9255964243/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt223 : ((-463810539/500000000) ≤ Real.cos (2825/1024) ∧ Real.cos (2825/1024) ≤ (-9276210779/10000000000)) ∧ ((3735226041/10000000000) ≤ Real.sin (2825/1024) ∧ Real.sin (2825/1024) ≤ (1867613021/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt224 : ((-581788507/625000000) ≤ Real.cos (225/64) ∧ Real.cos (225/64) ≤ (-9308616111/10000000000)) ∧ ((-57089367/156250000) ≤ Real.sin (225/64) ∧ Real.sin (225/64) ≤ (-3653719487/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt225 : ((-2302250859/5000000000) ≤ Real.cos (8671/2048) ∧ Real.cos (8671/2048) ≤ (-4604501717/10000000000)) ∧ ((-8876855521/10000000000) ≤ Real.sin (8671/2048) ∧ Real.sin (8671/2048) ≤ (-55480347/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt226 : ((2027005387/10000000000) ≤ Real.cos (10069/2048) ∧ Real.cos (10069/2048) ≤ (506751347/2500000000)) ∧ ((-9792407731/10000000000) ≤ Real.sin (10069/2048) ∧ Real.sin (10069/2048) ≤ (-979240773/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt227 : ((7548872001/10000000000) ≤ Real.cos (11403/2048) ∧ Real.cos (11403/2048) ≤ (3774436001/5000000000)) ∧ ((-409909153/625000000) ≤ Real.sin (11403/2048) ∧ Real.sin (11403/2048) ≤ (-6558546447/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt228 : ((4978279681/5000000000) ≤ Real.cos (12677/2048) ∧ Real.cos (12677/2048) ≤ (9956559363/10000000000)) ∧ ((-931088427/10000000000) ≤ Real.sin (12677/2048) ∧ Real.sin (12677/2048) ≤ (-465544213/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt229 : ((8764094751/10000000000) ≤ Real.cos (1029/2048) ∧ Real.cos (1029/2048) ≤ (273877961/312500000)) ∧ ((18811197/39062500) ≤ Real.sin (1029/2048) ∧ Real.sin (1029/2048) ≤ (4815666433/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt230 : ((4764192777/10000000000) ≤ Real.cos (275/256) ∧ Real.cos (275/256) ≤ (2382096389/5000000000)) ∧ ((4396091081/5000000000) ≤ Real.sin (275/256) ∧ Real.sin (275/256) ≤ (8792182163/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt231 : ((-104453553/2000000000) ≤ Real.cos (831/512) ∧ Real.cos (831/512) ≤ (-130566941/2500000000)) ∧ ((4993176253/5000000000) ≤ Real.sin (831/512) ∧ Real.sin (831/512) ≤ (9986352507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt232 : ((-685626689/1250000000) ≤ Real.cos (2203/1024) ∧ Real.cos (2203/1024) ≤ (-5485013511/10000000000)) ∧ ((8361496683/10000000000) ≤ Real.sin (2203/1024) ∧ Real.sin (2203/1024) ≤ (2090374171/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt233 : ((-8863307067/10000000000) ≤ Real.cos (681/256) ∧ Real.cos (681/256) ≤ (-4431653533/5000000000)) ∧ ((2315263907/5000000000) ≤ Real.sin (681/256) ∧ Real.sin (681/256) ≤ (926105563/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt234 : ((-9999522297/10000000000) ≤ Real.cos (3227/1024) ∧ Real.cos (3227/1024) ≤ (-1249940287/1250000000)) ∧ ((-97743783/10000000000) ≤ Real.sin (3227/1024) ∧ Real.sin (3227/1024) ≤ (-48871891/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt235 : ((-8849620081/10000000000) ≤ Real.cos (3713/1024) ∧ Real.cos (3713/1024) ≤ (-110620251/125000000)) ∧ ((-4656632307/10000000000) ≤ Real.sin (3713/1024) ∧ Real.sin (3713/1024) ≤ (-2328316153/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt236 : ((-1467661499/2500000000) ≤ Real.cos (4183/1024) ∧ Real.cos (4183/1024) ≤ (-1174129199/2000000000)) ∧ ((-2023850223/2500000000) ≤ Real.sin (4183/1024) ∧ Real.sin (4183/1024) ≤ (-8095400891/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp237 : (2855855/16777216) ≤ (((31:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 31 (by norm_num) (33/64) 132 256 (2855855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp238 : (((31:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2894427/16777216) :=
  rpow_hi 31 (by norm_num) (131/256) 131 256 (2894427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt239 : ((-9658179309/10000000000) ≤ Real.cos (6971/2048) ∧ Real.cos (6971/2048) ≤ (-2414544827/2500000000)) ∧ ((-1296106907/5000000000) ≤ Real.sin (6971/2048) ∧ Real.sin (6971/2048) ≤ (-2592213813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp240 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (133/256) 133 256 (11703757/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp241 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 132 256 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt242 : ((-9378259711/10000000000) ≤ Real.cos (1427/512) ∧ Real.cos (1427/512) ≤ (-937825971/1000000000)) ∧ ((433882271/1250000000) ≤ Real.sin (1427/512) ∧ Real.sin (1427/512) ≤ (3471058169/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp243 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (133/256) 133 256 (9480699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp244 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 132 256 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt245 : ((346246989/400000000) ≤ Real.cos (537/1024) ∧ Real.cos (537/1024) ≤ (4328087363/5000000000)) ∧ ((5007058929/10000000000) ≤ Real.sin (537/1024) ∧ Real.sin (537/1024) ≤ (500705893/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp246 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (133/256) 133 256 (4082261/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp247 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 132 256 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt248 : ((-8771096757/10000000000) ≤ Real.cos (1865/512) ∧ Real.cos (1865/512) ≤ (-2192774189/2500000000)) ∧ ((-2401450691/5000000000) ≤ Real.sin (1865/512) ∧ Real.sin (1865/512) ≤ (-4802901381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp249 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (133/256) 133 256 (7270813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp250 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 132 256 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt251 : ((248936597/250000000) ≤ Real.cos (12679/2048) ∧ Real.cos (12679/2048) ≤ (9957463881/10000000000)) ∧ ((-460682391/5000000000) ≤ Real.sin (12679/2048) ∧ Real.sin (12679/2048) ≤ (-921364781/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp252 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (133/256) 133 256 (6613721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp253 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 132 256 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt254 : ((-2358489603/5000000000) ≤ Real.cos (4223/2048) ∧ Real.cos (4223/2048) ≤ (-943395841/2000000000)) ∧ ((8817602121/10000000000) ≤ Real.sin (4223/2048) ∧ Real.sin (4223/2048) ≤ (4408801061/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp255 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (133/256) 133 256 (1526177/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp256 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 132 256 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt257 : ((-7062352031/10000000000) ≤ Real.cos (8045/2048) ∧ Real.cos (8045/2048) ≤ (-706235203/1000000000)) ∧ ((-110621451/156250000) ≤ Real.sin (8045/2048) ∧ Real.sin (8045/2048) ≤ (-7079772863/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp258 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (133/256) 133 256 (5695557/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp259 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 132 256 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt260 : ((3795175519/5000000000) ≤ Real.cos (1427/256) ∧ Real.cos (1427/256) ≤ (7590351039/10000000000)) ∧ ((-1302099399/2000000000) ≤ Real.sin (1427/256) ∧ Real.sin (1427/256) ≤ (-3255248497/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp261 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (133/256) 133 256 (1339371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp262 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 132 256 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt263 : ((903298869/1250000000) ≤ Real.cos (1563/2048) ∧ Real.cos (1563/2048) ≤ (7226390953/10000000000)) ∧ ((3456127667/5000000000) ≤ Real.sin (1563/2048) ∧ Real.sin (1563/2048) ≤ (1382451067/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp264 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (133/256) 133 256 (5072107/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp265 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 132 256 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt266 : ((-312943593/625000000) ≤ Real.cos (4291/2048) ∧ Real.cos (4291/2048) ≤ (-5007097487/10000000000)) ∧ ((8656152421/10000000000) ≤ Real.sin (4291/2048) ∧ Real.sin (4291/2048) ≤ (4328076211/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp267 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (133/256) 133 256 (2413535/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp268 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 132 256 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt269 : ((-9855964747/10000000000) ≤ Real.cos (3391/1024) ∧ Real.cos (3391/1024) ≤ (-4927982373/5000000000)) ∧ ((-211392663/1250000000) ≤ Real.sin (3391/1024) ∧ Real.sin (3391/1024) ≤ (-1691141303/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp270 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (133/256) 133 256 (576715/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp271 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 132 256 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt272 : ((-2784819771/10000000000) ≤ Real.cos (9073/2048) ∧ Real.cos (9073/2048) ≤ (-278481977/1000000000)) ∧ ((-192088291/200000000) ≤ Real.sin (9073/2048) ∧ Real.sin (9073/2048) ≤ (-9604414549/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp273 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (133/256) 133 256 (4425795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp274 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 132 256 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt275 : ((6841454097/10000000000) ≤ Real.cos (5597/1024) ∧ Real.cos (5597/1024) ≤ (3420727049/5000000000)) ∧ ((-7293456371/10000000000) ≤ Real.sin (5597/1024) ∧ Real.sin (5597/1024) ≤ (-729345637/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp276 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (133/256) 133 256 (2129317/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp277 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 132 256 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt278 : ((2473225837/2500000000) ≤ Real.cos (75/512) ∧ Real.cos (75/512) ≤ (9892903349/10000000000)) ∧ ((729805339/5000000000) ≤ Real.sin (75/512) ∧ Real.sin (75/512) ≤ (1459610679/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp279 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (133/256) 133 256 (4108691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp280 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 132 256 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt281 : ((199434887/400000000) ≤ Real.cos (537/512) ∧ Real.cos (537/512) ≤ (311617011/625000000)) ∧ ((866839539/1000000000) ≤ Real.sin (537/512) ∧ Real.sin (537/512) ≤ (8668395391/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp282 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (133/256) 133 256 (3973211/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp283 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 132 256 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt284 : ((-399372611/1250000000) ≤ Real.cos (3883/2048) ∧ Real.cos (3883/2048) ≤ (-3194980887/10000000000)) ∧ ((9475869201/10000000000) ≤ Real.sin (3883/2048) ∧ Real.sin (3883/2048) ≤ (4737934601/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp285 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (133/256) 133 256 (962505/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp286 : (((17:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1946435/8388608) :=
  rpow_hi 17 (by norm_num) (33/64) 132 256 (1946435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt287 : ((-9018480177/10000000000) ≤ Real.cos (5519/2048) ∧ Real.cos (5519/2048) ≤ (-563655011/625000000)) ∧ ((864106829/2000000000) ≤ Real.sin (5519/2048) ∧ Real.sin (5519/2048) ≤ (2160267073/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp288 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (133/256) 133 256 (934343/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp289 : (((18:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3779813/16777216) :=
  rpow_hi 18 (by norm_num) (33/64) 132 256 (3779813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt290 : ((-952758911/1000000000) ≤ Real.cos (3533/1024) ∧ Real.cos (3533/1024) ≤ (-9527589109/10000000000)) ∧ ((-3037276043/10000000000) ≤ Real.sin (3533/1024) ∧ Real.sin (3533/1024) ≤ (-1518638021/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp291 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (133/256) 133 256 (3633851/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp292 : (((19:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3675893/16777216) :=
  rpow_hi 19 (by norm_num) (33/64) 132 256 (3675893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt293 : ((-2593786791/5000000000) ≤ Real.cos (4267/1024) ∧ Real.cos (4267/1024) ≤ (-5187573581/10000000000)) ∧ ((-8549215189/10000000000) ≤ Real.sin (4267/1024) ∧ Real.sin (4267/1024) ≤ (-2137303797/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp294 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (133/256) 133 256 (3538293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp295 : (((20:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3579947/16777216) :=
  rpow_hi 20 (by norm_num) (33/64) 132 256 (3579947/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt296 : ((170383077/1250000000) ≤ Real.cos (9931/2048) ∧ Real.cos (9931/2048) ≤ (1363064617/10000000000)) ∧ ((-1238333399/1250000000) ≤ Real.sin (9931/2048) ∧ Real.sin (9931/2048) ≤ (-9906667191/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp297 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (133/256) 133 256 (862433/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp298 : (((21:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (54547/262144) :=
  rpow_hi 21 (by norm_num) (33/64) 132 256 (54547/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt299 : ((3539902161/5000000000) ≤ Real.cos (5631/1024) ∧ Real.cos (5631/1024) ≤ (7079804323/10000000000)) ∧ ((-3531160247/5000000000) ≤ Real.sin (5631/1024) ∧ Real.sin (5631/1024) ≤ (-7062320493/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp300 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (133/256) 133 256 (841839/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp301 : (((22:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1704133/8388608) :=
  rpow_hi 22 (by norm_num) (33/64) 132 256 (1704133/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt302 : ((4933669151/5000000000) ≤ Real.cos (6267/1024) ∧ Real.cos (6267/1024) ≤ (9867338303/10000000000)) ∧ ((-324692767/2000000000) ≤ Real.sin (6267/1024) ∧ Real.sin (6267/1024) ≤ (-811731917/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp303 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (133/256) 133 256 (3290481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp304 : (((23:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (832759/4194304) :=
  rpow_hi 23 (by norm_num) (33/64) 132 256 (832759/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt305 : ((2270190529/2500000000) ≤ Real.cos (885/2048) ∧ Real.cos (885/2048) ≤ (9080762117/10000000000)) ∧ ((4188049591/10000000000) ≤ Real.sin (885/2048) ∧ Real.sin (885/2048) ≤ (523506199/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp306 : (804631/4194304) ≤ (((24:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (133/256) 133 256 (804631/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp307 : (((24:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3258733/16777216) :=
  rpow_hi 24 (by norm_num) (33/64) 132 256 (3258733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt308 : ((5382463251/10000000000) ≤ Real.cos (2053/2048) ∧ Real.cos (2053/2048) ≤ (1345615813/2500000000)) ∧ ((8427875731/10000000000) ≤ Real.sin (2053/2048) ∧ Real.sin (2053/2048) ≤ (2106968933/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp309 : (3150983/16777216) ≤ (((25:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (133/256) 133 256 (3150983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp310 : (((25:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1595429/8388608) :=
  rpow_hi 25 (by norm_num) (33/64) 132 256 (1595429/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt311 : ((41003843/2000000000) ≤ Real.cos (3175/2048) ∧ Real.cos (3175/2048) ≤ (12813701/625000000)) ∧ ((1999579627/2000000000) ≤ Real.sin (3175/2048) ∧ Real.sin (3175/2048) ≤ (1249737267/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp312 : (3087427/16777216) ≤ (((26:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (133/256) 133 256 (3087427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp313 : (((26:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (48859/262144) :=
  rpow_hi 26 (by norm_num) (33/64) 132 256 (48859/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt314 : ((-4858441221/10000000000) ≤ Real.cos (133/64) ∧ Real.cos (133/64) ≤ (-242922061/500000000)) ∧ ((8740454731/10000000000) ≤ Real.sin (133/64) ∧ Real.sin (133/64) ≤ (2185113683/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp315 : (378435/2097152) ≤ (((27:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (133/256) 133 256 (378435/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp316 : (((27:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1533357/8388608) :=
  rpow_hi 27 (by norm_num) (33/64) 132 256 (1533357/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt317 : ((-4249062481/5000000000) ≤ Real.cos (5297/2048) ∧ Real.cos (5297/2048) ≤ (-8498124961/10000000000)) ∧ ((5270851177/10000000000) ≤ Real.sin (5297/2048) ∧ Real.sin (5297/2048) ≤ (2635425589/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp318 : (46419/262144) ≤ (((28:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (133/256) 133 256 (46419/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp319 : (((28:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3009743/16777216) :=
  rpow_hi 28 (by norm_num) (33/64) 132 256 (3009743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt320 : ((-2412955471/2500000000) ≤ Real.cos (109/32) ∧ Real.cos (109/32) ≤ (-9651821883/10000000000)) ∧ ((-653946401/2500000000) ≤ Real.sin (109/32) ∧ Real.sin (109/32) ≤ (-2615785603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt321 : ((-75120551/80000000) ≤ Real.cos (5715/2048) ∧ Real.cos (5715/2048) ≤ (-4695034437/5000000000)) ∧ ((859745839/2500000000) ≤ Real.sin (5715/2048) ∧ Real.sin (5715/2048) ≤ (3438983357/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt322 : ((1726817507/2000000000) ≤ Real.cos (1083/2048) ∧ Real.cos (1083/2048) ≤ (539630471/625000000)) ∧ ((5045050289/10000000000) ≤ Real.sin (1083/2048) ∧ Real.sin (1083/2048) ≤ (504505029/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt323 : ((-8745173531/10000000000) ≤ Real.cos (7471/2048) ∧ Real.cos (7471/2048) ≤ (-874517353/1000000000)) ∧ ((-242497113/500000000) ≤ Real.sin (7471/2048) ∧ Real.sin (7471/2048) ≤ (-4849942259/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt324 : ((9962691541/10000000000) ≤ Real.cos (12691/2048) ∧ Real.cos (12691/2048) ≤ (4981345771/5000000000)) ∧ ((-172600957/2000000000) ≤ Real.sin (12691/2048) ∧ Real.sin (12691/2048) ≤ (-53937799/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt325 : ((-1193213727/2500000000) ≤ Real.cos (1059/512) ∧ Real.cos (1059/512) ≤ (-4772854907/10000000000)) ∧ ((8787482917/10000000000) ≤ Real.sin (1059/512) ∧ Real.sin (1059/512) ≤ (4393741459/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt326 : ((-7013790511/10000000000) ≤ Real.cos (8059/2048) ∧ Real.cos (8059/2048) ≤ (-701379051/1000000000)) ∧ ((-7127884867/10000000000) ≤ Real.sin (8059/2048) ∧ Real.sin (8059/2048) ≤ (-3563942433/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt327 : ((238682229/312500000) ≤ Real.cos (11431/2048) ∧ Real.cos (11431/2048) ≤ (7637831329/10000000000)) ∧ ((-1613682369/2500000000) ≤ Real.sin (11431/2048) ∧ Real.sin (11431/2048) ≤ (-258189179/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt328 : ((448260561/625000000) ≤ Real.cos (1579/2048) ∧ Real.cos (1579/2048) ≤ (7172168977/10000000000)) ∧ ((3484249997/5000000000) ≤ Real.sin (1579/2048) ∧ Real.sin (1579/2048) ≤ (1393699999/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt329 : ((-5074570187/10000000000) ≤ Real.cos (4307/2048) ∧ Real.cos (4307/2048) ≤ (-2537285093/5000000000)) ∧ ((8616770707/10000000000) ≤ Real.sin (4307/2048) ∧ Real.sin (4307/2048) ≤ (2154192677/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt330 : ((-4921226031/5000000000) ≤ Real.cos (3399/1024) ∧ Real.cos (3399/1024) ≤ (-9842452061/10000000000)) ∧ ((-442022159/2500000000) ≤ Real.sin (3399/1024) ∧ Real.sin (3399/1024) ≤ (-353617727/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt331 : ((-1352500301/5000000000) ≤ Real.cos (4545/1024) ∧ Real.cos (4545/1024) ≤ (-2705000601/10000000000)) ∧ ((-481359979/500000000) ≤ Real.sin (4545/1024) ∧ Real.sin (4545/1024) ≤ (-9627199579/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt332 : ((6901759091/10000000000) ≤ Real.cos (11211/2048) ∧ Real.cos (11211/2048) ≤ (1725439773/2500000000)) ∧ ((-361820817/500000000) ≤ Real.sin (11211/2048) ∧ Real.sin (11211/2048) ≤ (-7236416339/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt333 : ((9878936499/10000000000) ≤ Real.cos (319/2048) ∧ Real.cos (319/2048) ≤ (19757873/20000000)) ∧ ((1551326413/10000000000) ≤ Real.sin (319/2048) ∧ Real.sin (319/2048) ≤ (775663207/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt334 : ((981898703/2000000000) ≤ Real.cos (1083/1024) ∧ Real.cos (1083/1024) ≤ (1227373379/2500000000)) ∧ ((2177970291/2500000000) ≤ Real.sin (1083/1024) ∧ Real.sin (1083/1024) ≤ (1742376233/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt335 : ((-328275303/1000000000) ≤ Real.cos (1951/1024) ∧ Real.cos (1951/1024) ≤ (-3282753029/10000000000)) ∧ ((9445820903/10000000000) ≤ Real.sin (1951/1024) ∧ Real.sin (1951/1024) ≤ (1180727613/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt336 : ((-9058174579/10000000000) ≤ Real.cos (2769/1024) ∧ Real.cos (2769/1024) ≤ (-4529087289/5000000000)) ∧ ((4236681873/10000000000) ≤ Real.sin (2769/1024) ∧ Real.sin (2769/1024) ≤ (2118340937/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt337 : ((-1187184297/1250000000) ≤ Real.cos (3543/1024) ∧ Real.cos (3543/1024) ≤ (-15195959/16000000)) ∧ ((-3130172599/10000000000) ≤ Real.sin (3543/1024) ∧ Real.sin (3543/1024) ≤ (-1565086299/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt338 : ((-2551919559/5000000000) ≤ Real.cos (4277/1024) ∧ Real.cos (4277/1024) ≤ (-5103839117/10000000000)) ∧ ((-8599466627/10000000000) ≤ Real.sin (4277/1024) ∧ Real.sin (4277/1024) ≤ (-4299733313/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt339 : ((9123393/62500000) ≤ Real.cos (9951/2048) ∧ Real.cos (9951/2048) ≤ (1459742881/10000000000)) ∧ ((-9892883843/10000000000) ≤ Real.sin (9951/2048) ∧ Real.sin (9951/2048) ≤ (-4946441921/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt340 : ((3575923617/5000000000) ≤ Real.cos (11283/2048) ∧ Real.cos (11283/2048) ≤ (1430369447/2000000000)) ∧ ((-1747338711/2500000000) ≤ Real.sin (11283/2048) ∧ Real.sin (11283/2048) ≤ (-6989354843/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt341 : ((4942104103/5000000000) ≤ Real.cos (3139/512) ∧ Real.cos (3139/512) ≤ (9884208207/10000000000)) ∧ ((-1517375407/10000000000) ≤ Real.sin (3139/512) ∧ Real.sin (3139/512) ≤ (-758687703/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt342 : ((4518670809/5000000000) ≤ Real.cos (453/1024) ∧ Real.cos (453/1024) ≤ (9037341619/10000000000)) ∧ ((2140470537/5000000000) ≤ Real.sin (453/1024) ∧ Real.sin (453/1024) ≤ (171237643/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt343 : ((264581031/500000000) ≤ Real.cos (2075/2048) ∧ Real.cos (2075/2048) ≤ (5291620621/10000000000)) ∧ ((8485207787/10000000000) ≤ Real.sin (2075/2048) ∧ Real.sin (2075/2048) ≤ (2121301947/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt344 : ((19522031/2000000000) ≤ Real.cos (3197/2048) ∧ Real.cos (3197/2048) ≤ (24402539/2500000000)) ∧ ((9999523601/10000000000) ≤ Real.sin (3197/2048) ∧ Real.sin (3197/2048) ≤ (4999761801/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt345 : ((-4952050703/10000000000) ≤ Real.cos (2139/1024) ∧ Real.cos (2139/1024) ≤ (-2476025351/5000000000)) ∧ ((33936567/39062500) ≤ Real.sin (2139/1024) ∧ Real.sin (2139/1024) ≤ (8687761153/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt346 : ((-8554254031/10000000000) ≤ Real.cos (5319/2048) ∧ Real.cos (5319/2048) ≤ (-855425403/1000000000)) ∧ ((517926037/1000000000) ≤ Real.sin (5319/2048) ∧ Real.sin (5319/2048) ≤ (5179260371/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt347 : ((-4992791963/5000000000) ≤ Real.cos (1581/512) ∧ Real.cos (1581/512) ≤ (-399423357/400000000)) ∧ ((536762203/10000000000) ≤ Real.sin (1581/512) ∧ Real.sin (1581/512) ≤ (134190551/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp348 : (2917145/16777216) ≤ (((29:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (133/256) 133 256 (2917145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp349 : (((29:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1477887/8388608) :=
  rpow_hi 29 (by norm_num) (33/64) 132 256 (1477887/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp350 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 134 256 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp351 : (((2:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5851881/8388608) :=
  rpow_hi 2 (by norm_num) (133/256) 133 256 (5851881/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp352 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 134 256 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp353 : (((3:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (18517/32768) :=
  rpow_hi 3 (by norm_num) (133/256) 133 256 (18517/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp354 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 134 256 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp355 : (((4:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (8164527/16777216) :=
  rpow_hi 4 (by norm_num) (133/256) 133 256 (8164527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp356 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 134 256 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp357 : (((5:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3635409/8388608) :=
  rpow_hi 5 (by norm_num) (133/256) 133 256 (3635409/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp358 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 134 256 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp359 : (((6:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3306863/8388608) :=
  rpow_hi 6 (by norm_num) (133/256) 133 256 (3306863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp360 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 134 256 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp361 : (((7:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (6104713/16777216) :=
  rpow_hi 7 (by norm_num) (133/256) 133 256 (6104713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp362 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 134 256 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp363 : (((8:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (2847781/8388608) :=
  rpow_hi 8 (by norm_num) (133/256) 133 256 (2847781/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp364 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 134 256 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp365 : (((9:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5357489/16777216) :=
  rpow_hi 9 (by norm_num) (133/256) 133 256 (5357489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp366 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 134 256 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp367 : (((10:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (317007/1048576) :=
  rpow_hi 10 (by norm_num) (133/256) 133 256 (317007/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp368 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 134 256 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp369 : (((11:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4827075/16777216) :=
  rpow_hi 11 (by norm_num) (133/256) 133 256 (4827075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp370 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 134 256 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp371 : (((12:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4613725/16777216) :=
  rpow_hi 12 (by norm_num) (133/256) 133 256 (4613725/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp372 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 134 256 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp373 : (((13:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (553225/2097152) :=
  rpow_hi 13 (by norm_num) (133/256) 133 256 (553225/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp374 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 134 256 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp375 : (((14:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4258639/16777216) :=
  rpow_hi 14 (by norm_num) (133/256) 133 256 (4258639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp376 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (67/128) 134 256 (4065457/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp377 : (((15:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (513587/2097152) :=
  rpow_hi 15 (by norm_num) (133/256) 133 256 (513587/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp378 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (67/128) 134 256 (982603/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp379 : (((16:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (124163/524288) :=
  rpow_hi 16 (by norm_num) (133/256) 133 256 (124163/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp380 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (67/128) 134 256 (3807645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp381 : (((17:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3850025/16777216) :=
  rpow_hi 17 (by norm_num) (133/256) 133 256 (3850025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp382 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (67/128) 134 256 (923853/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp383 : (((18:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3737377/16777216) :=
  rpow_hi 18 (by norm_num) (133/256) 133 256 (3737377/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp384 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (67/128) 134 256 (3592295/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp385 : (((19:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (56779/262144) :=
  rpow_hi 19 (by norm_num) (133/256) 133 256 (56779/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp386 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (67/128) 134 256 (3497129/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp387 : (((20:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (1769149/8388608) :=
  rpow_hi 20 (by norm_num) (133/256) 133 256 (1769149/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp388 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (67/128) 134 256 (852237/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp389 : (((21:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3449737/16777216) :=
  rpow_hi 21 (by norm_num) (133/256) 133 256 (3449737/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp390 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (67/128) 134 256 (1663471/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp391 : (((22:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3367361/16777216) :=
  rpow_hi 22 (by norm_num) (133/256) 133 256 (3367361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp392 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (67/128) 134 256 (3250425/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp393 : (((23:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (1645243/8388608) :=
  rpow_hi 23 (by norm_num) (133/256) 133 256 (1645243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp394 : (3178815/16777216) ≤ (((24:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (67/128) 134 256 (3178815/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp395 : (((24:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3218529/16777216) :=
  rpow_hi 24 (by norm_num) (133/256) 133 256 (3218529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp396 : (3111611/16777216) ≤ (((25:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (67/128) 134 256 (3111611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp397 : (((25:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (787747/4194304) :=
  rpow_hi 25 (by norm_num) (133/256) 133 256 (787747/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp398 : (1524191/8388608) ≤ (((26:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (67/128) 134 256 (1524191/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp399 : (((26:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (385929/2097152) :=
  rpow_hi 26 (by norm_num) (133/256) 133 256 (385929/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp400 : (2988753/16777216) ≤ (((27:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 27 (by norm_num) (67/128) 134 256 (2988753/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp401 : (((27:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3027485/16777216) :=
  rpow_hi 27 (by norm_num) (133/256) 133 256 (3027485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp402 : (2932397/16777216) ≤ (((28:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 28 (by norm_num) (67/128) 134 256 (2932397/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp403 : (((28:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (2970821/16777216) :=
  rpow_hi 28 (by norm_num) (133/256) 133 256 (2970821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp404 : (1439513/8388608) ≤ (((29:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 29 (by norm_num) (67/128) 134 256 (1439513/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp405 : (((29:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (1458575/8388608) :=
  rpow_hi 29 (by norm_num) (133/256) 133 256 (1458575/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt406 : ((-4823347261/5000000000) ≤ Real.cos (1745/512) ∧ Real.cos (1745/512) ≤ (-9646694521/10000000000)) ∧ ((-1317315909/5000000000) ≤ Real.sin (1745/512) ∧ Real.sin (1745/512) ≤ (-2634631817/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt407 : ((-9403430729/10000000000) ≤ Real.cos (5723/2048) ∧ Real.cos (5723/2048) ≤ (-1175428841/1250000000)) ∧ ((425284657/1250000000) ≤ Real.sin (5723/2048) ∧ Real.sin (5723/2048) ≤ (3402277257/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt408 : ((1722366721/2000000000) ≤ Real.cos (273/512) ∧ Real.cos (273/512) ≤ (4305916803/5000000000)) ∧ ((5082944219/10000000000) ≤ Real.sin (273/512) ∧ Real.sin (273/512) ≤ (254147211/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt409 : ((-8718998019/10000000000) ≤ Real.cos (3741/1024) ∧ Real.cos (3741/1024) ≤ (-4359499009/5000000000)) ∧ ((-195873729/400000000) ≤ Real.sin (3741/1024) ∧ Real.sin (3741/1024) ≤ (-612105403/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt410 : ((249189429/250000000) ≤ Real.cos (12703/2048) ∧ Real.cos (12703/2048) ≤ (9967577161/10000000000)) ∧ ((-402307579/5000000000) ≤ Real.sin (12703/2048) ∧ Real.sin (12703/2048) ≤ (-804615157/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt411 : ((-4828538299/10000000000) ≤ Real.cos (4249/2048) ∧ Real.cos (4249/2048) ≤ (-2414269149/5000000000)) ∧ ((8757009643/10000000000) ≤ Real.sin (4249/2048) ∧ Real.sin (4249/2048) ≤ (2189252411/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt412 : ((-6964901239/10000000000) ≤ Real.cos (8073/2048) ∧ Real.cos (8073/2048) ≤ (-3482450619/5000000000)) ∧ ((-1435132757/2000000000) ≤ Real.sin (8073/2048) ∧ Real.sin (8073/2048) ≤ (-896957973/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt413 : ((3840888327/5000000000) ≤ Real.cos (11445/2048) ∧ Real.cos (11445/2048) ≤ (1536355331/2000000000)) ∧ ((-6402367331/10000000000) ≤ Real.sin (11445/2048) ∧ Real.sin (11445/2048) ≤ (-640236733/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt414 : ((3560469121/5000000000) ≤ Real.cos (797/1024) ∧ Real.cos (797/1024) ≤ (7120938243/10000000000)) ∧ ((140416863/200000000) ≤ Real.sin (797/1024) ∧ Real.sin (797/1024) ≤ (7020843151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt415 : ((-5145920469/10000000000) ≤ Real.cos (1081/512) ∧ Real.cos (1081/512) ≤ (-1286480117/2500000000)) ∧ ((4287175717/5000000000) ≤ Real.sin (1081/512) ∧ Real.sin (1081/512) ≤ (1714870287/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt416 : ((-2456859157/2500000000) ≤ Real.cos (6815/2048) ∧ Real.cos (6815/2048) ≤ (-9827436627/10000000000)) ∧ ((-924863413/5000000000) ≤ Real.sin (6815/2048) ∧ Real.sin (6815/2048) ≤ (-73989073/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt417 : ((-2624995051/10000000000) ≤ Real.cos (9107/2048) ∧ Real.cos (9107/2048) ≤ (-52499901/200000000)) ∧ ((-9649321271/10000000000) ≤ Real.sin (9107/2048) ∧ Real.sin (9107/2048) ≤ (-964932127/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt418 : ((6965093017/10000000000) ≤ Real.cos (11229/2048) ∧ Real.cos (11229/2048) ≤ (3482546509/5000000000)) ∧ ((-7175477633/10000000000) ≤ Real.sin (11229/2048) ∧ Real.sin (11229/2048) ≤ (-56058419/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt419 : ((986492041/1000000000) ≤ Real.cos (337/2048) ∧ Real.cos (337/2048) ≤ (9864920411/10000000000)) ∧ ((25595187/156250000) ≤ Real.sin (337/2048) ∧ Real.sin (337/2048) ≤ (1638091969/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt420 : ((2414230141/5000000000) ≤ Real.cos (2185/2048) ∧ Real.cos (2185/2048) ≤ (4828460283/10000000000)) ∧ ((437852633/500000000) ≤ Real.sin (2185/2048) ∧ Real.sin (2185/2048) ≤ (8757052661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt421 : ((-3370242629/10000000000) ≤ Real.cos (3921/2048) ∧ Real.cos (3921/2048) ≤ (-842560657/2500000000)) ∧ ((4707479809/5000000000) ≤ Real.sin (3921/2048) ∧ Real.sin (3921/2048) ≤ (9414959619/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt422 : ((-2274778961/2500000000) ≤ Real.cos (2779/1024) ∧ Real.cos (2779/1024) ≤ (-9099115843/10000000000)) ∧ ((1037005631/2500000000) ≤ Real.sin (2779/1024) ∧ Real.sin (2779/1024) ≤ (165920901/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt423 : ((-4733226949/5000000000) ≤ Real.cos (3553/1024) ∧ Real.cos (3553/1024) ≤ (-9466453897/10000000000)) ∧ ((-3222770641/10000000000) ≤ Real.sin (3553/1024) ∧ Real.sin (3553/1024) ≤ (-40284633/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt424 : ((-2507697113/5000000000) ≤ Real.cos (8575/2048) ∧ Real.cos (8575/2048) ≤ (-200615769/400000000)) ∧ ((-8651347917/10000000000) ≤ Real.sin (8575/2048) ∧ Real.sin (8575/2048) ≤ (-2162836979/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt425 : ((780552533/5000000000) ≤ Real.cos (2493/512) ∧ Real.cos (2493/512) ≤ (1561105067/10000000000)) ∧ ((-4938697981/5000000000) ≤ Real.sin (2493/512) ∧ Real.sin (2493/512) ≤ (-9877395961/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt426 : ((7223138189/10000000000) ≤ Real.cos (1413/256) ∧ Real.cos (1413/256) ≤ (722313819/1000000000)) ∧ ((-3457827161/5000000000) ≤ Real.sin (1413/256) ∧ Real.sin (1413/256) ≤ (-6915654321/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt427 : ((4949623669/5000000000) ≤ Real.cos (12577/2048) ∧ Real.cos (12577/2048) ≤ (9899247339/10000000000)) ∧ ((-1415945669/10000000000) ≤ Real.sin (12577/2048) ∧ Real.sin (12577/2048) ≤ (-353986417/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt428 : ((4496485459/5000000000) ≤ Real.cos (927/2048) ∧ Real.cos (927/2048) ≤ (8992970919/10000000000)) ∧ ((4373382451/10000000000) ≤ Real.sin (927/2048) ∧ Real.sin (927/2048) ≤ (1093345613/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt429 : ((1040867487/2000000000) ≤ Real.cos (131/128) ∧ Real.cos (131/128) ≤ (1301084359/2500000000)) ∧ ((33355549/39062500) ≤ Real.sin (131/128) ∧ Real.sin (131/128) ≤ (1707804109/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt430 : ((-1226271/1250000000) ≤ Real.cos (3219/2048) ∧ Real.cos (3219/2048) ≤ (-9810167/10000000000)) ∧ ((2499998797/2500000000) ≤ Real.sin (3219/2048) ∧ Real.sin (3219/2048) ≤ (9999995189/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt431 : ((-4036071/8000000) ≤ Real.cos (1075/512) ∧ Real.cos (1075/512) ≤ (-5045088749/10000000000)) ∧ ((4317032531/5000000000) ≤ Real.sin (1075/512) ∧ Real.sin (1075/512) ≤ (8634065063/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt432 : ((-861187889/1000000000) ≤ Real.cos (2671/1024) ∧ Real.cos (2671/1024) ≤ (-8611878889/10000000000)) ∧ ((5082867497/10000000000) ≤ Real.sin (2671/1024) ∧ Real.sin (2671/1024) ≤ (2541433749/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt433 : ((-124884671/125000000) ≤ Real.cos (3173/1024) ∧ Real.cos (3173/1024) ≤ (-9990773679/10000000000)) ∧ ((214733141/5000000000) ≤ Real.sin (3173/1024) ∧ Real.sin (3173/1024) ≤ (429466283/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt434 : ((-4542405223/5000000000) ≤ Real.cos (7317/2048) ∧ Real.cos (7317/2048) ≤ (-1816962089/2000000000)) ∧ ((-4179260601/10000000000) ≤ Real.sin (7317/2048) ∧ Real.sin (7317/2048) ≤ (-20896303/50000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp435 : (358277/2097152) ≤ (((30:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (133/256) 133 256 (358277/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp436 : (((30:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2904555/16777216) :=
  rpow_hi 30 (by norm_num) (33/64) 132 256 (2904555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt437 : ((-6296782561/10000000000) ≤ Real.cos (129/32) ∧ Real.cos (129/32) ≤ (-39354891/62500000)) ∧ ((-7768560317/10000000000) ≤ Real.sin (129/32) ∧ Real.sin (129/32) ≤ (-1942140079/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp438 : (1408901/8388608) ≤ (((31:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (133/256) 133 256 (1408901/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp439 : (((31:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (713965/4194304) :=
  rpow_hi 31 (by norm_num) (33/64) 132 256 (713965/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (229349/16384) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (229349/16384) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (79486306357014650943/8192000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (79486306357014650943/8192000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3585849/1048576) (3587271/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (7005/2048) (711/1048576) (by norm_num) hx2
  have hc2r : (-9615681719/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9611947193/10000000000) := cos_encl2 _ (7005/2048) (isub (-9615681719/10000000000) (-9611947193/10000000000) (imul_py (-4806907781/5000000000) (-192276267/200000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1866157/10000000000) (1866157/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-275870887/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-27456707/100000000) := sin_encl2 _ (7005/2048) (iadd (-275870887/1000000000) (-27456707/100000000) (imul_py (-1376095051/5000000000) (-688047367/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-407423/625000000) (407423/625000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9615681719/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9611947193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-275870887/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-27456707/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6762594891/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1685421811/2500000000) := imul_px (-6762594891/10000000000) (-1685421811/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-77606689/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-77031023/400000000) := imul_px (-77606689/400000000) (-77031023/400000000) hp2 hs2 (by norm_num)
  have hS2 : (3237405109/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (814578189/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-77606689/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-77031023/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (125982814896764303561/8192000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (125982814896764303561/8192000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (737251/262144) (737821/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2881/1024) (285/262144) (by norm_num) hx3
  have hc3r : (-9470014897/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9463002147/10000000000) := cos_encl2 _ (2881/1024) (isub (-9470014897/10000000000) (-9463002147/10000000000) (imul_py (-236662783/250000000) (-2366626431/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3503577/10000000000) (3503577/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1606154089/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1616446927/5000000000) := sin_encl2 _ (2881/1024) (iadd (1606154089/5000000000) (1616446927/5000000000) (imul_nn (3222600063/10000000000) (3222601969/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-2058377/2000000000) (2058377/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9470014897/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9463002147/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1606154089/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1616446927/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5420790941/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5393577809/10000000000) := imul_px (-5420790941/10000000000) (-5393577809/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (22886281/125000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1850561157/10000000000) := imul_nn (22886281/125000000) (1850561157/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-272923229/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-2135265053/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-21852949/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-37607209/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (158972612714135949171/8192000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (158972612714135949171/8192000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (145825/262144) (146527/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (571/1024) (351/262144) (by norm_num) hx4
  have hc4r : (264940353/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (849226953/1000000000) := cos_encl2 _ (571/1024) (isub (264940353/312500000) (849226953/1000000000) (imul_nn (8485176609/10000000000) (8485184217/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-7085313/10000000000) (7085313/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5280292361/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (530301973/1000000000) := sin_encl2 _ (571/1024) (iadd (5280292361/10000000000) (530301973/1000000000) (imul_nn (5291653673/10000000000) (2645829209/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-355041/312500000) (355041/312500000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (264940353/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (849226953/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5280292361/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (530301973/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4170734649/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1050099241/2500000000) := imul_nn (4170734649/10000000000) (1050099241/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (519520197/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (327868597/1250000000) := imul_nn (519520197/2000000000) (327868597/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (1987348817/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2065131911/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (31104203/125000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1273867179/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (369122975778634418283/16384000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (369122975778634418283/16384000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (482309/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7539/2048) (187/131072) (by norm_num) hx5
  have hc5r : (-8586679547/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2143002817/2500000000) := cos_encl2 _ (7539/2048) (isub (-8586679547/10000000000) (-2143002817/2500000000) (imul_py (-4289674887/5000000000) (-8579341041/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-7329773/10000000000) (7329773/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2574911487/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2562668741/5000000000) := sin_encl2 _ (7539/2048) (iadd (-2574911487/5000000000) (-2562668741/5000000000) (imul_py (-5137582843/10000000000) (-5137577613/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-12240131/10000000000) (12240131/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8586679547/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2143002817/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2574911487/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2562668741/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3792099513/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3761893953/10000000000) := imul_px (-3792099513/10000000000) (-3761893953/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-142143429/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2249294299/10000000000) := imul_px (-142143429/625000000) (-2249294299/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-225593837/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-848381021/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (6688793/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (298440059/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (410938242507770974229/16384000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (410938242507770974229/16384000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1633607/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (6383/1024) (441/262144) (by norm_num) hx6
  have hc6r : (4993378777/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497111527/2500000000) := cos_encl2 _ (6383/1024) (isub (4993378777/5000000000) (2497111527/2500000000) (imul_nn (2496898691/2500000000) (4993804449/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-83721/1000000000) (83721/1000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-128616253/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240430183/5000000000) := sin_encl2 _ (6383/1024) (iadd (-128616253/2500000000) (-240430183/5000000000) (imul_py (-248831521/5000000000) (-3887987/78125000) pt12.2 hd6.1 (by norm_num)) (imul_px (-1680197/1000000000) (1680197/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4993378777/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2497111527/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-128616253/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-240430183/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1996180223/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (4021083969/10000000000) := imul_nn (1996180223/5000000000) (4021083969/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-103554997/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-192231351/10000000000) := imul_px (-103554997/5000000000) (-192231351/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (8750439/40000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2324321927/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (3465691/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (26552177/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (446292546775472769271/16384000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (446292546775472769271/16384000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1104565/524288) (1106251/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2159/1024) (843/524288) (by norm_num) hx7
  have hc7r : (-5134589089/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-638370099/1250000000) := cos_encl2 _ (2159/1024) (isub (-5134589089/10000000000) (-638370099/1250000000) (imul_py (-5120778251/10000000000) (-512077163/1000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-6905419/5000000000) (6905419/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8581145777/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (859762423/1000000000) := sin_encl2 _ (2159/1024) (iadd (8581145777/10000000000) (859762423/1000000000) (imul_nn (8589379451/10000000000) (2147347639/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-4116837/5000000000) (4116837/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5134589089/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-638370099/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8581145777/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (859762423/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1911413021/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1886730303/10000000000) := imul_px (-1911413021/10000000000) (-1886730303/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (317024321/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (128022793/400000000) := imul_nn (317024321/1000000000) (128022793/400000000) hp7 hs7 (by norm_num)
  have hS7 : (276196729/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (54698953/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (49643353/156250000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3306778533/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (476917838142514265449/16384000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (476917838142514265449/16384000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (260547/65536) (260797/65536) hx8r (by norm_num)
  have hd8 := dtrig _ (4073/1024) (125/65536) (by norm_num) hx8
  have hc8r : (-1343781869/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-669059471/1000000000) := cos_encl2 _ (4073/1024) (isub (-1343781869/2000000000) (-669059471/1000000000) (imul_py (-3352379063/5000000000) (-6704745929/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-14151219/10000000000) (14151219/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3716051097/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7406512073/10000000000) := sin_encl2 _ (4073/1024) (iadd (-3716051097/5000000000) (-7406512073/10000000000) (imul_py (-3709656941/5000000000) (-1483860077/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-1598539/1250000000) (1598539/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1343781869/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-669059471/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3716051097/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7406512073/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-73037951/312500000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1154267459/5000000000) := imul_px (-73037951/312500000) (-1154267459/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2585303003/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1277778171/5000000000) := imul_px (-2585303003/10000000000) (-1277778171/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-2061017703/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-935471647/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (591871589/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (751222191/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (125982814896817512529/4096000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (125982814896817512529/4096000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2948869/524288) (2950907/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11523/2048) (1019/524288) (by norm_num) hx9
  have hc9r : (3954053089/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7931853237/10000000000) := cos_encl2 _ (11523/2048) (isub (3954053089/5000000000) (7931853237/10000000000) (imul_nn (7919972227/10000000000) (1979996797/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-11866049/10000000000) (11866049/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3060310353/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6089822783/10000000000) := sin_encl2 _ (11523/2048) (iadd (-3060310353/5000000000) (-6089822783/10000000000) (imul_py (-6105227511/10000000000) (-3052607989/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-3078639/2000000000) (3078639/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3954053089/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7931853237/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3060310353/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6089822783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1284513123/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (129947703/500000000) := imul_nn (1284513123/5000000000) (129947703/500000000) hp9 hc9 (by norm_num)
  have hi9 : (-1002742459/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1978338961/10000000000) := imul_px (-1002742459/5000000000) (-1978338961/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (508008543/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (364005383/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1413613329/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-122711677/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (52809558849287678539/1638400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (52809558849287678539/1638400000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (856107/1048576) (860117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (419/512) (2005/1048576) (by norm_num) hx10
  have hc10r : (6820226809/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (856019649/1250000000) := cos_encl2 _ (419/512) (isub (6820226809/10000000000) (856019649/1250000000) (imul_nn (6834185753/10000000000) (854274781/1250000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-436217/312500000) (436217/312500000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7287174637/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3656661779/5000000000) := sin_encl2 _ (419/512) (iadd (7287174637/10000000000) (3656661779/5000000000) (imul_nn (912530303/1250000000) (7300255771/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-13067787/10000000000) (13067787/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6820226809/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (856019649/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7287174637/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3656661779/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2099325941/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (531742539/2500000000) := imul_nn (2099325941/10000000000) (531742539/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (11215283/50000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2271446247/10000000000) := imul_nn (11215283/50000000) (2271446247/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (651833621/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1427490461/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (829443271/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1044329477/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (274977441460409345233/8192000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (274977441460409345233/8192000000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1127561/524288) (1129847/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4409/2048) (1143/524288) (by norm_num) hx11
  have hc11r : (-1378866817/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1095806297/2000000000) := cos_encl2 _ (4409/2048) (isub (-1378866817/2500000000) (-1095806297/2000000000) (imul_py (-5497255909/10000000000) (-1374310711/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-18211359/10000000000) (18211359/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (834144861/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8365437593/10000000000) := sin_encl2 _ (4409/2048) (iadd (834144861/1000000000) (8365437593/10000000000) (imul_nn (334137327/400000000) (2088363257/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-2396913/2000000000) (2396913/2000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1378866817/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1095806297/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (834144861/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8365437593/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-326422631/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-321242809/2000000000) := imul_px (-326422631/2000000000) (-321242809/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (489070083/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1237732007/5000000000) := imul_nn (489070083/2000000000) (1237732007/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (975221329/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1248766877/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1637396843/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3519793491/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (569910855222013111987/16384000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (569910855222013111987/16384000000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3532063/1048576) (3536609/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6903/2048) (2273/1048576) (by norm_num) hx12
  have hc12r : (-24359577/25000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9733965847/10000000000) := cos_encl2 _ (6903/2048) (isub (-24359577/25000000) (-9733965847/10000000000) (imul_py (-1947781953/2000000000) (-4869443441/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-984207/2000000000) (984207/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-572818323/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2249045853/10000000000) := sin_encl2 _ (6903/2048) (iadd (-572818323/2500000000) (-2249045853/10000000000) (imul_py (-7094257/31250000) (-454031381/2000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-5277763/2500000000) (5277763/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-24359577/25000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9733965847/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-572818323/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2249045853/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-110348947/400000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2729306339/10000000000) := imul_px (-110348947/400000000) (-2729306339/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-648717123/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-630609887/10000000000) := imul_px (-648717123/10000000000) (-630609887/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-891751173/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-740269731/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2626076563/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (722295901/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (588268570184230920051/16384000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (588268570184230920051/16384000000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4707111/1048576) (4711641/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4599/1024) (2265/1048576) (by norm_num) hx13
  have hc13r : (-34607277/156250000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1086355781/5000000000) := cos_encl2 _ (4599/1024) (isub (-34607277/156250000) (-1086355781/5000000000) (imul_py (-438758241/2000000000) (-438757217/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-21074523/10000000000) (21074523/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-610070977/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9751635373/10000000000) := sin_encl2 _ (4599/1024) (iadd (-610070977/625000000) (-9751635373/10000000000) (imul_py (-2439099221/2500000000) (-9756374121/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-1184687/2500000000) (1184687/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-34607277/156250000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1086355781/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-610070977/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9751635373/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-301053237/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-292378951/5000000000) := imul_px (-301053237/5000000000) (-292378951/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1326771839/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2624529619/10000000000) := imul_px (-1326771839/5000000000) (-2624529619/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-119280441/500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-516324341/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-5493423/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (52930797/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (7565814493621433471/204800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (7565814493621433471/204800000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5794979/1048576) (5799773/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11323/2048) (2397/1048576) (by norm_num) hx14
  have hc14r : (7271311261/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3651320179/5000000000) := cos_encl2 _ (11323/2048) (isub (7271311261/10000000000) (3651320179/5000000000) (imul_nn (7286966289/10000000000) (728698533/1000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-3913757/2500000000) (3913757/2500000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1716250969/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1366334101/2000000000) := sin_encl2 _ (11323/2048) (iadd (-1716250969/2500000000) (-1366334101/2000000000) (imul_py (-3424173069/5000000000) (-6848328243/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-8328869/5000000000) (8328869/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7271311261/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3651320179/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1716250969/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1366334101/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (376831537/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (955943013/5000000000) := imul_nn (376831537/2000000000) (955943013/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-224663689/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-885118517/5000000000) := imul_px (-224663689/1250000000) (-885118517/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-100290227/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-76705669/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1824776627/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1505583049/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (621088605572375402579/16384000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (621088605572375402579/16384000000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (109641/524288) (112055/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (433/2048) (1207/524288) (by norm_num) hx15
  have hc15r : (2443117479/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (391286329/400000000) := cos_encl2 _ (433/2048) (isub (2443117479/2500000000) (391286329/400000000) (imul_nn (1955460223/2000000000) (4888663513/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-4831199/10000000000) (4831199/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1038013413/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (84842021/400000000) := sin_encl2 _ (433/2048) (iadd (1038013413/5000000000) (84842021/400000000) (imul_nn (1049267947/5000000000) (2098541457/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-5627267/2500000000) (5627267/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2443117479/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (391286329/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1038013413/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (84842021/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1222210831/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1236434421/5000000000) := imul_nn (1222210831/5000000000) (1236434421/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (259641881/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (536188399/10000000000) := imul_nn (259641881/5000000000) (536188399/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1942970527/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (72483047/312500000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-261098573/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-19387893/200000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (317945225428378086929/8192000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (317945225428378086929/8192000000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1166387/1048576) (1171405/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2283/2048) (2509/1048576) (by norm_num) hx16
  have hc16r : (4382559683/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2212768401/5000000000) := cos_encl2 _ (2283/2048) (isub (4382559683/10000000000) (2212768401/5000000000) (imul_nn (2202020969/5000000000) (4404054547/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-4296451/2000000000) (4296451/2000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8967426363/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2247131959/2500000000) := sin_encl2 _ (2283/2048) (iadd (8967426363/10000000000) (2247131959/2500000000) (imul_nn (1122245531/1250000000) (8977989951/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-2107577/2000000000) (2107577/2000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4382559683/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2212768401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8967426363/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2247131959/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1060612547/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (135334659/1250000000) := imul_nn (1060612547/10000000000) (135334659/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (434036983/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (109949089/500000000) := imul_nn (434036983/2000000000) (109949089/500000000) hp16 hs16 (by norm_num)
  have hS16 : (1501791537/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (425266847/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (17293841/200000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (122958713/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (162448661811433373831/4096000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (19832493408399777/500000000000000) := imul_nn (162448661811433373831/4096000000000000000) (19832493408399777/500000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1028063/524288) (1030689/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (4021/2048) (1313/524288) (by norm_num) hx17
  have hc17r : (-48111203/125000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3802607677/10000000000) := cos_encl2 _ (4021/2048) (isub (-48111203/125000000) (-3802607677/10000000000) (imul_py (-1912878979/5000000000) (-3825745959/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-11569141/5000000000) (11569141/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (922963109/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9248822131/10000000000) := sin_encl2 _ (4021/2048) (iadd (922963109/1000000000) (9248822131/10000000000) (imul_nn (9239212123/10000000000) (4619620549/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-9581033/10000000000) (9581033/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-48111203/125000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3802607677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (922963109/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9248822131/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-114132459/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-223037283/2500000000) := imul_px (-114132459/1250000000) (-223037283/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (433082141/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1097032237/5000000000) := imul_nn (433082141/2000000000) (1097032237/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (1045261701/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (627496411/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (606020551/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (855912901/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (82862984037688966147/2048000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1011630115263971/25000000000000) := imul_nn (82862984037688966147/2048000000000000000) (1011630115263971/25000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2895373/1048576) (2900467/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1415/512) (2547/1048576) (by norm_num) hx18
  have hc18r : (-1162912663/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4642674173/5000000000) := cos_encl2 _ (1415/512) (isub (-1162912663/1250000000) (-4642674173/5000000000) (imul_py (-1858867707/2000000000) (-1858862223/2000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-8962769/10000000000) (8962769/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1833650391/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (148498549/400000000) := sin_encl2 _ (1415/512) (iadd (1833650391/5000000000) (148498549/400000000) (imul_nn (368987681/1000000000) (3689887697/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-5644007/2500000000) (5644007/2500000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1162912663/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4642674173/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1833650391/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (148498549/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-2143849617/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2115687283/10000000000) := imul_px (-2143849617/10000000000) (-2115687283/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (208900661/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (85549889/1000000000) := imul_nn (208900661/2500000000) (85549889/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (-10665243/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (394298361/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3865705399/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2139575247/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (675304135432628030151/16384000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2576384106771419/62500000000000) := imul_nn (675304135432628030151/16384000000000000000) (2576384106771419/62500000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3688863/1048576) (3694177/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (3605/1024) (2657/1048576) (by norm_num) hx19
  have hc19r : (-9300038057/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9281261693/10000000000) := cos_encl2 _ (3605/1024) (isub (-9300038057/10000000000) (-9281261693/10000000000) (imul_py (-9290664789/10000000000) (-9290634961/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-2343317/2500000000) (2343317/2500000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-232666857/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3675574367/10000000000) := sin_encl2 _ (3605/1024) (iadd (-232666857/625000000) (-3675574367/10000000000) (imul_py (-1849563989/5000000000) (-3699116101/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-11770867/5000000000) (11770867/5000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9300038057/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9281261693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-232666857/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3675574367/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-521264247/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1028524207/5000000000) := imul_px (-521264247/2500000000) (-1028524207/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-834617929/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-203658583/2500000000) := imul_px (-834617929/10000000000) (-203658583/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-2138383203/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1662750053/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (303108747/1000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1732258081/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (687068201207118235101/16384000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (20970125914884209/500000000000000) := imul_nn (687068201207118235101/16384000000000000000) (20970125914884209/500000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (555247/131072) (555921/131072) hx20r (by norm_num)
  have hd20 := dtrig _ (8681/2048) (337/131072) (by norm_num) hx20
  have hc20r : (-91679677/200000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4538207033/10000000000) := cos_encl2 _ (8681/2048) (isub (-91679677/200000000) (-4538207033/10000000000) (imul_py (-228055149/500000000) (-4561087903/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-2288087/1000000000) (2288087/1000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-891095961/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4443738017/5000000000) := sin_encl2 _ (8681/2048) (iadd (-891095961/1000000000) (-4443738017/5000000000) (imul_py (-889923253/1000000000) (-4449601557/5000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-293177/250000000) (293177/250000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-91679677/200000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4538207033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-891095961/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4443738017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-250324933/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-122470807/1250000000) := imul_px (-250324933/2500000000) (-122470807/1250000000) hp20 hc20 (by norm_num)
  have hi20 : (-973230029/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-959371271/5000000000) := imul_px (-973230029/5000000000) (-959371271/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-627936587/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2642516509/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (271156853/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (77288681/500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (698258176569213294869/16384000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (133197856650439/3125000000000) := imul_nn (698258176569213294869/16384000000000000000) (133197856650439/3125000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5158135/1048576) (5163785/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (315/64) (2825/1048576) (by norm_num) hx21
  have hc21r : (2053211981/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (131620259/625000000) := cos_encl2 _ (315/64) (isub (2053211981/10000000000) (131620259/625000000) (imul_nn (4061649/19531250) (2079571837/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-26352307/10000000000) (26352307/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-611686371/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4887870581/5000000000) := sin_encl2 _ (315/64) (iadd (-611686371/625000000) (-4887870581/5000000000) (imul_py (-9781379299/10000000000) (-9781343799/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-5602637/10000000000) (5602637/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (2053211981/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (131620259/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-611686371/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4887870581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (432343699/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (448748997/10000000000) := imul_nn (432343699/10000000000) (448748997/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1042748461/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1029236177/5000000000) := imul_px (-1042748461/5000000000) (-1029236177/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-676834809/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-274220939/1250000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-100086951/1000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-256349367/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (708927495635060140177/16384000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (21637297173514491/500000000000000) := imul_nn (708927495635060140177/16384000000000000000) (21637297173514491/500000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2920293/524288) (2923163/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11413/2048) (1435/524288) (by norm_num) hx22
  have hc22r : (3781463851/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7598655977/10000000000) := cos_encl2 _ (11413/2048) (isub (3781463851/5000000000) (7598655977/10000000000) (imul_nn (7580777641/10000000000) (3790403019/5000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-17849939/10000000000) (17849939/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3271178847/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1625208811/2500000000) := sin_encl2 _ (11413/2048) (iadd (-3271178847/5000000000) (-1625208811/2500000000) (imul_py (-1630402171/2500000000) (-3260792127/5000000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-2074901/1000000000) (2074901/1000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3781463851/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7598655977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3271178847/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1625208811/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1555058471/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1581386903/10000000000) := imul_nn (1555058471/10000000000) (1581386903/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1361556413/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-668337667/5000000000) := imul_px (-1361556413/10000000000) (-668337667/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-230456153/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-612380609/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2362425923/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-462343517/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3413641/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (359561231464459058947/8192000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (21948459511510329/500000000000000) := imul_nn (359561231464459058947/8192000000000000000) (21948459511510329/500000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6493449/1048576) (6499063/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (793/128) (2807/1048576) (by norm_num) hx23
  have hc23r : (4979515847/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (311367687/312500000) := cos_encl2 _ (793/128) (isub (4979515847/5000000000) (311367687/312500000) (imul_nn (77823289/78125000) (4980708343/5000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-1174649/5000000000) (1174649/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-113032999/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-425464071/5000000000) := sin_encl2 _ (793/128) (iadd (-113032999/1250000000) (-425464071/5000000000) (imul_py (-21939941/250000000) (-438797247/5000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-1666647/625000000) (1666647/625000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4979515847/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (311367687/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-113032999/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-425464071/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1000841009/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (2027316099/10000000000) := imul_nn (1000841009/5000000000) (2027316099/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-183989563/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-85514717/5000000000) := imul_px (-183989563/10000000000) (-85514717/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (849401253/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (141493549/1000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1273207743/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1010201751/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (208791/1048576) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (728883467936254332349/16384000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (22246376812441901/500000000000000) := imul_nn (728883467936254332349/16384000000000000000) (22246376812441901/500000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (529697/1048576) (535263/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (65/128) (2783/1048576) (by norm_num) hx24
  have hc24r : (4362583197/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4375504479/5000000000) := cos_encl2 _ (65/128) (isub (4362583197/5000000000) (4375504479/5000000000) (imul_nn (8738072287/10000000000) (1747620613/2000000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-12905893/10000000000) (12905893/10000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4839460803/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (977172221/2000000000) := sin_encl2 _ (65/128) (iadd (4839460803/10000000000) (977172221/2000000000) (imul_nn (486265239/1000000000) (2431334759/5000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-23191587/10000000000) (23191587/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4362583197/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4375504479/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4839460803/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (977172221/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1715905629/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1742488777/10000000000) := imul_nn (1715905629/10000000000) (1742488777/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (29741761/312500000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (972865893/10000000000) := imul_nn (29741761/312500000) (972865893/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (1282653441/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3157424267/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-797339567/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-1047537609/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3272117/16777216) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (92280743944685037043/2048000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (22532130774083693/500000000000000) := imul_nn (92280743944685037043/2048000000000000000) (22532130774083693/500000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (282127/262144) (283633/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (1105/1024) (753/262144) (by norm_num) hx25
  have hc25r : (2347932163/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4746527353/10000000000) := cos_encl2 _ (1105/1024) (isub (2347932163/5000000000) (4746527353/10000000000) (imul_nn (47211861/100000000) (4721205579/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-12660887/5000000000) (12660887/5000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8801742043/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2207225357/2500000000) := sin_encl2 _ (1105/1024) (iadd (8801742043/10000000000) (2207225357/2500000000) (imul_nn (8815303551/10000000000) (110191749/125000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-3390377/2500000000) (3390377/2500000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (2347932163/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (4746527353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8801742043/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (2207225357/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (904405331/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (925731233/10000000000) := imul_nn (904405331/10000000000) (925731233/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (21189769/125000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (430482603/2500000000) := imul_nn (21189769/125000000) (430482603/2500000000) hp25 hs25 (by norm_num)
  have hS25 : (3469712213/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (8166311/20000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (50251193/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (674392803/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (400949/2097152) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26r : (747241182898472140413/16384000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (22806675766156667/500000000000000) := imul_nn (747241182898472140413/16384000000000000000) (22806675766156667/500000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1704649/1048576) (1710391/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3335/2048) (2871/1048576) (by norm_num) hx26
  have hc26r : (-603232157/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548560901/10000000000) := cos_encl2 _ (3335/2048) (isub (-603232157/10000000000) (-548560901/10000000000) (imul_py (-575897609/10000000000) (-575895449/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-6833637/2500000000) (6833637/2500000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (1996357819/2000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9984980133/10000000000) := sin_encl2 _ (3335/2048) (iadd (1996357819/2000000000) (9984980133/10000000000) (imul_nn (9983365903/10000000000) (399336133/400000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-197101/1250000000) (197101/1250000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-603232157/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-548560901/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (1996357819/2000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9984980133/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-115330377/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-51775723/5000000000) := imul_px (-115330377/10000000000) (-51775723/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (1884255149/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1909002209/10000000000) := imul_nn (1884255149/10000000000) (1909002209/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (838595459/2500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (1989802027/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (396951507/2000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (645848753/2500000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1553223/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (196669/1048576) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27r : (94487111172626264627/2048000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (23070858062036603/500000000000000) := imul_nn (94487111172626264627/2048000000000000000) (23070858062036603/500000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (1129307/524288) (1132197/524288) hx27r (by norm_num)
  have hd27 := dtrig _ (4417/2048) (1445/524288) (by norm_num) hx27
  have hc27r : (-5552808311/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5506859807/10000000000) := cos_encl2 _ (4417/2048) (isub (-5552808311/10000000000) (-5506859807/10000000000) (imul_py (-5529844561/10000000000) (-5529823557/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_px (-18371/8000000) (18371/8000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8316643139/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2086789151/2500000000) := sin_encl2 _ (4417/2048) (iadd (8316643139/10000000000) (2086789151/2500000000) (imul_nn (520742753/625000000) (1666383139/2000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-15240909/10000000000) (15240909/10000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-5552808311/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-5506859807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8316643139/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (2086789151/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-1041474589/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1019642509/10000000000) := imul_px (-1041474589/10000000000) (-1019642509/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (769949043/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (391394363/2500000000) := imul_nn (769949043/5000000000) (391394363/2500000000) hp27 hs27 (by norm_num)
  have hS27 : (2312907247/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (591992309/2000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3524655621/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (259310779/625000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1524585/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (772281/4194304) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28r : (382118886101977949021/8192000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2915678946404091/62500000000000) := imul_nn (382118886101977949021/8192000000000000000) (2915678946404091/62500000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (2792431/1048576) (2798609/1048576) hx28r (by norm_num)
  have hd28 := dtrig _ (1365/512) (3089/1048576) (by norm_num) hx28
  have hc28r : (-8903774611/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8876760337/10000000000) := cos_encl2 _ (1365/512) (isub (-8903774611/10000000000) (-8876760337/10000000000) (imul_py (-8890286763/10000000000) (-1778049637/2000000000) pt78.1 hd28.1 (by norm_num)) (imul_px (-1685981/1250000000) (1685981/1250000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (227615271/500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (115117627/250000000) := sin_encl2 _ (1365/512) (iadd (227615271/500000000) (115117627/250000000) (imul_nn (1144623829/2500000000) (286157199/625000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-3273737/1250000000) (3273737/1250000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-8903774611/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-8876760337/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (227615271/500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (115117627/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-1639417639/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1613304097/10000000000) := imul_px (-1639417639/10000000000) (-1613304097/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (413678679/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (847846567/10000000000) := imul_nn (413678679/5000000000) (847846567/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (84186201/1250000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (168332181/1250000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (4352012979/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4996819031/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2994905/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (758641/4194304) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29r : (96535741413918857659/2048000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (188568566479293/4000000000000) := imul_nn (96535741413918857659/2048000000000000000) (188568566479293/4000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (3307513/1048576) (3313671/1048576) hx29r (by norm_num)
  have hd29 := dtrig _ (3233/1024) (3079/1048576) (by norm_num) hx29
  have hc29r : (-499961849/500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9998275773/10000000000) := cos_encl2 _ (3233/1024) (isub (-499961849/500000000) (-9998275773/10000000000) (imul_py (-999877793/1000000000) (-9998734823/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-9181/200000000) (9181/200000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (-37138553/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-63486001/5000000000) := sin_encl2 _ (3233/1024) (iadd (-37138553/2000000000) (-63486001/5000000000) (imul_py (-156332721/10000000000) (-78166023/5000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-7340011/2500000000) (7340011/2500000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-499961849/500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9998275773/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (-37138553/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-63486001/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-1808603083/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-892397347/5000000000) := imul_px (-1808603083/10000000000) (-892397347/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (-16793507/5000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-22665803/10000000000) := imul_px (-16793507/5000000000) (-22665803/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-45404539/400000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-219068623/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (863685193/2000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (1243538307/2500000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2943397/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2982769/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30r : (780061218286616622941/16384000000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (23808381671641399/500000000000000) := imul_nn (780061218286616622941/16384000000000000000) (23808381671641399/500000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (3805131/1048576) (3811381/1048576) hx30r (by norm_num)
  have hd30 := dtrig _ (3719/1024) (3125/1048576) (by norm_num) hx30
  have hc30r : (-883621551/1000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404056023/5000000000) := cos_encl2 _ (3719/1024) (isub (-883621551/1000000000) (-4404056023/5000000000) (imul_py (-1102772921/1250000000) (-2205536047/2500000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-7016071/5000000000) (7016071/5000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-4734697473/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18728369/40000000) := sin_encl2 _ (3719/1024) (iadd (-4734697473/10000000000) (-18728369/40000000) (imul_py (-4708405317/10000000000) (-2354192203/5000000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-6573039/2500000000) (6573039/2500000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-883621551/1000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-4404056023/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-4734697473/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-18728369/40000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-785481623/5000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-309059269/2000000000) := imul_px (-785481623/5000000000) (-309059269/2000000000) hp30 hc30 (by norm_num)
  have hi30 : (-210441781/2500000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-164285377/2000000000) := imul_px (-210441781/2500000000) (-164285377/2000000000) hp30 hs30 (by norm_num)
  have hS30 : (-2706076721/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-1983433591/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (3476658841/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (4152726343/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1447211/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (1466757/8388608) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31r : (787581531361246556451/16384000000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (751184700981323/15625000000000) := imul_nn (787581531361246556451/16384000000000000000) (751184700981323/15625000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (4286431/1048576) (4292641/1048576) hx31r (by norm_num)
  have hd31 := dtrig _ (4189/1024) (3105/1048576) (by norm_num) hx31
  have hc31r : (-1461796179/2500000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5799012757/10000000000) := cos_encl2 _ (4189/1024) (isub (-1461796179/2500000000) (-5799012757/10000000000) (imul_py (-2911555751/5000000000) (-5823085971/10000000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-12036607/5000000000) (12036607/5000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-8146903203/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8112381243/10000000000) := sin_encl2 _ (4189/1024) (iadd (-8146903203/10000000000) (-8112381243/10000000000) (imul_py (-1625932009/2000000000) (-8129624401/10000000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-8621579/5000000000) (8621579/5000000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-1461796179/2500000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-5799012757/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-8146903203/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-8112381243/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-511193223/5000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-1000451451/10000000000) := imul_px (-511193223/5000000000) (-1000451451/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-1424494661/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-349889021/2500000000) := imul_px (-1424494661/10000000000) (-349889021/2500000000) hp31 hs31 (by norm_num)
  have hS31 : (-3728463167/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-1491942521/5000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (102608209/500000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (2753170259/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2847777/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1443299/8388608) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32r : (794863063570997164871/16384000000000000000) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (24260151319604403/500000000000000) := imul_nn (794863063570997164871/16384000000000000000) (24260151319604403/500000000000000) hT hL32 (by norm_num)
  have hx32 := ared 7 (4752449/1048576) (4758463/1048576) hx32r (by norm_num)
  have hd32 := dtrig _ (1161/256) (3007/1048576) (by norm_num) hx32
  have hc32r : (-1791291079/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-433707071/2500000000) := cos_encl2 _ (1161/256) (isub (-1791291079/10000000000) (-433707071/2500000000) (imul_py (-1763063307/10000000000) (-220382007/1250000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-7056943/2500000000) (7056943/2500000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32r : (-4924204709/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-614891067/625000000) := sin_encl2 _ (1161/256) (iadd (-4924204709/5000000000) (-614891067/625000000) (imul_py (-9843353483/10000000000) (-9843313007/10000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-1011187/2000000000) (1011187/2000000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hc32 : (-1791291079/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-433707071/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc32r; exact hc32r
  have hs32 : (-4924204709/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-614891067/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs32r; exact hs32r
  have hr32 : (-308199957/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-29447103/1000000000) := imul_px (-308199957/10000000000) (-29447103/1000000000) hp32 hc32 (by norm_num)
  have hi32 : (-84723231/500000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1669953001/10000000000) := imul_px (-84723231/500000000) (-1669953001/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-1009165781/2500000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-409794509/1250000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (8942489/250000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (541608629/5000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have e1 := imul_nx (8003799/50000000) (496698783/2500000000) hM hS32 (by norm_num)
  have e2 := imul_nn (5007204369/10000000000) (3791260403/2500000000) hT hI32 (by norm_num)
  have e3 := icmul (-308199957/312500000) (-29447103/31250000) (((32:ℕ)):ℝ) (by positivity) hr32 (by norm_num)
  have hPR : (-650886891/2000000000) ≤ PRe 32 σ t ∧ PRe 32 σ t ≤ (966095473/1250000000) := iadd (-650886891/2000000000) (966095473/1250000000) (iadd (6607964169/10000000000) (2143979593/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-7064160467/1250000000) (-45891582443/10000000000) hT hS32 (by norm_num)
  have f2 := imul_py (-106629199/2000000000) (-43664497/2500000000) hM hI32 (by norm_num)
  have f3 := icmul (-84723231/15625000) (-1669953001/312500000) (((32:ℕ)):ℝ) (by positivity) hi32 (by norm_num)
  have hPI : (-725032429/2500000000) ≤ PIm 32 σ t ∧ PIm 32 σ t ≤ (277013481/312500000) := isub (-725032429/2500000000) (277013481/312500000) (isub (-14084656437/2500000000) (-1417451139/312500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (131/256) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (71892341/5000000000) (151692167/10000000000) hM hr32 (by norm_num)
  have u2 := imul_px (-593062617/250000000) (-365259219/156250000) hT hi32 (by norm_num)
  have hY := iadd (-11789359999/5000000000) (-23224897849/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2157399699/5000000000) (-2061054573/5000000000) hT hr32 (by norm_num)
  have v2 := imul_nx (407703369/5000000000) (416997153/5000000000) hM hi32 (by norm_num)
  have hYI := isub (-643599213/1250000000) (-1234378971/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-2518615723/10000000000) (-1239776611/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1962518615723/10000000000) (-981009077299/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2187242507/10000000000) (21/64) hT h2s (by norm_num)
  have g1 := imul_nx (28887875343/5000000000) (30242407649/5000000000) hw hr32 (by norm_num)
  have g2 := imul_px (-138999051/2500000000) (-182629609/5000000000) hwi hi32 (by norm_num)
  have hZ := iadd (28609877241/5000000000) (751494451/125000000) g1 g2 (by norm_num)
  have g3 := imul_px (-101128111/10000000000) (-12881591/2000000000) hwi hr32 (by norm_num)
  have g4 := imul_nx (10238994079/312500000) (83135459011/2500000000) hw hi32 (by norm_num)
  have hZI := isub (-66528592831/2000000000) (-327712218483/10000000000) g3 g4 (by norm_num)
  have hPR2 : (4253512123/5000000000) ≤ PRe2 32 σ t ∧ PRe2 32 σ t ≤ (19674685127/10000000000) := PRe2_encl 32 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-648814747/5000000000) ≤ PIm2 32 σ t ∧ PIm2 32 σ t ≤ (10585411009/10000000000) := PIm2_encl 32 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4253512123/5000000000)^2 ≤ PRe2 32 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 32 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 32 σ t (65/128) (131/256) (14) (1443299/8388608) (4253512123/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp32.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (57317/4096) ≤ t) (h4 : t ≤ (229295/16384)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57317/4096) ≤ t ∧ t ≤ (229295/16384) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp94 rp95 h1 h2
  have hx2r : (19864558474050502719/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (15893518276669643203/1638400000000000000) := imul_nn (19864558474050502719/2048000000000000000) (15893518276669643203/1638400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3582255/1048576) (3583697/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3499/1024) (721/1048576) (by norm_num) hx2
  have hc2r : (-4812518043/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2405323553/2500000000) := cos_encl2 _ (3499/1024) (isub (-4812518043/5000000000) (-2405323553/2500000000) (imul_py (-9623166287/10000000000) (-9623164011/10000000000) pt93.1 hd2.1 (by norm_num)) (imul_nx (-1869799/10000000000) (1869799/10000000000) pt93.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-436149/1600000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1356348421/5000000000) := sin_encl2 _ (3499/1024) (iadd (-436149/1600000) (-1356348421/5000000000) (imul_py (-42489287/156250000) (-679828431/2500000000) pt93.2 hd2.1 (by norm_num)) (imul_nx (-3308441/5000000000) (3308441/5000000000) pt93.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4812518043/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2405323553/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-436149/1600000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1356348421/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3375435241/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1682499081/2500000000) := imul_px (-3375435241/5000000000) (-1682499081/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-191193141/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-948751767/5000000000) := imul_px (-191193141/1000000000) (-948751767/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1624564759/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (817500919/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-191193141/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-948751767/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp97 rp98 h1 h2
  have hx3r : (31484580274768320713/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (50381260946071625141/3276800000000000000) := imul_nn (31484580274768320713/2048000000000000000) (50381260946071625141/3276800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2943309/1048576) (2945715/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5751/2048) (1203/1048576) (by norm_num) hx3
  have hc3r : (-4726410717/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4722652131/5000000000) := cos_encl2 _ (5751/2048) (isub (-4726410717/5000000000) (-4722652131/5000000000) (imul_py (-4724532979/5000000000) (-4724529869/5000000000) pt96.1 hd3.1 (by norm_num)) (imul_px (-938869/2500000000) (938869/2500000000) pt96.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (815639493/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (205265087/625000000) := sin_encl2 _ (5751/2048) (iadd (815639493/2500000000) (205265087/625000000) (imul_nn (818349651/2500000000) (81835019/250000000) pt96.2 hd3.1 (by norm_num)) (imul_nx (-1355079/1250000000) (1355079/1250000000) pt96.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4726410717/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4722652131/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (815639493/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (205265087/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5387777979/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2680218503/5000000000) := imul_px (-5387777979/10000000000) (-2680218503/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (925790001/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1871902857/10000000000) := imul_nn (925790001/5000000000) (1871902857/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2138648461/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-209043333/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-3771963/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-25600677/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp100 rp101 h1 h2
  have hx4r : (39729116948127657843/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3178703655331892501/163840000000000000) := imul_nn (39729116948127657843/2048000000000000000) (3178703655331892501/163840000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (576113/1048576) (578959/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (141/256) (1423/1048576) (by norm_num) hx4
  have hc4r : (1702809793/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8528261439/10000000000) := cos_encl2 _ (141/256) (isub (1702809793/2000000000) (8528261439/10000000000) (imul_nn (4260575639/5000000000) (4260579563/5000000000) pt99.1 hd4.1 (by norm_num)) (imul_px (-7102313/10000000000) (7102313/10000000000) pt99.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2610981169/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (209803797/400000000) := sin_encl2 _ (141/256) (iadd (2610981169/5000000000) (209803797/400000000) (imul_nn (5233526221/10000000000) (2616765521/5000000000) pt99.2 hd4.1 (by norm_num)) (imul_px (-11563883/10000000000) (11563883/10000000000) pt99.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1702809793/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8528261439/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2610981169/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (209803797/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4165803993/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (524427253/1250000000) := imul_nn (4165803993/10000000000) (524427253/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (255503247/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (258028743/1000000000) := imul_nn (255503247/1000000000) (258028743/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (506788883/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1052492347/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1247340531/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2554686753/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp103 rp104 h1 h2
  have hx5r : (92248152826931832939/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (7380721322635620641/327680000000000000) := imul_nn (92248152826931832939/4096000000000000000) (7380721322635620641/327680000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (962583/262144) (963305/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7523/2048) (361/262144) (by norm_num) hx5
  have hc5r : (-862620739/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-430611713/500000000) := cos_encl2 _ (7523/2048) (isub (-862620739/1000000000) (-430611713/500000000) (imul_py (-538701557/625000000) (-4309608369/5000000000) pt102.1 hd5.1 (by norm_num)) (imul_nx (-3491239/5000000000) (3491239/5000000000) pt102.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5082270153/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-158078943/312500000) := sin_encl2 _ (7523/2048) (iadd (-5082270153/10000000000) (-158078943/312500000) (imul_py (-5070400569/10000000000) (-63379947/125000000) pt102.2 hd5.1 (by norm_num)) (imul_nx (-741849/625000000) (741849/625000000) pt102.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-862620739/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-430611713/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5082270153/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-158078943/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-757136183/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1877929533/5000000000) := imul_px (-757136183/2000000000) (-1877929533/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1115197691/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2206060683/10000000000) := imul_px (-1115197691/5000000000) (-2206060683/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1758525383/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-412718593/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3303571/125000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (34862607/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp106 rp107 h1 h2
  have hx6r : (102698277497690894357/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (16433659499874037751/655360000000000000) := imul_nn (102698277497690894357/4096000000000000000) (16433659499874037751/655360000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1631321/262144) (1632167/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (3187/512) (423/262144) (by norm_num) hx6
  have hc6r : (9981891557/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9983793857/10000000000) := cos_encl2 _ (3187/512) (isub (9981891557/10000000000) (9983793857/10000000000) (imul_nn (623927263/625000000) (4991424603/5000000000) pt105.1 hd6.1 (by norm_num)) (imul_nx (-944651/10000000000) (944651/10000000000) pt105.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-75191613/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-11386303/200000000) := sin_encl2 _ (3187/512) (iadd (-75191613/1250000000) (-11386303/200000000) (imul_py (-585424409/10000000000) (-117084729/2000000000) pt105.2 hd6.1 (by norm_num)) (imul_px (-3221699/2000000000) (3221699/2000000000) pt105.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9981891557/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9983793857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-75191613/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-11386303/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1981291909/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3991178639/10000000000) := imul_nn (1981291909/5000000000) (3991178639/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-240472241/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-5650129/250000000) := imul_px (-240472241/10000000000) (-5650129/250000000) hp6 hs6 (by norm_num)
  have hS6 : (440811687/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2340304267/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23813439/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (12262091/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp109 rp110 h1 h2
  have hx7r : (111533732013349841143/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (22309373381392114809/819200000000000000) := imul_nn (111533732013349841143/4096000000000000000) (22309373381392114809/819200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2198737/1048576) (2202415/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2149/1024) (1839/1048576) (by norm_num) hx7
  have hc7r : (-5051805759/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-156921743/312500000) := cos_encl2 _ (2149/1024) (isub (-5051805759/10000000000) (-156921743/312500000) (imul_py (-5036654641/10000000000) (-2518323447/5000000000) pt108.1 hd7.1 (by norm_num)) (imul_px (-7575559/5000000000) (7575559/5000000000) pt108.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8630141181/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8647821111/10000000000) := sin_encl2 _ (2149/1024) (iadd (8630141181/10000000000) (8647821111/10000000000) (imul_nn (4319487251/5000000000) (863898779/1000000000) pt108.2 hd7.1 (by norm_num)) (imul_nx (-8833321/10000000000) (8833321/10000000000) pt108.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5051805759/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-156921743/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8630141181/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8647821111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-233294397/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-920554003/5000000000) := imul_px (-233294397/1250000000) (-920554003/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1582100507/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (798719629/2500000000) := imul_nn (1582100507/5000000000) (798719629/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (337703259/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (499196261/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3188014453/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1658749713/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp112 rp113 h1 h2
  have hx8r : (119187350844409568617/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (95361109659936459493/3276800000000000000) := imul_nn (119187350844409568617/4096000000000000000) (95361109659936459493/3276800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1039507/262144) (1040493/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8125/2048) (493/262144) (by norm_num) hx8
  have hc8r : (-6794304343/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6766646199/10000000000) := cos_encl2 _ (8125/2048) (isub (-6794304343/10000000000) (-6766646199/10000000000) (imul_py (-6780481267/10000000000) (-271218771/400000000) pt111.1 hd8.1 (by norm_num)) (imul_nx (-3455769/2500000000) (3455769/2500000000) pt111.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-736292677/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3668705201/5000000000) := sin_encl2 _ (8125/2048) (iadd (-736292677/1000000000) (-3668705201/5000000000) (imul_py (-3675087543/5000000000) (-3675081043/5000000000) pt111.2 hd8.1 (by norm_num)) (imul_nx (-3187921/2500000000) (3187921/2500000000) pt111.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6794304343/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6766646199/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-736292677/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3668705201/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-146520069/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2315887817/10000000000) := imul_px (-146520069/625000000) (-2315887817/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-508103957/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2511232131/10000000000) := imul_px (-508103957/2000000000) (-2511232131/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-401323569/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-454172889/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (161873667/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (161253459/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp115 rp116 h1 h2
  have hx9r : (31484580274781618257/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (100762521892102573349/3276800000000000000) := imul_nn (31484580274781618257/1024000000000000000) (100762521892102573349/3276800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (735825/131072) (736303/131072) hx9r (by norm_num)
  have hd9 := dtrig _ (11501/2048) (239/131072) (by norm_num) hx9
  have hc9r : (392132401/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1966308727/2500000000) := cos_encl2 _ (11501/2048) (isub (392132401/500000000) (1966308727/2500000000) (imul_nn (1570786987/2000000000) (7853947993/10000000000) pt114.1 hd9.1 (by norm_num)) (imul_nx (-2257383/2000000000) (2257383/2000000000) pt114.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3102136349/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-617562023/1000000000) := sin_encl2 _ (11501/2048) (iadd (-3102136349/5000000000) (-617562023/1000000000) (imul_py (-618995161/1000000000) (-3094970659/5000000000) pt114.2 hd9.1 (by norm_num)) (imul_px (-223767/156250000) (223767/156250000) pt114.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (392132401/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1966308727/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3102136349/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-617562023/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (126299389/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (638775359/2500000000) := imul_nn (126299389/500000000) (638775359/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-1007760497/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-99453279/500000000) := imul_px (-1007760497/5000000000) (-99453279/500000000) hp9 hs9 (by norm_num)
  have hS9 : (103873987/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (18460247/250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-684013163/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-236559657/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp118 rp119 h1 h2
  have hx10r : (13197726977508608587/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (52797124889827430871/1638400000000000000) := imul_nn (13197726977508608587/409600000000000000) (52797124889827430871/1638400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (422095/524288) (424241/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1653/2048) (1073/524288) (by norm_num) hx10
  have hc10r : (862619223/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (277221337/400000000) := cos_encl2 _ (1653/2048) (isub (862619223/1250000000) (277221337/400000000) (imul_nn (3457868181/5000000000) (6915750847/10000000000) pt117.1 hd10.1 (by norm_num)) (imul_px (-7391289/5000000000) (7391289/5000000000) pt117.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1802219243/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3618599723/5000000000) := sin_encl2 _ (1653/2048) (iadd (1802219243/2500000000) (3618599723/5000000000) (imul_nn (1444606129/2000000000) (7223045773/10000000000) pt117.2 hd10.1 (by norm_num)) (imul_px (-14153673/10000000000) (14153673/10000000000) pt117.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (862619223/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (277221337/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1802219243/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3618599723/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (526288539/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2133281357/10000000000) := imul_nn (526288539/2500000000) (2133281357/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (2199086937/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2227675953/10000000000) := imul_nn (2199086937/10000000000) (2227675953/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2624524091/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2871691237/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (831060611/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (261219417/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp121 rp122 h1 h2
  have hx11r : (68720081675465262289/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (109965079315301401917/3276800000000000000) := imul_nn (68720081675465262289/2048000000000000000) (109965079315301401917/3276800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1121185/524288) (1123423/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (137/64) (1119/524288) (by norm_num) hx11
  have hc11r : (-1353212217/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5376894857/10000000000) := cos_encl2 _ (137/64) (isub (-1353212217/2500000000) (-5376894857/10000000000) (imul_py (-5394878007/10000000000) (-2697432859/5000000000) pt120.1 hd11.1 (by norm_num)) (imul_px (-17970861/10000000000) (17970861/10000000000) pt120.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8408400571/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (16467673/19531250) := sin_encl2 _ (137/64) (iadd (8408400571/10000000000) (16467673/19531250) (imul_nn (1052489373/1250000000) (8419934163/10000000000) pt120.2 hd11.1 (by norm_num)) (imul_nx (-11514413/10000000000) (11514413/10000000000) pt120.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1353212217/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5376894857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8408400571/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (16467673/19531250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1586813791/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-156157637/1000000000) := imul_px (-1586813791/10000000000) (-156157637/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (1220998363/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2471737009/10000000000) := imul_nn (1220998363/5000000000) (2471737009/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (10377103/100000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1310114867/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3273057337/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3516614677/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp124 rp125 h1 h2
  have hx12r : (142427394445845089971/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (113955334052668844087/3276800000000000000) := imul_nn (142427394445845089971/4096000000000000000) (113955334052668844087/3276800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (219959/65536) (220233/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (3439/1024) (137/65536) (by norm_num) hx12
  have hc12r : (-390815689/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9761377279/10000000000) := cos_encl2 _ (3439/1024) (isub (-390815689/400000000) (-9761377279/10000000000) (imul_py (-4882947711/5000000000) (-4882937041/5000000000) pt123.1 hd12.1 (by norm_num)) (imul_nx (-4496803/10000000000) (4496803/10000000000) pt123.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-434305607/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2130693019/10000000000) := sin_encl2 _ (3439/1024) (iadd (-434305607/2000000000) (-2130693019/10000000000) (imul_py (-1075556439/5000000000) (-134444261/625000000) pt123.2 hd12.1 (by norm_num)) (imul_nx (-20415157/10000000000) (20415157/10000000000) pt123.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-390815689/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9761377279/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-434305607/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2130693019/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1369761421/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2710553591/10000000000) := imul_px (-1369761421/5000000000) (-2710553591/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-152218829/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-591653969/10000000000) := imul_px (-152218829/2500000000) (-591653969/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-850906271/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-350109681/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2664182021/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (731240177/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp127 rp128 h1 h2
  have hx13r : (147015202321569152883/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (11762601258386957737/327680000000000000) := imul_nn (147015202321569152883/4096000000000000000) (11762601258386957737/327680000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4693783/1048576) (4698345/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2293/512) (2281/1048576) (by norm_num) hx13
  have hc13r : (-2338632701/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1148152507/5000000000) := cos_encl2 _ (2293/512) (isub (-2338632701/10000000000) (-1148152507/5000000000) (imul_py (-5793679/25000000) (-463493223/2000000000) pt126.1 hd13.1 (by norm_num)) (imul_nx (-21161101/10000000000) (21161101/10000000000) pt126.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9732801823/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9722696267/10000000000) := sin_encl2 _ (2293/512) (iadd (-9732801823/10000000000) (-9722696267/10000000000) (imul_py (-4863880277/5000000000) (-151995899/156250000) pt126.2 hd13.1 (by norm_num)) (imul_nx (-5041269/10000000000) (5041269/10000000000) pt126.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2338632701/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1148152507/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9732801823/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9722696267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-629414181/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-611860297/10000000000) := imul_px (-629414181/10000000000) (-611860297/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-654865927/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2590654027/10000000000) := imul_px (-654865927/2500000000) (-2590654027/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2331226723/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2012299021/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (44718313/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (334306681/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp130 rp131 h1 h2
  have hx14r : (1890785612018799743/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (15128066259858389321/409600000000000000) := imul_nn (1890785612018799743/51200000000000000) (15128066259858389321/409600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2890617/524288) (2892935/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (353/64) (1159/524288) (by norm_num) hx14
  have hc14r : (7180701171/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7211418997/10000000000) := cos_encl2 _ (353/64) (isub (7180701171/10000000000) (7211418997/10000000000) (imul_nn (1799012823/2500000000) (1799017219/2500000000) pt129.1 hd14.1 (by norm_num)) (imul_nx (-15350121/10000000000) (15350121/10000000000) pt129.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-55677797/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6927892151/10000000000) := sin_encl2 _ (353/64) (iadd (-55677797/80000000) (-6927892151/10000000000) (imul_py (-867977109/1250000000) (-216993747/312500000) pt129.2 hd14.1 (by norm_num)) (imul_px (-15907753/10000000000) (15907753/10000000000) pt129.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7180701171/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7211418997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-55677797/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-6927892151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (368319217/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (233580053/1250000000) := imul_nn (368319217/2000000000) (233580053/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-901710383/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-888379753/5000000000) := imul_px (-901710383/5000000000) (-888379753/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-244815319/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-143658597/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1758702453/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-57698113/400000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp133 rp134 h1 h2
  have hx15r : (155217313376521549907/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (485111227235887681/12800000000000000) := imul_nn (155217313376521549907/4096000000000000000) (485111227235887681/12800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (204783/1048576) (209937/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (405/2048) (2577/1048576) (by norm_num) hx15
  have hc15r : (4900122659/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (19160023/19531250) := cos_encl2 _ (405/2048) (isub (4900122659/5000000000) (19160023/19531250) (imul_nn (9805073741/10000000000) (9805103353/10000000000) pt132.1 hd15.1 (by norm_num)) (imul_px (-4828423/10000000000) (4828423/10000000000) pt132.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (48514299/250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1988772307/10000000000) := sin_encl2 _ (405/2048) (iadd (48514299/250000000) (1988772307/10000000000) (imul_nn (982334583/5000000000) (1964675101/10000000000) pt132.2 hd15.1 (by norm_num)) (imul_px (-12048603/5000000000) (12048603/5000000000) pt132.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4900122659/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (19160023/19531250) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (48514299/250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1988772307/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1212787379/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2453795051/10000000000) := imul_nn (1212787379/5000000000) (2453795051/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (24014717/500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (497459081/10000000000) := imul_nn (24014717/500000000) (497459081/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (48398603/250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1155068227/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1278408113/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-59062109/625000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp136 rp137 h1 h2
  have hx16r : (79458233896281853457/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (31787036553308790171/819200000000000000) := imul_nn (79458233896281853457/2048000000000000000) (31787036553308790171/819200000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (144011/131072) (144629/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (2255/2048) (309/131072) (by norm_num) hx16
  have hc16r : (2252675483/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (227370331/500000000) := cos_encl2 _ (2255/2048) (isub (2252675483/5000000000) (227370331/500000000) (imul_nn (4526372503/10000000000) (4526385083/10000000000) pt135.1 hd16.1 (by norm_num)) (imul_px (-21021537/10000000000) (21021537/10000000000) pt135.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8906245417/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8927611949/10000000000) := sin_encl2 _ (2255/2048) (iadd (8906245417/10000000000) (8927611949/10000000000) (imul_nn (8916916293/10000000000) (8916941073/10000000000) pt135.2 hd16.1 (by norm_num)) (imul_px (-2667719/2500000000) (2667719/2500000000) pt135.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2252675483/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (227370331/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8906245417/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8927611949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (539292053/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1100508107/10000000000) := imul_nn (539292053/5000000000) (1100508107/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (533040313/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (540138047/2500000000) := imul_nn (533040313/2500000000) (540138047/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (1507264113/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3410644561/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (853753139/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (303889611/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp139 rp140 h1 h2
  have hx17r : (40597822310304063623/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (129928330745115053349/3276800000000000000) := imul_nn (40597822310304063623/1024000000000000000) (129928330745115053349/3276800000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2041781/1048576) (2047051/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3993/2048) (2635/1048576) (by norm_num) hx17
  have hc17r : (-3722433443/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-57433251/156250000) := cos_encl2 _ (3993/2048) (isub (-3722433443/10000000000) (-57433251/156250000) (imul_py (-1849543297/5000000000) (-3699074913/10000000000) pt138.1 hd17.1 (by norm_num)) (imul_px (-23346849/10000000000) (23346849/10000000000) pt138.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9281356377/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9299976819/10000000000) := sin_encl2 _ (3993/2048) (iadd (9281356377/10000000000) (9299976819/10000000000) (imul_nn (929065193/1000000000) (4645340633/5000000000) pt138.2 hd17.1 (by norm_num)) (imul_nx (-9295553/10000000000) (9295553/10000000000) pt138.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3722433443/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-57433251/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9281356377/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9299976819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-436670079/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-170577921/2000000000) := imul_px (-436670079/5000000000) (-170577921/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (2153579437/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2181917647/10000000000) := imul_nn (2153579437/10000000000) (2181917647/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (535297017/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (639438739/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (93979143/312500000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3397476091/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3822731/16777216) := rpow_mid 18 (by norm_num) rp142 rp143 h1 h2
  have hx18r : (20708429755910069251/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (6627477922270063727/163840000000000000) := imul_nn (20708429755910069251/512000000000000000) (6627477922270063727/163840000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2880475/1048576) (2885669/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5631/2048) (2597/1048576) (by norm_num) hx18
  have hc18r : (-9250622851/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9231667017/10000000000) := cos_encl2 _ (5631/2048) (isub (-9250622851/10000000000) (-9231667017/10000000000) (imul_py (-4620579553/5000000000) (-4620565381/5000000000) pt141.1 hd18.1 (by norm_num)) (imul_px (-1892749/2000000000) (1892749/2000000000) pt141.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (3798223433/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (480501271/1250000000) := sin_encl2 _ (5631/2048) (iadd (3798223433/10000000000) (480501271/1250000000) (imul_nn (191055547/500000000) (3821122661/10000000000) pt141.2 hd18.1 (by norm_num)) (imul_nx (-22887507/10000000000) (22887507/10000000000) pt141.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9250622851/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9231667017/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (3798223433/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (480501271/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-2107777759/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2079840233/10000000000) := imul_px (-2107777759/10000000000) (-2079840233/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (855717379/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (875867417/10000000000) := imul_nn (855717379/10000000000) (875867417/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (33410309/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (477914723/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (772609991/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1068335877/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (232401/1048576) := rpow_mid 19 (by norm_num) rp145 rp146 h1 h2
  have hx19r : (168766408968828906183/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (16878628393204357703/409600000000000000) := imul_nn (168766408968828906183/4096000000000000000) (16878628393204357703/409600000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1836703/524288) (1839457/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1795/512) (1377/524288) (by norm_num) hx19
  have hc19r : (-374128381/400000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-583403957/625000000) := cos_encl2 _ (1795/512) (isub (-374128381/400000000) (-583403957/625000000) (imul_py (-9343852533/10000000000) (-583988769/625000000) pt144.1 hd19.1 (by norm_num)) (imul_nx (-146203/156250000) (146203/156250000) pt144.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-358718313/1000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-707617819/2000000000) := sin_encl2 _ (1795/512) (iadd (-358718313/1000000000) (-707617819/2000000000) (imul_py (-3562642257/10000000000) (-222664373/625000000) pt144.2 hd19.1 (by norm_num)) (imul_nx (-24540873/10000000000) (24540873/10000000000) pt144.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-374128381/400000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-583403957/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-358718313/1000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-707617819/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2072997329/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2045180897/10000000000) := imul_px (-2072997329/10000000000) (-2045180897/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-795044849/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-155039063/2000000000) := imul_px (-795044849/10000000000) (-155039063/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-101979351/500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-783633087/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1534002553/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3498148193/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1811043/8388608) := rpow_mid 20 (by norm_num) rp148 rp149 h1 h2
  have hx20r : (171706386723240109533/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (137381286332953562933/3276800000000000000) := imul_nn (171706386723240109533/4096000000000000000) (137381286332953562933/3276800000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1106491/262144) (1107909/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (4325/1024) (709/262144) (by norm_num) hx20
  have hc20r : (-4719160073/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4671383763/10000000000) := cos_encl2 _ (4325/1024) (isub (-4719160073/10000000000) (-4671383763/10000000000) (imul_py (-939056101/2000000000) (-4695263331/10000000000) pt147.1 hd20.1 (by norm_num)) (imul_nx (-1492473/625000000) (1492473/625000000) pt147.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-2210468627/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-881644431/1000000000) := sin_encl2 _ (4325/1024) (iadd (-2210468627/2500000000) (-881644431/1000000000) (imul_py (-2207293889/2500000000) (-4414571631/5000000000) pt147.2 hd20.1 (by norm_num)) (imul_nx (-1587369/1250000000) (1587369/1250000000) pt147.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4719160073/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4671383763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-2210468627/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-881644431/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1018834331/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-498392669/5000000000) := imul_px (-1018834331/10000000000) (-498392669/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-954450067/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-470315803/2500000000) := imul_px (-954450067/5000000000) (-470315803/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-3058421351/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-320506439/1250000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (289776243/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1616884981/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1766387/8388608) := rpow_mid 21 (by norm_num) rp151 rp152 h1 h2
  have hx21r : (174502892562939443477/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (872617215447497443/20480000000000000) := imul_nn (174502892562939443477/4096000000000000000) (872617215447497443/20480000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (321397/65536) (321739/65536) hx21r (by norm_num)
  have hd21 := dtrig _ (10049/2048) (171/65536) (by norm_num) hx21
  have hc21r : (476418349/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (489220643/2500000000) := cos_encl2 _ (10049/2048) (isub (476418349/2500000000) (489220643/2500000000) (imul_nn (241409337/1250000000) (241410159/1250000000) pt150.1 hd21.1 (by norm_num)) (imul_nx (-256013/100000000) (256013/100000000) pt150.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4908387329/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2451665713/2500000000) := sin_encl2 _ (10049/2048) (iadd (-4908387329/5000000000) (-2451665713/2500000000) (imul_py (-306616733/312500000) (-4905851027/5000000000) pt150.2 hd21.1 (by norm_num)) (imul_px (-2519601/5000000000) (2519601/5000000000) pt150.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (476418349/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (489220643/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4908387329/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2451665713/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (99133127/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (206030127/5000000000) := imul_nn (99133127/2500000000) (206030127/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2067115681/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-255071293/1250000000) := imul_px (-2067115681/10000000000) (-255071293/1250000000) hp21 hs21 (by norm_num)
  have hS21 : (-2661888843/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1075995629/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-908010709/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-423685363/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (862417/4194304) := rpow_mid 22 (by norm_num) rp154 rp155 h1 h2
  have hx22r : (177169280299084548241/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (141752115868600148967/3276800000000000000) := imul_nn (177169280299084548241/4096000000000000000) (141752115868600148967/3276800000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2912433/524288) (2915151/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5691/1024) (1359/524288) (by norm_num) hx22
  have hc22r : (7464000409/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (299937027/400000000) := cos_encl2 _ (5691/1024) (isub (7464000409/10000000000) (299937027/400000000) (imul_nn (299248019/400000000) (7481225609/10000000000) pt153.1 hd22.1 (by norm_num)) (imul_nx (-8600033/5000000000) (8600033/5000000000) pt153.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1663749429/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-827023931/1250000000) := sin_encl2 _ (5691/1024) (iadd (-1663749429/2500000000) (-827023931/1250000000) (imul_py (-6635605729/10000000000) (-1327116687/2000000000) pt153.2 hd22.1 (by norm_num)) (imul_px (-19391987/10000000000) (19391987/10000000000) pt153.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7464000409/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (299937027/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1663749429/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-827023931/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (47384317/312500000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (770899031/5000000000) := imul_nn (47384317/312500000) (770899031/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-68418779/500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-336016823/2500000000) := imul_px (-68418779/500000000) (-336016823/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-1145590699/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-152548299/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2276386289/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-353550531/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3372085/16777216) := rpow_mid 23 (by norm_num) rp157 rp158 h1 h2
  have hx23r : (89858560987178491651/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (143790629248336025373/3276800000000000000) := imul_nn (89858560987178491651/2048000000000000000) (143790629248336025373/3276800000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3238559/524288) (3241313/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (791/128) (1377/524288) (by norm_num) hx23
  have hc23r : (9943741069/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1243650281/1250000000) := cos_encl2 _ (791/128) (isub (9943741069/10000000000) (1243650281/1250000000) (imul_nn (1989290901/2000000000) (2486622203/2500000000) pt156.1 hd23.1 (by norm_num)) (imul_nx (-678359/2500000000) (678359/2500000000) pt156.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-264813741/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1007004103/10000000000) := sin_encl2 _ (791/128) (iadd (-264813741/2500000000) (-1007004103/10000000000) (imul_py (-258282829/2500000000) (-1033127751/10000000000) pt156.2 hd23.1 (by norm_num)) (imul_px (-204091/78125000) (204091/78125000) pt156.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9943741069/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (1243650281/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-264813741/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1007004103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1974279269/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (499927337/2500000000) := imul_nn (1974279269/10000000000) (499927337/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-212901699/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-49983887/2500000000) := imul_px (-212901699/10000000000) (-49983887/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (82868857/1000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (173689519/1250000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-622321997/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1967688203/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (206215/1048576) := rpow_mid 24 (by norm_num) rp160 rp161 h1 h2
  have hx24r : (182156511393999056317/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (145742370605967591137/3276800000000000000) := imul_nn (182156511393999056317/4096000000000000000) (145742370605967591137/3276800000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (2005/4096) (2027/4096) hx24r (by norm_num)
  have hd24 := dtrig _ (63/128) (11/4096) (by norm_num) hx24
  have hc24r : (4400145039/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4412851613/5000000000) := cos_encl2 _ (63/128) (isub (4400145039/5000000000) (4412851613/5000000000) (imul_nn (8812980761/10000000000) (8813012543/10000000000) pt159.1 hd24.1 (by norm_num)) (imul_px (-12690683/10000000000) (12690683/10000000000) pt159.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4701863837/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4749216397/10000000000) := sin_encl2 _ (63/128) (iadd (4701863837/10000000000) (4749216397/10000000000) (imul_nn (1181382899/2500000000) (2362774319/5000000000) pt159.2 hd24.1 (by norm_num)) (imul_px (-23667759/10000000000) (23667759/10000000000) pt159.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4400145039/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4412851613/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4701863837/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4749216397/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (854663601/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (2712/15625) := imul_nn (854663601/5000000000) (2712/15625) hp24 hc24 (by norm_num)
  have hi24 : (913268049/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (466995077/5000000000) := imul_nn (913268049/10000000000) (466995077/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (634503943/2500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (390649519/1250000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1576019939/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-1033698049/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (6311/32768) := rpow_mid 25 (by norm_num) rp163 rp164 h1 h2
  have hx25r : (23062038206739564019/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (147614426452672011041/3276800000000000000) := imul_nn (23062038206739564019/512000000000000000) (147614426452672011041/3276800000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1112267/1048576) (1118005/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (1089/1024) (2869/1048576) (by norm_num) hx25
  have hc25r : (2417215181/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4882278157/10000000000) := cos_encl2 _ (1089/1024) (isub (2417215181/5000000000) (4882278157/10000000000) (imul_nn (2429172583/5000000000) (4858363353/10000000000) pt162.1 hd25.1 (by norm_num)) (imul_px (-5978701/2500000000) (5978701/2500000000) pt162.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8727172369/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8753790943/10000000000) := sin_encl2 _ (1089/1024) (iadd (8727172369/10000000000) (8753790943/10000000000) (imul_nn (8740465297/10000000000) (1748099603/2000000000) pt162.2 hd25.1 (by norm_num)) (imul_px (-103851/78125000) (103851/78125000) pt162.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (2417215181/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (4882278157/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8727172369/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8753790943/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (114932333/1250000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (940309371/10000000000) := imul_nn (114932333/1250000000) (940309371/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (829908971/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (842974467/5000000000) := imul_nn (829908971/5000000000) (842974467/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (864368609/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4065505523/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (83798003/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (130450177/2000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (791757/4194304) := rpow_mid 26 (by norm_num) rp166 rp167 h1 h2
  have hx26r : (186744319269723119229/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (149413049137168370279/3276800000000000000) := imul_nn (186744319269723119229/4096000000000000000) (149413049137168370279/3276800000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1687759/1048576) (1693489/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (1651/1024) (2865/1048576) (by norm_num) hx26
  have hc26r : (-442263659/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-387663639/10000000000) := cos_encl2 _ (1651/1024) (isub (-442263659/10000000000) (-387663639/10000000000) (imul_py (-51870553/1250000000) (-207481437/5000000000) pt165.1 hd26.1 (by norm_num)) (imul_px (-5459847/2000000000) (5459847/2000000000) pt165.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9990215423/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1998504063/2000000000) := sin_encl2 _ (1651/1024) (iadd (9990215423/10000000000) (1998504063/2000000000) (imul_nn (9991349221/10000000000) (9991386517/10000000000) pt165.2 hd26.1 (by norm_num)) (imul_nx (-566899/5000000000) (566899/5000000000) pt165.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-442263659/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-387663639/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9990215423/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (1998504063/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-3339437/400000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-36126761/5000000000) := imul_px (-3339437/400000000) (-36126761/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (1861996287/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1886283853/10000000000) := imul_nn (1861996287/10000000000) (1886283853/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (3373988511/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (3993252001/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (194579429/1000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1269267369/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3106451/16777216) := rpow_mid 27 (by norm_num) rp168 rp169 h1 h2
  have hx27r : (23613435206089495091/512000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (151143782838133796711/3276800000000000000) := imul_nn (23613435206089495091/512000000000000000) (151143782838133796711/3276800000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2241529/1048576) (2247687/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (137/64) (3079/1048576) (by norm_num) hx27
  have hc27r : (-677450249/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5370130763/10000000000) := cos_encl2 _ (137/64) (isub (-677450249/1250000000) (-5370130763/10000000000) (imul_py (-5394878007/10000000000) (-1348713687/2500000000) pt120.1 hd27.1 (by norm_num)) (imul_px (-4944797/2000000000) (4944797/2000000000) pt120.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (420202827/500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1687155097/2000000000) := sin_encl2 _ (137/64) (iadd (420202827/500000000) (1687155097/2000000000) (imul_nn (4209948931/5000000000) (8419934163/10000000000) pt120.2 hd27.1 (by norm_num)) (imul_nx (-7920661/5000000000) (7920661/5000000000) pt120.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-677450249/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-5370130763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (420202827/500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (1687155097/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-1003487589/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-490803371/5000000000) := imul_px (-1003487589/10000000000) (-490803371/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (76808917/500000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1561958981/10000000000) := imul_nn (76808917/500000000) (1561958981/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (1185250461/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3011645259/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (348197263/1000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4100493719/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1504869/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3049175/16777216) := rpow_mid 28 (by norm_num) rp171 rp172 h1 h2
  have hx28r : (95495982954828972893/2048000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (19101445829020744167/409600000000000000) := imul_nn (95495982954828972893/2048000000000000000) (19101445829020744167/409600000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (693789/262144) (695267/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (2713/1024) (739/262144) (by norm_num) hx28
  have hc28r : (-275824251/312500000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8799698231/10000000000) := cos_encl2 _ (2713/1024) (isub (-275824251/312500000) (-8799698231/10000000000) (imul_py (-4406527321/5000000000) (-8813019621/10000000000) pt170.1 hd28.1 (by norm_num)) (imul_px (-1332139/1000000000) (1332139/1000000000) pt170.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (4700606803/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (950062933/2000000000) := sin_encl2 _ (2713/1024) (iadd (4700606803/10000000000) (950062933/2000000000) (imul_nn (945090269/2000000000) (4725470123/10000000000) pt170.2 hd28.1 (by norm_num)) (imul_nx (-12422271/5000000000) (12422271/5000000000) pt170.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-275824251/312500000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-8799698231/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (4700606803/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (950062933/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-100259353/625000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-157861627/1000000000) := imul_px (-100259353/625000000) (-157861627/1000000000) hp28 hc28 (by norm_num)
  have hi28 : (843262369/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (172669181/2000000000) := imul_nn (843262369/10000000000) (172669181/2000000000) hp28 hs28 (by norm_num)
  have hS28 : (383175637/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (1433028989/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (4325234999/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (620479953/1250000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2955769/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1497455/8388608) := rpow_mid 29 (by norm_num) rp174 rp175 h1 h2
  have hx29r : (24125411885910063547/512000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (1235366555739128241/26214400000000000) := imul_nn (24125411885910063547/512000000000000000) (1235366555739128241/26214400000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (3290057/1048576) (3296311/1048576) hx29r (by norm_num)
  have hd29 := dtrig _ (201/64) (3127/1048576) (by norm_num) hx29
  have hc29r : (-625001511/625000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1999984399/2000000000) := cos_encl2 _ (201/64) (isub (-625001511/625000000) (-1999984399/2000000000) (imul_py (-9999995319/10000000000) (-2499987713/2500000000) pt173.1 hd29.1 (by norm_num)) (imul_px (-28857/10000000000) (28857/10000000000) pt173.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (-5036223/2500000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (39497917/10000000000) := sin_encl2 _ (201/64) (iadd (-5036223/2500000000) (39497917/10000000000) (imul_nn (967649/1000000000) (1935307/2000000000) pt173.2 hd29.1 (by norm_num)) (imul_nx (-14910691/5000000000) (14910691/5000000000) pt173.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-625001511/625000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-1999984399/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (-5036223/2500000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (39497917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-1785109783/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-176176187/1000000000) := imul_px (-1785109783/10000000000) (-176176187/1000000000) hp29 hc29 (by norm_num)
  have hi29 : (-899019/2500000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (1410159/2000000000) := imul_px (-899019/2500000000) (1410159/2000000000) hp29 hs29 (by norm_num)
  have hS29 : (-1018758509/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-328732881/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (4321638923/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (4970890419/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (159229989/10000000000) (497440679/10000000000) hM hS29 (by norm_num)
  have e2 := imul_nn (15118614389/2500000000) (34783945271/5000000000) hT hI29 (by norm_num)
  have e3 := icmul (-51768183707/10000000000) (-5109109423/1000000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (4432751919/5000000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (18974236991/10000000000) := iadd (4432751919/5000000000) (18974236991/10000000000) (iadd (12126737509/2000000000) (70065331221/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-712879127/500000000) (-4600093393/10000000000) hT hS29 (by norm_num)
  have f2 := imul_py (-606798147/2500000000) (-2093293853/10000000000) hM hI29 (by norm_num)
  have f3 := icmul (-26071551/2500000000) (40894611/2000000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (-6184380871/5000000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (-2068614601/10000000000) := isub (-6184380871/5000000000) (-2068614601/10000000000) (isub (-12164288687/10000000000) (-434580161/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (131/256) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (3/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (170670681/2000000000) (871635637/10000000000) hM hr29 (by norm_num)
  have u2 := imul_px (-25163643/5000000000) (6167267/625000000) hT hi29 (by norm_num)
  have hY := iadd (803026119/10000000000) (970311909/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6245677913/2500000000) (-24653053003/10000000000) hT hr29 (by norm_num)
  have v2 := imul_nx (-3442771/10000000000) (1755897/10000000000) hM hi29 (by norm_num)
  have hYI := isub (-24984467549/10000000000) (-3081201279/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-629425049/2500000000) (-495727539/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1961133667269/10000000000) (-1960633369087/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3279705047/10000000000) (546681881/1250000000) hT h2s (by norm_num)
  have g1 := imul_nx (34541691107/1000000000) (175041944761/5000000000) hw hr29 (by norm_num)
  have g2 := imul_px (-196591/1250000000) (1541817/5000000000) hwi hi29 (by norm_num)
  have hZ := iadd (172707669171/5000000000) (87521743289/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-39035487/500000000) (-577805929/10000000000) hwi hr29 (by norm_num)
  have g4 := imul_nx (-691377573/5000000000) (176309643/2500000000) hw hi29 (by norm_num)
  have hZI := isub (-185743539/1250000000) (804949217/10000000000) g3 g4 (by norm_num)
  have hPR2 : (4686460347/5000000000) ≤ PRe2 29 σ t ∧ PRe2 29 σ t ≤ (9789360491/5000000000) := PRe2_encl 29 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-48226593/10000000000) ≤ PIm2 29 σ t ∧ PIm2 29 σ t ≤ (10425932247/10000000000) := PIm2_encl 29 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4686460347/5000000000)^2 ≤ PRe2 29 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 29 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 29 σ t (131/256) (33/64) (229295/16384) (1497455/8388608) (4686460347/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (229295/16384) ≤ t) (h4 : t ≤ (114661/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (229295/16384) ≤ t ∧ t ≤ (114661/8192) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp94 rp95 h1 h2
  have hx2r : (15893518276627911513/1638400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39738474435142893637/4096000000000000000) := imul_nn (15893518276627911513/1638400000000000000) (39738474435142893637/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1791673/524288) (1792327/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (875/256) (327/524288) (by norm_num) hx2
  have hc2r : (-1202776003/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9618802339/10000000000) := cos_encl2 _ (875/256) (isub (-1202776003/1250000000) (-9618802339/10000000000) (imul_py (-4810253059/5000000000) (-1924100849/2000000000) pt176.1 hd2.1 (by norm_num)) (imul_nx (-850953/5000000000) (850953/5000000000) pt176.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-341838879/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1361354911/5000000000) := sin_encl2 _ (875/256) (iadd (-341838879/1250000000) (-1361354911/5000000000) (imul_py (-2728710693/10000000000) (-2728710161/10000000000) pt176.2 hd2.1 (by norm_num)) (imul_nx (-6000339/10000000000) (6000339/10000000000) pt176.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1202776003/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9618802339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-341838879/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1361354911/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3374443459/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1682063321/2500000000) := imul_px (-3374443459/5000000000) (-1682063321/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1918089431/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1904507511/10000000000) := imul_px (-1918089431/10000000000) (-1904507511/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1625556541/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (817936679/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1918089431/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1904507511/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp97 rp98 h1 h2
  have hx3r : (25190630472994057951/1638400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125967983631076094339/8192000000000000000) := imul_nn (25190630472994057951/1638400000000000000) (125967983631076094339/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2944985/1048576) (2947111/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2877/1024) (1063/1048576) (by norm_num) hx3
  have hc3r : (-9457155233/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4725270793/5000000000) := cos_encl2 _ (2877/1024) (isub (-9457155233/10000000000) (-4725270793/5000000000) (imul_py (-9453850839/10000000000) (-472692299/500000000) pt177.1 hd3.1 (by norm_num)) (imul_px (-1652197/5000000000) (1652197/5000000000) pt177.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (129998811/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (653827949/2000000000) := sin_encl2 _ (2877/1024) (iadd (129998811/400000000) (653827949/2000000000) (imul_nn (814888543/2500000000) (407444481/1250000000) pt177.2 hd3.1 (by norm_num)) (imul_nx (-9583897/10000000000) (9583897/10000000000) pt177.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9457155233/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4725270793/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (129998811/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (653827949/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5390248093/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5363409313/10000000000) := imul_px (-5390248093/10000000000) (-5363409313/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (922218091/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (931647723/5000000000) := imul_nn (922218091/5000000000) (931647723/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2139135011/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-2091662597/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-73653249/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-8242413/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp100 rp101 h1 h2
  have hx4r : (31787036553277147461/1638400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7947694887023487779/409600000000000000) := imul_nn (31787036553277147461/1638400000000000000) (7947694887023487779/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (36141/65536) (36307/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (283/512) (83/65536) (by norm_num) hx4
  have hc4r : (8504265087/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2129392591/2500000000) := cos_encl2 _ (283/512) (isub (8504265087/10000000000) (2129392591/2500000000) (imul_nn (1063864289/1250000000) (8510921139/10000000000) pt178.1 hd4.1 (by norm_num)) (imul_px (-265969/400000000) (265969/400000000) pt178.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2619690409/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2630471423/5000000000) := sin_encl2 _ (283/512) (iadd (2619690409/5000000000) (2630471423/5000000000) (imul_nn (2625079863/5000000000) (2625081969/5000000000) pt178.2 hd4.1 (by norm_num)) (imul_px (-2694727/2500000000) (2694727/2500000000) pt178.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8504265087/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2129392591/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2619690409/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2630471423/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (52012711/125000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (33521269/80000000) := imul_nn (52012711/125000000) (33521269/80000000) hp4 hc4 (by norm_num)
  have hi4 : (2563555087/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2588083703/10000000000) := imul_nn (2563555087/10000000000) (2588083703/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2021881869/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (524624007/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1244950919/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1273435819/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp103 rp104 h1 h2
  have hx5r : (73807213226272605453/3276800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18453976047770838839/819200000000000000) := imul_nn (73807213226272605453/3276800000000000000) (18453976047770838839/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1926385/524288) (1927951/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (941/256) (783/524288) (by norm_num) hx5
  have hc5r : (-538401509/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4299603457/5000000000) := cos_encl2 _ (941/256) (isub (-538401509/625000000) (-4299603457/5000000000) (imul_py (-8606820329/10000000000) (-8606810729/10000000000) pt179.1 hd5.1 (by norm_num)) (imul_nx (-1520763/2000000000) (1520763/2000000000) pt179.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2552141179/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5078568897/10000000000) := sin_encl2 _ (941/256) (iadd (-2552141179/5000000000) (-5078568897/10000000000) (imul_py (-5091428467/10000000000) (-1272855697/2500000000) pt179.2 hd5.1 (by norm_num)) (imul_nx (-12853891/10000000000) (12853891/10000000000) pt179.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-538401509/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4299603457/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2552141179/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-5078568897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3780509743/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-234386109/625000000) := imul_px (-3780509743/10000000000) (-234386109/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-35000869/156250000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1107400731/5000000000) := imul_px (-35000869/156250000) (-1107400731/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-879313937/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-412920429/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (124923111/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (10377193/312500000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp106 rp107 h1 h2
  have hx6r : (82168297499286541939/3276800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41088986500252012529/1638400000000000000) := imul_nn (82168297499286541939/3276800000000000000) (41088986500252012529/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1632083/262144) (1632941/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (6377/1024) (429/262144) (by norm_num) hx6
  have hc6r : (2495899479/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1248178957/1250000000) := cos_encl2 _ (6377/1024) (isub (2495899479/2500000000) (1248178957/1250000000) (imul_nn (99845081/100000000) (39002037/39062500) pt180.1 hd6.1 (by norm_num)) (imul_nx (-113773/1250000000) (113773/1250000000) pt180.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-572515031/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-539834843/10000000000) := sin_encl2 _ (6377/1024) (iadd (-572515031/10000000000) (-539834843/10000000000) (imul_py (-55617531/1000000000) (-139043641/2500000000) pt180.2 hd6.1 (by norm_num)) (imul_px (-16339721/10000000000) (16339721/10000000000) pt180.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2495899479/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1248178957/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-572515031/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-539834843/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3963261203/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (31934667/80000000) := imul_nn (3963261203/10000000000) (31934667/80000000) hp6 hc6 (by norm_num)
  have hi6 : (-22887189/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-214302149/10000000000) := imul_px (-22887189/1000000000) (-214302149/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2204633329/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2340151659/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5243583/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (117768027/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp109 rp110 h1 h2
  have hx7r : (89237493525484766561/3276800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55780000900233351711/2048000000000000000) := imul_nn (89237493525484766561/3276800000000000000) (55780000900233351711/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2202405/1048576) (2205915/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4305/2048) (1755/1048576) (by norm_num) hx7
  have hc7r : (-5080583117/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2525857847/5000000000) := cos_encl2 _ (4305/2048) (isub (-5080583117/10000000000) (-2525857847/5000000000) (imul_py (-2533076477/5000000000) (-5066145857/10000000000) pt181.1 hd7.1 (by norm_num)) (imul_px (-14430163/10000000000) (14430163/10000000000) pt181.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8613230943/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4315100723/5000000000) := sin_encl2 _ (4305/2048) (iadd (8613230943/10000000000) (4315100723/5000000000) (imul_nn (2155427539/2500000000) (8621722233/10000000000) pt181.2 hd7.1 (by norm_num)) (imul_nx (-8479213/10000000000) (8479213/10000000000) pt181.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5080583117/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2525857847/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8613230943/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4315100723/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-938493387/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-926093999/5000000000) := imul_px (-938493387/5000000000) (-926093999/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1579000477/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3188369051/10000000000) := imul_nn (1579000477/5000000000) (3188369051/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (65529311/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (487963661/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1589487643/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1653068539/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp112 rp113 h1 h2
  have hx8r : (95361109659852720959/3276800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238430846610653838547/8192000000000000000) := imul_nn (95361109659852720959/3276800000000000000) (238430846610653838547/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4161603/1048576) (4165565/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2033/512) (1981/1048576) (by norm_num) hx8
  have hc8r : (-6769248907/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3370688559/5000000000) := cos_encl2 _ (2033/512) (isub (-6769248907/10000000000) (-3370688559/5000000000) (imul_py (-6755319041/10000000000) (-844413373/1250000000) pt182.1 hd8.1 (by norm_num)) (imul_nx (-6964933/5000000000) (6964933/5000000000) pt182.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1846517481/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1840133019/2500000000) := sin_encl2 _ (2033/512) (iadd (-1846517481/2500000000) (-1840133019/2500000000) (imul_py (-368665379/500000000) (-368664721/500000000) pt182.2 hd8.1 (by norm_num)) (imul_nx (-1595293/1250000000) (1595293/1250000000) pt182.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6769248907/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3370688559/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1846517481/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1840133019/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2335675923/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1153619731/5000000000) := imul_px (-2335675923/10000000000) (-1153619731/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-637126287/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-503829107/2000000000) := imul_px (-637126287/2500000000) (-503829107/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-251003671/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1819275801/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (315235069/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (786991543/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp115 rp116 h1 h2
  have hx9r : (25190630473004697239/819200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251935967262050484371/8192000000000000000) := imul_nn (25190630473004697239/819200000000000000) (251935967262050484371/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5889971/1048576) (5894221/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2877/512) (2125/1048576) (by norm_num) hx9
  have hc9r : (3931276571/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7887548957/10000000000) := cos_encl2 _ (2877/512) (isub (3931276571/5000000000) (7887548957/10000000000) (imul_nn (7875042963/10000000000) (123047799/156250000) pt183.1 hd9.1 (by norm_num)) (imul_nx (-12489821/10000000000) (12489821/10000000000) pt183.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6179030221/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1536774759/2500000000) := sin_encl2 _ (2877/512) (iadd (-6179030221/10000000000) (-1536774759/2500000000) (imul_py (-6163070957/10000000000) (-61630583/100000000) pt183.2 hd9.1 (by norm_num)) (imul_px (-498727/312500000) (498727/312500000) pt183.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3931276571/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7887548957/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6179030221/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1536774759/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (633099723/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1281175191/5000000000) := imul_nn (633099723/2500000000) (1281175191/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2007320719/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-989939687/5000000000) := imul_px (-2007320719/10000000000) (-989939687/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (131092381/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (743074581/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1376850581/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1192887831/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp118 rp119 h1 h2
  have hx10r : (10559424977957103149/327680000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (132008354673946293009/4096000000000000000) := imul_nn (10559424977957103149/327680000000000000) (132008354673946293009/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (13245/16384) (13315/16384) hx10r (by norm_num)
  have hd10 := dtrig _ (415/512) (35/16384) (by norm_num) hx10
  have hc10r : (1718881533/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6906502851/10000000000) := cos_encl2 _ (415/512) (isub (1718881533/2500000000) (6906502851/10000000000) (imul_nn (6891006629/10000000000) (3445511177/5000000000) pt184.1 hd10.1 (by norm_num)) (imul_px (-15480497/10000000000) (15480497/10000000000) pt184.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7231904007/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7261362167/10000000000) := sin_encl2 _ (415/512) (iadd (7231904007/10000000000) (7261362167/10000000000) (imul_nn (7246624819/10000000000) (1449328271/2000000000) pt184.2 hd10.1 (by norm_num)) (imul_px (-3680203/2500000000) (3680203/2500000000) pt184.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1718881533/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (6906502851/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7231904007/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7261362167/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (262174673/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2125884527/10000000000) := imul_nn (262174673/1250000000) (2125884527/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (441222279/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2235113459/10000000000) := imul_nn (441222279/2000000000) (2235113459/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (655441727/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (717239777/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (414630407/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (260556407/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp121 rp122 h1 h2
  have hx11r : (54982539657608762903/1638400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274945069874436294843/8192000000000000000) := imul_nn (54982539657608762903/1638400000000000000) (274945069874436294843/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1123209/524288) (1125495/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (549/256) (1143/524288) (by norm_num) hx11
  have hc11r : (-5446037343/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5409404019/10000000000) := cos_encl2 _ (549/256) (isub (-5446037343/10000000000) (-5409404019/10000000000) (imul_py (-5427727131/10000000000) (-5427714231/10000000000) pt185.1 hd11.1 (by norm_num)) (imul_px (-4577553/2500000000) (4577553/2500000000) pt185.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1048367911/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8410629221/10000000000) := sin_encl2 _ (549/256) (iadd (1048367911/1250000000) (8410629221/10000000000) (imul_nn (4199388137/5000000000) (1679759247/2000000000) pt185.2 hd11.1 (by norm_num)) (imul_nx (-5916493/5000000000) (5916493/5000000000) pt185.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5446037343/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5409404019/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1048367911/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8410629221/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-79827161/500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1571017793/10000000000) := imul_px (-79827161/500000000) (-1571017793/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (608941257/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2465633673/10000000000) := imul_nn (608941257/2500000000) (2465633673/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (128152961/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (259588263/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1632512921/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3507859301/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp124 rp125 h1 h2
  have hx12r : (113955334052584922117/3276800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284921881371444260273/8192000000000000000) := imul_nn (113955334052584922117/3276800000000000000) (284921881371444260273/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1761621/524288) (1764011/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3443/1024) (1195/524288) (by norm_num) hx12
  have hc12r : (-1220301007/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9752402899/10000000000) := cos_encl2 _ (3443/1024) (isub (-1220301007/1250000000) (-9752402899/10000000000) (imul_py (-9757418151/10000000000) (-2439348201/2500000000) pt186.1 hd12.1 (by norm_num)) (imul_nx (-997981/2000000000) (997981/2000000000) pt186.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1105742151/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1083499403/5000000000) := sin_encl2 _ (3443/1024) (iadd (-1105742151/5000000000) (-1083499403/5000000000) (imul_py (-1094622199/5000000000) (-218923871/1000000000) pt186.2 hd12.1 (by norm_num)) (imul_nx (-694997/312500000) (694997/312500000) pt186.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1220301007/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9752402899/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1105742151/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1083499403/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2737284159/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-677015393/2500000000) := imul_px (-2737284159/10000000000) (-677015393/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-124015733/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-601735413/10000000000) := imul_px (-124015733/2000000000) (-601735413/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1712060471/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1410120257/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2644947177/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (181632743/625000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp127 rp128 h1 h2
  have hx13r : (117626012583785609541/3276800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29409965827599968623/819200000000000000) := imul_nn (117626012583785609541/3276800000000000000) (29409965827599968623/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4698333/1048576) (4703011/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9181/2048) (2339/1048576) (by norm_num) hx13
  have hc13r : (-2296422093/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-225297307/1000000000) := cos_encl2 _ (9181/2048) (isub (-2296422093/10000000000) (-225297307/1000000000) (imul_py (-568675103/2500000000) (-2274694751/10000000000) pt187.1 hd13.1 (by norm_num)) (imul_nx (-21721681/10000000000) (21721681/10000000000) pt187.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-243573121/250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2433188129/2500000000) := sin_encl2 _ (9181/2048) (iadd (-243573121/250000000) (-2433188129/2500000000) (imul_py (-1217231349/1250000000) (-2434456641/2500000000) pt187.2 hd13.1 (by norm_num)) (imul_nx (-39641/78125000) (39641/78125000) pt187.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2296422093/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-225297307/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-243573121/250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2433188129/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-154513429/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-120062863/2000000000) := imul_px (-154513429/2500000000) (-120062863/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1311094097/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1296666779/5000000000) := imul_px (-1311094097/5000000000) (-1296666779/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2330114187/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-502608643/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (22758983/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (31279033/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp130 rp131 h1 h2
  have hx14r : (1512806625984788761/40960000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37824619058889700559/1024000000000000000) := imul_nn (1512806625984788761/40960000000000000) (37824619058889700559/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5785859/1048576) (5790461/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11305/2048) (2301/1048576) (by norm_num) hx14
  have hc14r : (7211328709/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1810420529/2500000000) := cos_encl2 _ (11305/2048) (isub (7211328709/10000000000) (1810420529/2500000000) (imul_nn (903312089/1250000000) (7226514113/10000000000) pt188.1 hd14.1 (by norm_num)) (imul_nx (-15168003/10000000000) (15168003/10000000000) pt188.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-6927984471/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1379250407/2000000000) := sin_encl2 _ (11305/2048) (iadd (-6927984471/10000000000) (-1379250407/2000000000) (imul_py (-276485063/400000000) (-6912109931/10000000000) pt188.2 hd14.1 (by norm_num)) (imul_px (-1982237/1250000000) (1982237/1250000000) pt188.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7211328709/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1810420529/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-6927984471/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1379250407/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (924725483/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1876482277/10000000000) := imul_nn (924725483/5000000000) (1876482277/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-89759809/500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-884322467/5000000000) := imul_px (-89759809/500000000) (-884322467/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-480663221/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-26790459/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1772437197/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-363963651/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp133 rp134 h1 h2
  have hx15r : (124188474172303186789/3276800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1212920875424542999/32000000000000000) := imul_nn (124188474172303186789/3276800000000000000) (1212920875424542999/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (209923/1048576) (215037/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (415/2048) (2557/1048576) (by norm_num) hx15
  have hc15r : (4895228299/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4900150503/5000000000) := cos_encl2 _ (415/2048) (isub (4895228299/5000000000) (4900150503/5000000000) (imul_nn (9795364239/10000000000) (1959078673/2000000000) pt189.1 hd15.1 (by norm_num)) (imul_px (-4907641/10000000000) (4907641/10000000000) pt189.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1988635477/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1018207241/5000000000) := sin_encl2 _ (415/2048) (iadd (1988635477/10000000000) (1018207241/5000000000) (imul_nn (2012521987/10000000000) (503131993/2500000000) pt189.2 hd15.1 (by norm_num)) (imul_px (-2388651/1000000000) (2388651/1000000000) pt189.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4895228299/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4900150503/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1988635477/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1018207241/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (605788009/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (245138607/1000000000) := imul_nn (605788009/2500000000) (245138607/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (49219013/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (509375997/10000000000) := imul_nn (49219013/1000000000) (509375997/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (388497763/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (92697351/400000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1280247067/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-946478607/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp136 rp137 h1 h2
  have hx16r : (63574073106575527639/1638400000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79476948870209537709/2048000000000000000) := imul_nn (63574073106575527639/1638400000000000000) (79476948870209537709/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1156513/1048576) (1161823/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (283/256) (2655/1048576) (by norm_num) hx16
  have hc16r : (1116128363/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (901956723/2000000000) := cos_encl2 _ (283/256) (isub (1116128363/2500000000) (901956723/2000000000) (imul_nn (4487141341/10000000000) (2243577863/5000000000) pt190.1 hd16.1 (by norm_num)) (imul_px (-22627889/10000000000) (22627889/10000000000) pt190.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8925356097/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8948107751/10000000000) := sin_encl2 _ (283/256) (iadd (8925356097/10000000000) (8948107751/10000000000) (imul_nn (11170897/12500000) (1117093281/1250000000) pt190.2 hd16.1 (by norm_num)) (imul_px (-11361503/10000000000) (11361503/10000000000) pt190.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1116128363/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (901956723/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8925356097/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8948107751/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1068807577/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (272850761/2500000000) := imul_nn (1068807577/10000000000) (272850761/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (1068368181/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2165512333/10000000000) := imul_nn (1068368181/5000000000) (2165512333/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (376412049/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3408836819/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (171297859/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (609516863/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp139 rp140 h1 h2
  have hx17r : (32482082686257725521/819200000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324859075242932404371/8192000000000000000) := imul_nn (32482082686257725521/819200000000000000) (324859075242932404371/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1023231/524288) (1025793/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (2001/1024) (1281/524288) (by norm_num) hx17
  have hc17r : (-940634761/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3717207657/10000000000) := cos_encl2 _ (2001/1024) (isub (-940634761/2500000000) (-3717207657/10000000000) (imul_py (-3739878933/10000000000) (-467483471/1250000000) pt191.1 hd17.1 (by norm_num)) (imul_px (-22660111/10000000000) (22660111/10000000000) pt191.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4632585237/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4641736777/5000000000) := sin_encl2 _ (2001/1024) (iadd (4632585237/5000000000) (4641736777/5000000000) (imul_nn (2318577043/2500000000) (579645991/625000000) pt191.2 hd17.1 (by norm_num)) (imul_nx (-4568849/5000000000) (4568849/5000000000) pt191.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-940634761/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3717207657/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4632585237/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4641736777/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-882749549/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-107814279/1250000000) := imul_px (-882749549/10000000000) (-107814279/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (67181993/312500000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2178045727/10000000000) := imul_nn (67181993/312500000) (2178045727/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2128546843/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2546322587/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (3006313071/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3397079453/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3822731/16777216) := rpow_mid 18 (by norm_num) rp142 rp143 h1 h2
  have hx18r : (16568694805664634677/409600000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16570645806611739833/409600000000000000) := imul_nn (16568694805664634677/409600000000000000) (16570645806611739833/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1442735/524288) (1445457/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5641/2048) (1361/524288) (by norm_num) hx18
  have hc18r : (-92695087/100000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9249873487/10000000000) := cos_encl2 _ (5641/2048) (isub (-92695087/100000000) (-9249873487/10000000000) (imul_py (-4629853347/5000000000) (-9259675493/10000000000) pt192.1 hd18.1 (by norm_num)) (imul_px (-4901003/5000000000) (4901003/5000000000) pt192.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (3751904431/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3799991729/10000000000) := sin_encl2 _ (5641/2048) (iadd (3751904431/10000000000) (3799991729/10000000000) (imul_nn (1887970859/5000000000) (1887977221/5000000000) pt192.2 hd18.1 (by norm_num)) (imul_nx (-24037287/10000000000) (24037287/10000000000) pt192.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-92695087/100000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9249873487/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (3751904431/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3799991729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-528020237/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-520985511/2500000000) := imul_px (-528020237/2500000000) (-520985511/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (845281981/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (173167541/2000000000) := imul_nn (845281981/10000000000) (173167541/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (3293179/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (462380543/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (962898763/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2131458579/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (232401/1048576) := rpow_mid 19 (by norm_num) rp145 rp146 h1 h2
  have hx19r : (135029027145550618641/3276800000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42201539723788239137/1024000000000000000) := imul_nn (135029027145550618641/3276800000000000000) (42201539723788239137/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1839279/524288) (1842001/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3595/1024) (1361/524288) (by norm_num) hx19
  have hc19r : (-1867142419/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4658473741/5000000000) := cos_encl2 _ (3595/1024) (isub (-1867142419/2000000000) (-4658473741/5000000000) (imul_py (-9326345501/10000000000) (-2331578519/2500000000) pt193.1 hd19.1 (by norm_num)) (imul_nx (-4683297/5000000000) (4683297/5000000000) pt193.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-45405427/125000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3584001451/10000000000) := sin_encl2 _ (3595/1024) (iadd (-45405427/125000000) (-3584001451/10000000000) (imul_py (-721644777/2000000000) (-1804105863/5000000000) pt193.2 hd19.1 (by norm_num)) (imul_nx (-968411/400000000) (968411/400000000) pt193.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1867142419/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4658473741/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-45405427/125000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3584001451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2069119289/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2041343179/10000000000) := imul_px (-2069119289/10000000000) (-2041343179/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-402537027/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-98156839/1250000000) := imul_px (-402537027/5000000000) (-98156839/1250000000) hp19 hs19 (by norm_num)
  have hS19 : (-1026326697/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-394740659/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1523260499/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1738831223/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1811043/8388608) := rpow_mid 20 (by norm_num) rp148 rp149 h1 h2
  have hx20r : (137381286332869274091/3276800000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343493658218076898307/8192000000000000000) := imul_nn (137381286332869274091/3276800000000000000) (343493658218076898307/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4431623/1048576) (4437241/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8661/2048) (2809/1048576) (by norm_num) hx20
  have hc20r : (-2335755059/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4624054557/10000000000) := cos_encl2 _ (8661/2048) (isub (-2335755059/5000000000) (-4624054557/10000000000) (imul_py (-4647790677/10000000000) (-2323886999/5000000000) pt194.1 hd20.1 (by norm_num)) (imul_nx (-23719441/10000000000) (23719441/10000000000) pt194.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1773343541/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8841784267/10000000000) := sin_encl2 _ (8661/2048) (iadd (-1773343541/2000000000) (-8841784267/10000000000) (imul_py (-1106783359/1250000000) (-88542351/100000000) pt194.2 hd20.1 (by norm_num)) (imul_nx (-12450833/10000000000) (12450833/10000000000) pt194.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2335755059/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4624054557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1773343541/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8841784267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-126068379/1250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-986686177/10000000000) := imul_px (-126068379/1250000000) (-986686177/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-191426361/1000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-943335141/5000000000) := imul_px (-191426361/1000000000) (-943335141/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1530600213/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2565648813/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (283064347/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (397748041/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1766387/8388608) := rpow_mid 21 (by norm_num) rp151 rp152 h1 h2
  have hx21r : (139618754471515256179/3276800000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2181799920199426597/51200000000000000) := imul_nn (139618754471515256179/3276800000000000000) (2181799920199426597/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5147529/1048576) (5152887/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (10059/2048) (2679/1048576) (by norm_num) hx21
  have hc21r : (977058457/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2004210471/10000000000) := cos_encl2 _ (10059/2048) (isub (977058457/5000000000) (2004210471/10000000000) (imul_nn (989580231/5000000000) (1979166923/10000000000) pt195.1 hd21.1 (by norm_num)) (imul_nx (-6260887/2500000000) (6260887/2500000000) pt195.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4903622503/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9797099891/10000000000) := sin_encl2 _ (10059/2048) (iadd (-4903622503/5000000000) (-9797099891/10000000000) (imul_py (-1960437689/2000000000) (-2450539113/2500000000) pt195.2 hd21.1 (by norm_num)) (imul_px (-5056561/10000000000) (5056561/10000000000) pt195.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (977058457/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (2004210471/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4903622503/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9797099891/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (81322527/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (422026077/10000000000) := imul_nn (81322527/2000000000) (422026077/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-82604361/400000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2038580483/10000000000) := imul_px (-82604361/400000000) (-2038580483/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2654587791/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-133976421/625000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-932851637/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-447588319/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (862417/4194304) := rpow_mid 22 (by norm_num) rp154 rp155 h1 h2
  have hx22r : (141752115868515768407/3276800000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354422018744620721793/8192000000000000000) := imul_nn (141752115868515768407/3276800000000000000) (354422018744620721793/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (364393/65536) (364759/65536) hx22r (by norm_num)
  have hd22 := dtrig _ (11393/2048) (183/65536) (by norm_num) hx22
  have hc22r : (46864451/62500000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7535174507/10000000000) := cos_encl2 _ (11393/2048) (isub (46864451/62500000) (7535174507/10000000000) (imul_nn (187918217/250000000) (7516757987/10000000000) pt196.1 hd22.1 (by norm_num)) (imul_nx (-460413/250000000) (460413/250000000) pt196.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6616317327/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6574312647/10000000000) := sin_encl2 _ (11393/2048) (iadd (-6616317327/10000000000) (-6574312647/10000000000) (imul_py (-1648831961/2500000000) (-659530213/1000000000) pt196.2 hd22.1 (by norm_num)) (imul_px (-20989483/10000000000) (20989483/10000000000) pt196.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (46864451/62500000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7535174507/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6616317327/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6574312647/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (761634257/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (774677109/5000000000) := imul_nn (761634257/5000000000) (774677109/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-170052783/1250000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1335559689/10000000000) := imul_px (-170052783/1250000000) (-1335559689/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1131319277/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-297134259/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2293273901/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-222893501/1250000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3372085/16777216) := rpow_mid 23 (by norm_num) rp157 rp158 h1 h2
  have hx23r : (71895314624125799477/1638400000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359518902292755119067/8192000000000000000) := imul_nn (71895314624125799477/1638400000000000000) (359518902292755119067/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6482613/1048576) (6488395/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12667/2048) (2891/1048576) (by norm_num) hx23
  have hc23r : (9949155449/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1990919089/2000000000) := cos_encl2 _ (12667/2048) (isub (9949155449/10000000000) (1990919089/2000000000) (imul_nn (4975928267/5000000000) (248797359/250000000) pt197.1 hd23.1 (by norm_num)) (imul_nx (-540217/2000000000) (540217/2000000000) pt197.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1007131241/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-14878927/156250000) := sin_encl2 _ (12667/2048) (iadd (-1007131241/10000000000) (-14878927/156250000) (imul_py (-979693147/10000000000) (-489844711/5000000000) pt197.2 hd23.1 (by norm_num)) (imul_px (-13719047/5000000000) (13719047/5000000000) pt197.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9949155449/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (1990919089/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1007131241/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-14878927/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1975354267/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (2000793337/10000000000) := imul_nn (1975354267/10000000000) (2000793337/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-202425251/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-189064663/10000000000) := imul_px (-202425251/10000000000) (-189064663/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (84403499/1000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1406524819/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-155981197/625000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1972212671/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (206215/1048576) := rpow_mid 24 (by norm_num) rp160 rp161 h1 h2
  have hx24r : (145742370605883118859/3276800000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (364398830241628687223/8192000000000000000) := imul_nn (145742370605883118859/3276800000000000000) (364398830241628687223/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (129693/262144) (131171/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (1019/2048) (739/262144) (by norm_num) hx24
  have hc24r : (8774014399/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (27502997/31250000) := cos_encl2 _ (1019/2048) (isub (8774014399/10000000000) (27502997/31250000) (imul_nn (439373463/500000000) (8787504179/10000000000) pt198.1 hd24.1 (by norm_num)) (imul_px (-13454861/10000000000) (13454861/10000000000) pt198.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1187006071/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4797588277/10000000000) := sin_encl2 _ (1019/2048) (iadd (1187006071/2500000000) (4797588277/10000000000) (imul_nn (4772796797/10000000000) (1193203941/2500000000) pt198.2 hd24.1 (by norm_num)) (imul_px (-24772513/10000000000) (24772513/10000000000) pt198.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (8774014399/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (27502997/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1187006071/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4797588277/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1704223537/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (5408793/31250000) := imul_nn (1704223537/10000000000) (5408793/31250000) hp24 hc24 (by norm_num)
  have hi24 : (922234039/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (471751531/5000000000) := imul_nn (922234039/10000000000) (471751531/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (2548258527/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3137338579/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1573465113/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-1028709609/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (6311/32768) := rpow_mid 25 (by norm_num) rp163 rp164 h1 h2
  have hx25r : (18451803306573436613/409600000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (369079520955315760439/8192000000000000000) := imul_nn (18451803306573436613/409600000000000000) (369079520955315760439/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (558915/524288) (561853/524288) hx25r (by norm_num)
  have hd25 := dtrig _ (2189/2048) (1469/524288) (by norm_num) hx25
  have hc25r : (4786765857/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4835910187/10000000000) := cos_encl2 _ (2189/2048) (isub (4786765857/10000000000) (4835910187/10000000000) (imul_nn (2405664289/5000000000) (2405673733/5000000000) pt199.1 hd25.1 (by norm_num)) (imul_px (-24562721/10000000000) (24562721/10000000000) pt199.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (4376475617/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8779947431/10000000000) := sin_encl2 _ (2189/2048) (iadd (4376475617/5000000000) (8779947431/10000000000) (imul_nn (4383216063/5000000000) (8766466539/10000000000) pt199.2 hd25.1 (by norm_num)) (imul_px (-3370223/2500000000) (3370223/2500000000) pt199.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (4786765857/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (4835910187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (4376475617/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8779947431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (113799171/1250000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (186275813/2000000000) := imul_nn (113799171/1250000000) (186275813/2000000000) hp25 hc25 (by norm_num)
  have hi25 : (332944163/2000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (84549329/500000000) := imul_nn (332944163/2000000000) (84549329/500000000) hp25 hs25 (by norm_num)
  have hS25 : (691730379/2000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (1017179411/2500000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (45627851/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (662276971/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (791757/4194304) := rpow_mid 26 (by norm_num) rp166 rp167 h1 h2
  have hx26r : (149413049137083806283/3276800000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373576607146184227841/8192000000000000000) := imul_nn (149413049137083806283/3276800000000000000) (373576607146184227841/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1693389/1048576) (1699123/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3313/2048) (2867/1048576) (by norm_num) hx26
  have hc26r : (-247967329/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-441309297/10000000000) := cos_encl2 _ (3313/2048) (isub (-247967329/5000000000) (-441309297/10000000000) (imul_py (-234311427/5000000000) (-468621101/10000000000) pt200.1 hd26.1 (by norm_num)) (imul_px (-6827951/2500000000) (6827951/2500000000) pt200.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (2496923739/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9990294899/10000000000) := sin_encl2 _ (3313/2048) (iadd (2496923739/2500000000) (9990294899/10000000000) (imul_nn (4994488129/5000000000) (9989013597/10000000000) pt200.2 hd26.1 (by norm_num)) (imul_nx (-640651/5000000000) (640651/5000000000) pt200.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-247967329/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-441309297/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (2496923739/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9990294899/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-93617377/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-82252107/10000000000) := imul_px (-93617377/10000000000) (-82252107/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (930763259/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (942931881/5000000000) := imul_nn (930763259/5000000000) (942931881/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (1682517259/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (3986465537/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (97639111/500000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2548140733/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3106451/16777216) := rpow_mid 27 (by norm_num) rp168 rp169 h1 h2
  have hx27r : (18892972854756148357/409600000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (377903950893025562369/8192000000000000000) := imul_nn (18892972854756148357/409600000000000000) (377903950893025562369/8192000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (280903/131072) (281657/131072) hx27r (by norm_num)
  have hd27 := dtrig _ (4395/2048) (377/131072) (by norm_num) hx27
  have hc27r : (-2732079319/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2707933657/5000000000) := cos_encl2 _ (4395/2048) (isub (-2732079319/5000000000) (-2707933657/5000000000) (imul_py (-1360006057/2500000000) (-1360000431/2500000000) pt201.1 hd27.1 (by norm_num)) (imul_px (-2413441/1000000000) (2413441/1000000000) pt201.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (4187577351/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4203241749/5000000000) := sin_encl2 _ (4395/2048) (iadd (4187577351/5000000000) (4203241749/5000000000) (imul_nn (1678160349/2000000000) (1678167291/2000000000) pt201.2 hd27.1 (by norm_num)) (imul_nx (-15647043/10000000000) (15647043/10000000000) pt201.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-2732079319/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-2707933657/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (4187577351/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (4203241749/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-1011737649/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-989966931/10000000000) := imul_px (-1011737649/10000000000) (-989966931/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (153089537/1000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (389133827/2500000000) := imul_nn (153089537/1000000000) (389133827/2500000000) hp27 hs27 (by norm_num)
  have hS27 : (2353296869/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (1498249303/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (348367759/1000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4104676041/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1504869/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3049175/16777216) := rpow_mid 28 (by norm_num) rp171 rp172 h1 h2
  have hx28r : (76405783316040648811/1638400000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (47759237667662782593/1024000000000000000) := imul_nn (76405783316040648811/1638400000000000000) (47759237667662782593/1024000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (21725/8192) (21771/8192) hx28r (by norm_num)
  have hd28 := dtrig _ (5437/2048) (23/8192) (by norm_num) hx28
  have hc28r : (-8851442561/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1765027857/2000000000) := cos_encl2 _ (5437/2048) (isub (-8851442561/10000000000) (-1765027857/2000000000) (imul_py (-8838308341/10000000000) (-1767654701/2000000000) pt202.1 hd28.1 (by norm_num)) (imul_px (-656711/500000000) (656711/500000000) pt202.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (4653233421/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2351440517/5000000000) := sin_encl2 _ (5437/2048) (iadd (4653233421/10000000000) (2351440517/5000000000) (imul_nn (584756001/1250000000) (4678066447/10000000000) pt202.2 hd28.1 (by norm_num)) (imul_nx (-24814587/10000000000) (24814587/10000000000) pt202.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-8851442561/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1765027857/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (4653233421/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (2351440517/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-402176341/2500000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-395795063/2500000000) := imul_px (-402176341/2500000000) (-395795063/2500000000) hp28 hc28 (by norm_num)
  have hi28 : (834763851/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (21368127/250000000) := imul_nn (834763851/10000000000) (21368127/250000000) hp28 hs28 (by norm_num)
  have hS28 : (148918301/2000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (706659177/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (4318441441/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4959401121/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2955769/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1497455/8388608) := rpow_mid 29 (by norm_num) rp174 rp175 h1 h2
  have hx29r : (19302602433413291069/409600000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (3088780057297459239/65536000000000000) := imul_nn (19302602433413291069/409600000000000000) (3088780057297459239/65536000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (3295875/1048576) (3301757/1048576) hx29r (by norm_num)
  have hd29 := dtrig _ (6443/2048) (2941/1048576) (by norm_num) hx29
  have hc29r : (-2000005311/2000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9999740209/10000000000) := cos_encl2 _ (6443/2048) (isub (-2000005311/2000000000) (-9999740209/10000000000) (imul_py (-9999903049/10000000000) (-1999972743/2000000000) pt203.1 hd29.1 (by norm_num)) (imul_nx (-61753/5000000000) (61753/5000000000) pt203.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (-1441631/200000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3197359/2000000000) := sin_encl2 _ (6443/2048) (iadd (-1441631/200000000) (-3197359/2000000000) (imul_py (-2201713/500000000) (-8806817/2000000000) pt203.2 hd29.1 (by norm_num)) (imul_nx (-2804729/1000000000) (2804729/1000000000) pt203.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-2000005311/2000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9999740209/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (-1441631/200000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3197359/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-27892347/156250000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1761729843/10000000000) := imul_px (-27892347/156250000) (-1761729843/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-12867317/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1408257/5000000000) := imul_px (-12867317/10000000000) (-1408257/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-1040518703/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-348411489/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (1076393531/2500000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (4956584607/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (1452275/8388608) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1471701/8388608) := rpow_mid 30 (by norm_num) rp205 rp206 h1 h2
  have hx30r : (155975510725601383531/3276800000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (389984692978867778677/8192000000000000000) := imul_nn (155975510725601383531/3276800000000000000) (389984692978867778677/8192000000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (3793377/1048576) (3799583/1048576) hx30r (by norm_num)
  have hd30 := dtrig _ (7415/2048) (3103/1048576) (by norm_num) hx30
  have hc30r : (-8888142809/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2215206343/2500000000) := cos_encl2 _ (7415/2048) (isub (-8888142809/10000000000) (-2215206343/2500000000) (imul_py (-55465647/62500000) (-8874464661/10000000000) pt204.1 hd30.1 (by norm_num)) (imul_nx (-13639289/10000000000) (13639289/10000000000) pt204.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-927059023/2000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2291375579/5000000000) := sin_encl2 _ (7415/2048) (iadd (-927059023/2000000000) (-2291375579/5000000000) (imul_py (-1152258307/2500000000) (-921802609/2000000000) pt204.2 hd30.1 (by norm_num)) (imul_nx (-26261887/10000000000) (26261887/10000000000) pt204.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-8888142809/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-2215206343/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-927059023/2000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-2291375579/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-1559339603/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1534027477/10000000000) := imul_px (-1559339603/10000000000) (-1534027477/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-203304543/2500000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-396693643/5000000000) := imul_px (-203304543/2500000000) (-396693643/5000000000) hp30 hs30 (by norm_num)
  have hS30 : (-1299929153/5000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-941219483/5000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (218272247/625000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (4163197321/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have e1 := imul_nx (455903187/5000000000) (79341379/625000000) hM hS30 (by norm_num)
  have e2 := imul_nn (12218929413/2500000000) (58271041019/10000000000) hT hI30 (by norm_num)
  have e3 := icmul (-4678018809/1000000000) (-4602082431/1000000000) (((30:ℕ)):ℝ) (by positivity) hr30 (by norm_num)
  have hPR : (5873703/19531250) ≤ PRe 30 σ t ∧ PRe 30 σ t ≤ (13519678773/10000000000) := iadd (5873703/19531250) (13519678773/10000000000) (iadd (24893762013/5000000000) (59540503083/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4548680927/1250000000) (-3293104879/1250000000) hT hS30 (by norm_num)
  have f2 := imul_py (-254101399/1250000000) (-845804957/5000000000) hM hI30 (by norm_num)
  have f3 := icmul (-609913629/250000000) (-1190080929/500000000) (((30:ℕ)):ℝ) (by positivity) hi30 (by norm_num)
  have hPI : (-5448109461/5000000000) ≤ PIm 30 σ t ∧ PIm 30 σ t ≤ (2112933/250000000) := isub (-5448109461/5000000000) (2112933/250000000) (isub (-17348918751/5000000000) (-75975087/31250000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (131/256) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (3/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (743044559/10000000000) (761396291/10000000000) hM hr30 (by norm_num)
  have u2 := imul_px (-2845593531/2500000000) (-5551749809/5000000000) hT hi30 (by norm_num)
  have hY := iadd (-2127865913/2000000000) (-10342103327/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-10912807509/5000000000) (-21468800679/10000000000) hT hr30 (by norm_num)
  have v2 := imul_nx (192148483/5000000000) (198539593/5000000000) hM hi30 (by norm_num)
  have hYI := isub (-5555673551/2500000000) (-4370619529/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-629425049/2500000000) (-495727539/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1961594957263/10000000000) (-1961094604767/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (656018257/2000000000) (273373127/625000000) hT h2s (by norm_num)
  have g1 := imul_nx (30083730087/1000000000) (305879270191/10000000000) hw hr30 (by norm_num)
  have g2 := imul_px (-44462399/1250000000) (-4066223/156250000) hwi hi30 (by norm_num)
  have hZ := iadd (150240800839/5000000000) (305619031919/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-68205047/1000000000) (-100635003/2000000000) hwi hr30 (by norm_num)
  have g4 := imul_nx (77795376303/5000000000) (31904093307/2000000000) hw hi30 (by norm_num)
  have hZI := isub (-32040503401/2000000000) (-156093927621/10000000000) g3 g4 (by norm_num)
  have hPR2 : (4506529357/5000000000) ≤ PRe2 30 σ t ∧ PRe2 30 σ t ≤ (153814729/78125000) := PRe2_encl 30 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-103669273/2500000000) ≤ PIm2 30 σ t ∧ PIm2 30 σ t ≤ (10762270179/10000000000) := PIm2_encl 30 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4506529357/5000000000)^2 ≤ PRe2 30 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 30 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 30 σ t (131/256) (33/64) (114661/8192) (1471701/8388608) (4506529357/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp30.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (114661/8192) ≤ t) (h4 : t ≤ (229349/16384)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114661/8192) ≤ t ∧ t ≤ (229349/16384) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp94 rp95 h1 h2
  have hx2r : (39738474435038552127/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (79486306357223358533/8192000000000000000) := imul_nn (39738474435038552127/4096000000000000000) (79486306357223358533/8192000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (896049/262144) (896463/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3501/1024) (207/262144) (by norm_num) hx2
  have hc2r : (-4809999449/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-192313433/200000000) := cos_encl2 _ (3501/1024) (isub (-4809999449/5000000000) (-192313433/200000000) (imul_py (-4808918387/5000000000) (-4808916887/5000000000) pt207.1 hd2.1 (by norm_num)) (imul_nx (-540531/2500000000) (540531/2500000000) pt207.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-686424767/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2730508909/10000000000) := sin_encl2 _ (3501/1024) (iadd (-686424767/2500000000) (-2730508909/10000000000) (imul_py (-85565763/312500000) (-2738103561/10000000000) pt207.2 hd2.1 (by norm_num)) (imul_nx (-1898663/2500000000) (1898663/2500000000) pt207.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4809999449/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-192313433/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-686424767/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2730508909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6747337467/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-33630317/50000000) := imul_px (-6747337467/10000000000) (-33630317/50000000) hp2 hc2 (by norm_num)
  have hi2 : (-1925796291/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-477490723/2500000000) := imul_px (-1925796291/10000000000) (-477490723/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3252662533/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16369683/50000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1925796291/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-477490723/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp97 rp98 h1 h2
  have hx3r : (62983991815433648329/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (251965629793946251651/16384000000000000000) := imul_nn (62983991815433648329/4096000000000000000) (251965629793946251651/16384000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2947105/1048576) (2949087/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2879/1024) (991/1048576) (by norm_num) hx3
  have hc3r : (-1892652449/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-378285271/400000000) := cos_encl2 _ (2879/1024) (isub (-1892652449/2000000000) (-378285271/400000000) (imul_py (-9460199123/10000000000) (-9460194897/10000000000) pt208.1 hd3.1 (by norm_num)) (imul_px (-1531561/5000000000) (1531561/5000000000) pt208.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3232142889/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1625012921/5000000000) := sin_encl2 _ (2879/1024) (iadd (3232142889/10000000000) (1625012921/5000000000) (imul_nn (3241083641/10000000000) (324108509/1000000000) pt208.2 hd3.1 (by norm_num)) (imul_nx (-558797/625000000) (558797/625000000) pt208.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1892652449/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-378285271/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3232142889/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1625012921/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5393728877/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5367149403/10000000000) := imul_px (-5393728877/10000000000) (-5367149403/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (229289839/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1852401189/10000000000) := imul_nn (229289839/1250000000) (1852401189/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-267633293/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-2093212803/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-91477579/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-57561703/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp100 rp101 h1 h2
  have hx4r : (79476948870130421619/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (15897261271434488611/819200000000000000) := imul_nn (79476948870130421619/4096000000000000000) (15897261271434488611/819200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (72613/131072) (72923/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (1137/2048) (155/131072) (by norm_num) hx4
  have hc4r : (2122959723/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2126077793/2500000000) := cos_encl2 _ (1137/2048) (isub (2122959723/2500000000) (2126077793/2500000000) (imul_nn (424903603/500000000) (2124519501/2500000000) pt209.1 hd4.1 (by norm_num)) (imul_px (-389573/625000000) (389573/625000000) pt209.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1052174749/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2640488171/5000000000) := sin_encl2 _ (1137/2048) (iadd (1052174749/2000000000) (2640488171/5000000000) (imul_nn (3294327/6250000) (5270926887/10000000000) pt209.2 hd4.1 (by norm_num)) (imul_px (-2009891/2000000000) (2009891/2000000000) pt209.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2122959723/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2126077793/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1052174749/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2640488171/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2077468459/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4183635859/10000000000) := imul_nn (2077468459/5000000000) (4183635859/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (321758909/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (16237119/62500000) := imul_nn (321758909/1250000000) (16237119/62500000) hp4 hs4 (by norm_num)
  have hS4 : (1006935287/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (130651441/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2482593693/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2540377337/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp103 rp104 h1 h2
  have hx5r : (184539760477499361387/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (36912297577905252151/1638400000000000000) := imul_nn (184539760477499361387/8192000000000000000) (36912297577905252151/1638400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3855895/1048576) (3858921/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3767/1024) (1513/1048576) (by norm_num) hx5
  have hc5r : (-8599249941/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8584475353/10000000000) := cos_encl2 _ (3767/1024) (isub (-8599249941/10000000000) (-8584475353/10000000000) (imul_py (-107398339/125000000) (-4295929087/5000000000) pt210.1 hd5.1 (by norm_num)) (imul_nx (-7382821/10000000000) (7382821/10000000000) pt210.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-128225479/250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2552109631/5000000000) := sin_encl2 _ (3767/1024) (iadd (-128225479/250000000) (-2552109631/5000000000) (imul_py (-1637319/3200000) (-5116616547/10000000000) pt210.2 hd5.1 (by norm_num)) (imul_nx (-2479457/2000000000) (2479457/2000000000) pt210.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8599249941/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8584475353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-128225479/250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2552109631/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3773850421/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3743753201/10000000000) := imul_px (-3773850421/10000000000) (-3743753201/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1125455781/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-34781059/156250000) := imul_px (-1125455781/5000000000) (-34781059/156250000) hp5 hs5 (by norm_num)
  have hS5 : (-1759979847/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-330666029/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (231682131/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (314389561/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp106 rp107 h1 h2
  have hx6r : (205444932501050920981/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (82187648501637861361/3276800000000000000) := imul_nn (205444932501050920981/8192000000000000000) (82187648501637861361/3276800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1632845/262144) (1633715/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (1595/256) (435/262144) (by norm_num) hx6
  have hc6r : (9985219921/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9986982411/10000000000) := cos_encl2 _ (1595/256) (isub (9985219921/10000000000) (9986982411/10000000000) (imul_nn (9986094291/10000000000) (9986108041/10000000000) pt211.1 hd6.1 (by norm_num)) (imul_nx (-87437/1000000000) (87437/1000000000) pt211.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-543492319/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-51034983/1000000000) := sin_encl2 _ (1595/256) (iadd (-543492319/10000000000) (-51034983/1000000000) (imul_py (-263460719/5000000000) (-526920711/10000000000) pt211.2 hd6.1 (by norm_num)) (imul_px (-16570881/10000000000) (16570881/10000000000) pt211.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9985219921/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9986982411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-543492319/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-51034983/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3963905103/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1996226657/5000000000) := imul_nn (3963905103/10000000000) (1996226657/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-54317401/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-202597269/10000000000) := imul_px (-54317401/2500000000) (-202597269/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (275490657/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2339123169/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (14412527/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (27948073/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp109 rp110 h1 h2
  have hx7r : (223120003600724150519/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (111573136693972832799/4096000000000000000) := imul_nn (223120003600724150519/8192000000000000000) (111573136693972832799/4096000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (551331/262144) (552285/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4311/2048) (477/262144) (by norm_num) hx7
  have hc7r : (-5107051231/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1015144119/2000000000) := cos_encl2 _ (4311/2048) (isub (-5107051231/10000000000) (-1015144119/2000000000) (imul_py (-318211883/625000000) (-2545690849/5000000000) pt212.1 hd7.1 (by norm_num)) (imul_px (-15661103/10000000000) (15661103/10000000000) pt212.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8597564411/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8616107357/10000000000) := sin_encl2 _ (4311/2048) (iadd (8597564411/10000000000) (8616107357/10000000000) (imul_nn (8606828759/10000000000) (8606843009/10000000000) pt212.2 hd7.1 (by norm_num)) (imul_nx (-2316087/2500000000) (2316087/2500000000) pt212.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5107051231/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1015144119/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8597564411/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8616107357/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-943382619/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1860989283/10000000000) := imul_px (-943382619/5000000000) (-1860989283/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3152256893/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1591581043/5000000000) := imul_nn (3152256893/10000000000) (1591581043/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (158580009/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (239066943/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (158333471/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1647477189/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp112 rp113 h1 h2
  have hx8r : (238430846610444467561/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (476917838142933056723/16384000000000000000) := imul_nn (238430846610444467561/8192000000000000000) (476917838142933056723/16384000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2082589/524288) (2084579/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8139/2048) (995/524288) (by norm_num) hx8
  have hc8r : (-1348822957/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3358014443/5000000000) := cos_encl2 _ (8139/2048) (isub (-1348822957/2000000000) (-3358014443/5000000000) (imul_py (-841259737/1250000000) (-269202631/400000000) pt213.1 hd8.1 (by norm_num)) (imul_nx (-14036889/10000000000) (14036889/10000000000) pt213.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7409126357/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-115368253/156250000) := sin_encl2 _ (8139/2048) (iadd (-7409126357/10000000000) (-115368253/156250000) (imul_py (-1479270787/2000000000) (-3698170307/5000000000) pt213.2 hd8.1 (by norm_num)) (imul_nx (-6386211/5000000000) (6386211/5000000000) pt213.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1348822957/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3358014443/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7409126357/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-115368253/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2327003593/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1149282009/5000000000) := imul_px (-2327003593/10000000000) (-1149282009/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-639115147/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2527029657/10000000000) := imul_px (-639115147/2500000000) (-2527029657/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-80393743/400000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-455107533/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (9534513/156250000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (767924721/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp115 rp116 h1 h2
  have hx9r : (62983991815460249681/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (503931259587689070739/16384000000000000000) := imul_nn (62983991815460249681/2048000000000000000) (503931259587689070739/16384000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5894211/1048576) (5898173/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2879/512) (1981/1048576) (by norm_num) hx9
  have hc9r : (246483567/312500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (494416171/625000000) := cos_encl2 _ (2879/512) (isub (246483567/312500000) (494416171/625000000) (imul_nn (7899059391/10000000000) (7899073489/10000000000) pt214.1 hd9.1 (by norm_num)) (imul_nx (-11585247/10000000000) (11585247/10000000000) pt214.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6147185223/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3058663981/5000000000) := sin_encl2 _ (2879/512) (iadd (-6147185223/10000000000) (-3058663981/5000000000) (imul_py (-1226452413/2000000000) (-76653139/125000000) pt214.2 hd9.1 (by norm_num)) (imul_px (-7461579/5000000000) (7461579/5000000000) pt214.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (246483567/312500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (494416171/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6147185223/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3058663981/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2540425537/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (642464457/2500000000) := imul_nn (2540425537/10000000000) (642464457/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-499243887/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1970290601/10000000000) := imul_px (-499243887/2500000000) (-1970290601/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (265290981/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (46839231/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-346691679/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-30059147/250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp118 rp119 h1 h2
  have hx10r : (26401670934768298571/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (264047794246648017681/8192000000000000000) := imul_nn (26401670934768298571/819200000000000000) (264047794246648017681/8192000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (425947/524288) (428069/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (417/512) (1061/524288) (by norm_num) hx10
  have hc10r : (6847929237/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6877382027/10000000000) := cos_encl2 _ (417/512) (isub (6847929237/10000000000) (6877382027/10000000000) (imul_nn (1372529721/2000000000) (6862662659/10000000000) pt215.1 hd10.1 (by norm_num)) (imul_px (-1839921/1250000000) (1839921/1250000000) pt215.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7259601211/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3643696003/5000000000) := sin_encl2 _ (417/512) (iadd (7259601211/10000000000) (3643696003/5000000000) (imul_nn (7273489161/10000000000) (909188007/1250000000) pt215.2 hd10.1 (by norm_num)) (imul_px (-277759/200000000) (277759/200000000) pt215.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6847929237/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (6877382027/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7259601211/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3643696003/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1044489439/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (264615109/1250000000) := imul_nn (1044489439/5000000000) (264615109/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (4429121/20000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2243125681/10000000000) := imul_nn (4429121/20000000) (2243125681/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (65489021/250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (358293571/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (103474223/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1040759801/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp121 rp122 h1 h2
  have hx11r : (137472534937113289937/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (549954882921238169787/16384000000000000000) := imul_nn (137472534937113289937/4096000000000000000) (549954882921238169787/16384000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2250467/1048576) (2255133/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (275/128) (2333/1048576) (by norm_num) hx11
  have hc11r : (-1369783197/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1088368113/2000000000) := cos_encl2 _ (275/128) (isub (-1369783197/2500000000) (-1088368113/2000000000) (imul_py (-1092098687/2000000000) (-2730239959/5000000000) pt216.1 hd11.1 (by norm_num)) (imul_px (-18639353/10000000000) (18639353/10000000000) pt216.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4182680121/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (335587173/400000000) := sin_encl2 _ (275/128) (iadd (4182680121/5000000000) (335587173/400000000) (imul_nn (1675501883/2000000000) (1047191269/1250000000) pt216.2 hd11.1 (by norm_num)) (imul_nx (-12149173/10000000000) (12149173/10000000000) pt216.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1369783197/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1088368113/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4182680121/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (335587173/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1606245377/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-790219063/5000000000) := imul_px (-1606245377/10000000000) (-790219063/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (485899361/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2459492067/10000000000) := imul_nn (485899361/2000000000) (2459492067/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1013315463/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (642955221/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3257290589/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (875062967/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp124 rp125 h1 h2
  have hx12r : (284921881371234430643/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (569910855222432820657/16384000000000000000) := imul_nn (284921881371234430643/8192000000000000000) (569910855222432820657/16384000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1764005/524288) (1766235/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6895/2048) (1115/524288) (by norm_num) hx12
  have hc12r : (-9752450261/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4871467109/5000000000) := cos_encl2 _ (6895/2048) (isub (-9752450261/10000000000) (-4871467109/5000000000) (imul_py (-4873851631/5000000000) (-9747681217/10000000000) pt217.1 hd12.1 (by norm_num)) (imul_nx (-4746999/10000000000) (4746999/10000000000) pt217.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-112641639/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2211366971/10000000000) := sin_encl2 _ (6895/2048) (iadd (-112641639/500000000) (-2211366971/10000000000) (imul_py (-174383/781250) (-2232097351/10000000000) pt217.2 hd12.1 (by norm_num)) (imul_nx (-1036519/500000000) (1036519/500000000) pt217.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9752450261/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4871467109/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-112641639/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2211366971/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-273449209/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1352716147/5000000000) := imul_px (-273449209/1000000000) (-1352716147/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-5053379/80000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-614055631/10000000000) := imul_px (-5053379/80000000) (-614055631/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1721176627/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-354880463/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1312809107/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2886196237/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp127 rp128 h1 h2
  have hx13r : (294099658275789741939/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (58826857018465085807/1638400000000000000) := imul_nn (294099658275789741939/8192000000000000000) (58826857018465085807/1638400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4702327/1048576) (4707209/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9189/2048) (2441/1048576) (by norm_num) hx13
  have hc13r : (-451866823/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2213949173/10000000000) := cos_encl2 _ (9189/2048) (isub (-451866823/2000000000) (-2213949173/10000000000) (imul_py (-89465787/400000000) (-2236638613/10000000000) pt218.1 hd13.1 (by norm_num)) (imul_nx (-141809/62500000) (141809/62500000) pt218.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-609491797/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1948285777/2000000000) := sin_encl2 _ (9189/2048) (iadd (-609491797/625000000) (-1948285777/2000000000) (imul_py (-1218332753/1250000000) (-9746635613/10000000000) pt218.2 hd13.1 (by norm_num)) (imul_nx (-650841/1250000000) (650841/1250000000) pt218.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-451866823/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2213949173/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-609491797/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1948285777/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-76008993/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-589916231/10000000000) := imul_px (-76008993/1250000000) (-589916231/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2624595337/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1297822707/5000000000) := imul_px (-2624595337/10000000000) (-1297822707/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2329248571/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2009438083/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1022877/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (290550823/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp130 rp131 h1 h2
  have hx14r : (3782461905886344319/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (75658144936266855631/2048000000000000000) := imul_nn (3782461905886344319/102400000000000000) (75658144936266855631/2048000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5790419/1048576) (5795117/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5657/1024) (2349/1048576) (by norm_num) hx14
  have hc14r : (7241388459/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7272232917/10000000000) := cos_encl2 _ (5657/1024) (isub (7241388459/10000000000) (7272232917/10000000000) (imul_nn (7256801583/10000000000) (7256819793/10000000000) pt219.1 hd14.1 (by norm_num)) (imul_nx (-3853281/2500000000) (3853281/2500000000) pt219.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3448279691/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-858003617/1250000000) := sin_encl2 _ (5657/1024) (iadd (-3448279691/5000000000) (-858003617/1250000000) (imul_py (-860037849/1250000000) (-3440142763/5000000000) pt219.2 hd14.1 (by norm_num)) (imul_px (-1625659/1000000000) (1625659/1000000000) pt219.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7241388459/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7272232917/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3448279691/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-858003617/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (185716023/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (75375947/400000000) := imul_nn (185716023/1000000000) (75375947/400000000) hp14 hc14 (by norm_num)
  have hi14 : (-357410647/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-110023803/625000000) := imul_px (-357410647/2000000000) (-110023803/625000000) hp14 hs14 (by norm_num)
  have hS14 : (-472088341/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-7814963/625000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-893015179/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-58793201/400000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp133 rp134 h1 h2
  have hx15r : (310507744108472834131/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (2426127365518733591/64000000000000000) := imul_nn (310507744108472834131/8192000000000000000) (2426127365518733591/64000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (107301/524288) (109787/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (53/256) (1243/524288) (by norm_num) hx15
  have hc15r : (9781553807/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9791328073/10000000000) := cos_encl2 _ (53/256) (isub (9781553807/10000000000) (9791328073/10000000000) (imul_nn (9786427187/10000000000) (9786454693/10000000000) pt220.1 hd15.1 (by norm_num)) (imul_px (-243669/500000000) (243669/500000000) pt220.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1016173361/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1039378313/5000000000) := sin_encl2 _ (53/256) (iadd (1016173361/5000000000) (1039378313/5000000000) (imul_nn (411109757/2000000000) (2055554563/10000000000) pt220.2 hd15.1 (by norm_num)) (imul_px (-23202063/10000000000) (23202063/10000000000) pt220.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9781553807/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9791328073/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1016173361/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1039378313/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2420948583/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2449141637/10000000000) := imul_nn (2420948583/10000000000) (2449141637/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (20120349/400000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (519967197/10000000000) := imul_nn (20120349/400000000) (519967197/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (974430121/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2324102229/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1283021633/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-237465707/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp136 rp137 h1 h2
  have hx16r : (158953897740313931281/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (158972612714294199981/4096000000000000000) := imul_nn (158953897740313931281/4096000000000000000) (158972612714294199981/4096000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1161809/1048576) (1166767/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1137/1024) (2479/1048576) (by norm_num) hx16
  have hc16r : (44222741/100000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (892929077/2000000000) := cos_encl2 _ (1137/1024) (isub (44222741/100000000) (892929077/2000000000) (imul_nn (4443453533/10000000000) (138858311/312500000) pt221.1 hd16.1 (by norm_num)) (imul_px (-21179433/10000000000) (21179433/10000000000) pt221.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8948019471/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4484527313/5000000000) := sin_encl2 _ (1137/1024) (iadd (8948019471/10000000000) (4484527313/5000000000) (imul_nn (895852453/1000000000) (8958549567/10000000000) pt221.2 hd16.1 (by norm_num)) (imul_px (-10505059/10000000000) (10505059/10000000000) pt221.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (44222741/100000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (892929077/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8948019471/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4484527313/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (132336931/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (540239619/5000000000) := imul_nn (132336931/1250000000) (540239619/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (2142161989/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2170581641/10000000000) := imul_nn (2142161989/10000000000) (2170581641/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (300755569/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3404581467/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (214785089/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1220718813/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp139 rp140 h1 h2
  have hx17r : (81214768810680500359/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (649794647246154350739/16384000000000000000) := imul_nn (81214768810680500359/2048000000000000000) (649794647246154350739/16384000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2051573/1048576) (2056715/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1003/512) (2571/1048576) (by norm_num) hx17
  have hc17r : (-3807813681/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1881206483/5000000000) := cos_encl2 _ (1003/512) (isub (-3807813681/10000000000) (-1881206483/5000000000) (imul_py (-3785119013/10000000000) (-1892553817/5000000000) pt222.1 hd17.1 (by norm_num)) (imul_px (-5673667/2500000000) (5673667/2500000000) pt222.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4623327849/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2316311241/2500000000) := sin_encl2 _ (1003/512) (iadd (4623327849/5000000000) (2316311241/2500000000) (imul_nn (9255936419/10000000000) (9255964243/10000000000) pt222.2 hd17.1 (by norm_num)) (imul_nx (-9280721/10000000000) (9280721/10000000000) pt222.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3807813681/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1881206483/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4623327849/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2316311241/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-35734867/400000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-218250837/2500000000) := imul_px (-35734867/400000000) (-218250837/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (107276387/500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (108688451/500000000) := imul_nn (107276387/500000000) (108688451/500000000) hp17 hs17 (by norm_num)
  have hS17 : (422836803/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2531578119/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (46947939/156250000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3394487833/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3822731/16777216) := rpow_mid 18 (by norm_num) rp142 rp143 h1 h2
  have hx18r : (41426614516503034883/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (33145193615096640697/819200000000000000) := imul_nn (41426614516503034883/1024000000000000000) (33145193615096640697/819200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2890127/1048576) (2895473/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2825/1024) (2673/1048576) (by norm_num) hx18
  have hc18r : (-290179141/312500000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9266658907/10000000000) := cos_encl2 _ (2825/1024) (isub (-290179141/312500000) (-9266658907/10000000000) (imul_py (-463810539/500000000) (-9276180639/10000000000) pt223.1 hd18.1 (by norm_num)) (imul_px (-2380433/2500000000) (2380433/2500000000) pt223.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (927891813/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1879436347/5000000000) := sin_encl2 _ (2825/1024) (iadd (927891813/2500000000) (1879436347/5000000000) (imul_nn (233450869/625000000) (1867613021/5000000000) pt223.2 hd18.1 (by norm_num)) (imul_nx (-5911663/2500000000) (5911663/2500000000) pt223.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-290179141/312500000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9266658907/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (927891813/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1879436347/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-132236099/625000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-20877237/100000000) := imul_px (-132236099/625000000) (-20877237/100000000) hp18 hc18 (by norm_num)
  have hi18 : (209048563/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (856468629/10000000000) := imul_nn (209048563/2500000000) (856468629/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-1593569/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (443854419/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (960215587/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2125478231/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (232401/1048576) := rpow_mid 19 (by norm_num) rp145 rp146 h1 h2
  have hx19r : (337612317790095280839/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (84413016929131168033/2048000000000000000) := imul_nn (337612317790095280839/8192000000000000000) (84413016929131168033/2048000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3683711/1048576) (3689089/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (225/64) (2689/1048576) (by norm_num) hx19
  have hc19r : (-9317985821/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9299215793/10000000000) := cos_encl2 _ (225/64) (isub (-9317985821/10000000000) (-9299215793/10000000000) (imul_py (-581788507/625000000) (-4654292751/5000000000) pt224.1 hd19.1 (by norm_num)) (imul_nx (-9369709/10000000000) (9369709/10000000000) pt224.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-735518157/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-226864761/625000000) := sin_encl2 _ (225/64) (iadd (-735518157/2000000000) (-226864761/625000000) (imul_py (-57089367/156250000) (-3653707473/10000000000) pt224.2 hd19.1 (by norm_num)) (imul_nx (-23871297/10000000000) (23871297/10000000000) pt224.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9317985821/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9299215793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-735518157/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-226864761/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-16134301/78125000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1018729083/5000000000) := imul_px (-16134301/78125000) (-1018729083/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-815082337/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-7952971/100000000) := imul_px (-815082337/10000000000) (-7952971/100000000) hp19 hs19 (by norm_num)
  have hS19 : (-2066784097/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1593603747/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3025780011/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1727829681/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1811043/8388608) := rpow_mid 20 (by norm_num) rp148 rp149 h1 h2
  have hx20r : (343493658217866151389/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (687068201207539778563/16384000000000000000) := imul_nn (343493658217866151389/8192000000000000000) (687068201207539778563/16384000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4436799/1048576) (4442305/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8671/2048) (2753/1048576) (by norm_num) hx20
  have hc20r : (-925561519/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-458117997/1000000000) := cos_encl2 _ (8671/2048) (isub (-925561519/2000000000) (-458117997/1000000000) (imul_py (-2302250859/5000000000) (-4604485847/10000000000) pt225.1 hd20.1 (by norm_num)) (imul_nx (-23305877/10000000000) (23305877/10000000000) pt225.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8888944481/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1772947193/2000000000) := sin_encl2 _ (8671/2048) (iadd (-8888944481/10000000000) (-1772947193/2000000000) (imul_py (-8876855521/10000000000) (-355072997/400000000) pt225.2 hd20.1 (by norm_num)) (imul_nx (-18889/15625000) (18889/15625000) pt225.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-925561519/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-458117997/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8888944481/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1772947193/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-999111957/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-977537547/10000000000) := imul_px (-999111957/10000000000) (-977537547/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1919062219/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-945783871/5000000000) := imul_px (-1919062219/10000000000) (-945783871/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1532948027/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1285570647/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (34584931/312500000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (78204581/500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1766387/8388608) := rpow_mid 21 (by norm_num) rp151 rp152 h1 h2
  have hx21r : (349087987231697393941/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (4364113603560219173/102400000000000000) := imul_nn (349087987231697393941/8192000000000000000) (4364113603560219173/102400000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1288127/262144) (1289537/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (10069/2048) (705/262144) (by norm_num) hx21
  have hc21r : (200066273/1000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1026670357/5000000000) := cos_encl2 _ (10069/2048) (isub (200066273/1000000000) (1026670357/5000000000) (imul_nn (253374757/1250000000) (506751347/2500000000) pt226.1 hd21.1 (by norm_num)) (imul_nx (-13167663/5000000000) (13167663/5000000000) pt226.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4898929541/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4893460483/5000000000) := sin_encl2 _ (10069/2048) (iadd (-4898929541/5000000000) (-4893460483/5000000000) (imul_py (-9792407731/10000000000) (-9792372317/10000000000) pt226.2 hd21.1 (by norm_num)) (imul_px (-5451351/10000000000) (5451351/10000000000) pt226.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (200066273/1000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1026670357/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4898929541/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4893460483/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (13009309/312500000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (432371419/10000000000) := imul_nn (13009309/312500000) (432371419/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1031566317/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2036462453/10000000000) := imul_px (-1031566317/5000000000) (-2036462453/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1324799083/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-17110159/80000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-478207421/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-472370833/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (862417/4194304) := rpow_mid 22 (by norm_num) rp154 rp155 h1 h2
  have hx22r : (354422018744409745553/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (708927495635482142337/16384000000000000000) := imul_nn (354422018744409745553/8192000000000000000) (708927495635482142337/16384000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2917815/524288) (2920521/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11403/2048) (1353/524288) (by norm_num) hx22
  have hc22r : (3765960799/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1891449317/2500000000) := cos_encl2 _ (11403/2048) (isub (3765960799/5000000000) (1891449317/2500000000) (imul_nn (471802929/625000000) (3774436001/5000000000) pt227.1 hd22.1 (by norm_num)) (imul_nx (-8462633/5000000000) (8462633/5000000000) pt227.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-657802739/1000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1307808733/2000000000) := sin_encl2 _ (11403/2048) (iadd (-657802739/1000000000) (-1307808733/2000000000) (imul_py (-409909153/625000000) (-6558524607/10000000000) pt227.2 hd22.1 (by norm_num)) (imul_px (-9740471/5000000000) (9740471/5000000000) pt227.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3765960799/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1891449317/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-657802739/1000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1307808733/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1530096211/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (311130151/2000000000) := imul_nn (1530096211/10000000000) (311130151/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1352549231/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-66419743/500000000) := imul_px (-1352549231/10000000000) (-66419743/500000000) hp22 hs22 (by norm_num)
  have hS22 : (-223900391/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-7288989/125000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2308964073/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1800765693/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3372085/16777216) := rpow_mid 23 (by norm_num) rp157 rp158 h1 h2
  have hx23r : (179759451146272014083/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (719122462929340349403/16384000000000000000) := imul_nn (179759451146272014083/4096000000000000000) (719122462929340349403/16384000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3243893/524288) (3246731/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (12677/2048) (1419/524288) (by norm_num) hx23
  have hc23r : (9954002877/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (497953969/500000000) := cos_encl2 _ (12677/2048) (isub (9954002877/10000000000) (497953969/500000000) (imul_nn (4978261447/5000000000) (9956559363/10000000000) pt228.1 hd23.1 (by norm_num)) (imul_nx (-2520017/10000000000) (2520017/10000000000) pt228.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-958036131/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-904137311/10000000000) := sin_encl2 _ (12677/2048) (iadd (-958036131/10000000000) (-904137311/10000000000) (imul_py (-931088427/10000000000) (-186217003/2000000000) pt228.2 hd23.1 (by norm_num)) (imul_px (-3368463/1250000000) (3368463/1250000000) pt228.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9954002877/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (497953969/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-958036131/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-904137311/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1976316699/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (500423643/2500000000) := imul_nn (1976316699/10000000000) (500423643/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-19255753/1000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-179511869/10000000000) := imul_px (-19255753/1000000000) (-179511869/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (107101843/1250000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (354643863/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2501521603/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-990138781/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (206215/1048576) := rpow_mid 24 (by norm_num) rp160 rp161 h1 h2
  have hx24r : (364398830241417481661/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (728883467936676793207/16384000000000000000) := imul_nn (364398830241417481661/8192000000000000000) (728883467936676793207/16384000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (523925/1048576) (529771/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (1029/2048) (2923/1048576) (by norm_num) hx24
  have hc24r : (1750127319/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1097189857/1250000000) := cos_encl2 _ (1029/2048) (isub (1750127319/2000000000) (1097189857/1250000000) (imul_nn (8764060699/10000000000) (273877961/312500000) pt229.1 hd24.1 (by norm_num)) (imul_px (-1678013/1250000000) (1678013/1250000000) pt229.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4791217017/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4840097137/10000000000) := sin_encl2 _ (1029/2048) (iadd (4791217017/10000000000) (4840097137/10000000000) (imul_nn (4815647721/10000000000) (4815666433/10000000000) pt229.2 hd24.1 (by norm_num)) (imul_px (-1526919/625000000) (1526919/625000000) pt229.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1750127319/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1097189857/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4791217017/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4840097137/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1699682741/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1726203967/10000000000) := imul_nn (1699682741/10000000000) (1726203967/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (930623593/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (475931469/5000000000) := imul_nn (930623593/10000000000) (475931469/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (511299497/2000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3144779419/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-157089801/1000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-32137957/312500000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (6311/32768) := rpow_mid 25 (by norm_num) rp163 rp164 h1 h2
  have hx25r : (46134940119388055027/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (738245951557902986551/16384000000000000000) := imul_nn (46134940119388055027/1024000000000000000) (738245951557902986551/16384000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (17553/16384) (17647/16384) hx25r (by norm_num)
  have hd25 := dtrig _ (275/256) (47/16384) (by norm_num) hx25
  have hc25r : (236947573/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1197353623/2500000000) := cos_encl2 _ (275/256) (isub (236947573/500000000) (1197353623/2500000000) (imul_nn (2382086587/5000000000) (2382096389/5000000000) pt230.1 hd25.1 (by norm_num)) (imul_px (-12610857/5000000000) (12610857/5000000000) pt230.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (2194619793/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (550365561/625000000) := sin_encl2 _ (275/256) (iadd (2194619793/2500000000) (550365561/625000000) (imul_nn (1758429197/2000000000) (8792182163/10000000000) pt230.2 hd25.1 (by norm_num)) (imul_px (-13666813/10000000000) (13666813/10000000000) pt230.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (236947573/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (1197353623/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (2194619793/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (550365561/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (180259913/2000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (5765151/62500000) := imul_nn (180259913/2000000000) (5765151/62500000) hp25 hc25 (by norm_num)
  have hi25 : (333915193/2000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (13567801/80000000) := imul_nn (333915193/2000000000) (13567801/80000000) hp25 hs25 (by norm_num)
  have hS25 : (69155941/200000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4067203579/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (19735591/2000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (667560501/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (791757/4194304) := rpow_mid 26 (by norm_num) rp166 rp167 h1 h2
  have hx26r : (373576607145972792957/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (747241182898895059969/16384000000000000000) := imul_nn (373576607145972792957/8192000000000000000) (747241182898895059969/16384000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1699019/1048576) (1704757/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (831/512) (2869/1048576) (by norm_num) hx26
  have hc26r : (-549591341/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-494942233/10000000000) := cos_encl2 _ (831/512) (isub (-549591341/10000000000) (-494942233/10000000000) (imul_py (-104453553/2000000000) (-522265809/10000000000) pt231.1 hd26.1 (by norm_num)) (imul_px (-3415447/1250000000) (3415447/1250000000) pt231.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9984886153/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (249694537/250000000) := sin_encl2 _ (831/512) (iadd (9984886153/10000000000) (249694537/250000000) (imul_nn (4993157563/5000000000) (9986352507/10000000000) pt231.2 hd26.1 (by norm_num)) (imul_nx (-1428973/10000000000) (1428973/10000000000) pt231.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-549591341/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-494942233/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9984886153/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (249694537/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-103746127/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-92248321/10000000000) := imul_px (-103746127/10000000000) (-92248321/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (1861003007/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (377077861/2000000000) := imul_nn (1861003007/10000000000) (377077861/2000000000) hp26 hs26 (by norm_num)
  have hS26 : (3354050923/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (1987477629/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (979840481/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1276474903/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3106451/16777216) := rpow_mid 27 (by norm_num) rp168 rp169 h1 h2
  have hx27r : (47237993861601751603/1024000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (755896889381433265921/16384000000000000000) := imul_nn (47237993861601751603/1024000000000000000) (755896889381433265921/16384000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2252919/1048576) (2258825/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (2203/1024) (2953/1048576) (by norm_num) hx27
  have hc27r : (-2754280581/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-546144411/1000000000) := cos_encl2 _ (2203/1024) (isub (-2754280581/5000000000) (-546144411/1000000000) (imul_py (-685626689/1250000000) (-68562397/125000000) pt232.1 hd27.1 (by norm_num)) (imul_px (-470953/200000000) (470953/200000000) pt232.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (2086504157/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8376943581/10000000000) := sin_encl2 _ (2203/1024) (iadd (2086504157/2500000000) (8376943581/10000000000) (imul_nn (334458541/400000000) (2090374171/2500000000) pt232.2 hd27.1 (by norm_num)) (imul_nx (-15446897/10000000000) (15446897/10000000000) pt232.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-2754280581/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-546144411/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (2086504157/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (8376943581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-254989793/2500000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-499148959/5000000000) := imul_px (-254989793/2500000000) (-499148959/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (762784609/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1551065729/10000000000) := imul_nn (762784609/5000000000) (1551065729/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (2334091751/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (148832867/500000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (174262509/500000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (820803107/2000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1504869/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3049175/16777216) := rpow_mid 28 (by norm_num) rp171 rp172 h1 h2
  have hx28r : (191036950670545298269/4096000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (95529721525547409537/2048000000000000000) := imul_nn (191036950670545298269/4096000000000000000) (95529721525547409537/2048000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (1393153/524288) (1396223/524288) hx28r (by norm_num)
  have hd28 := dtrig _ (681/256) (1535/524288) (by norm_num) hx28
  have hc28r : (-1775372847/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-884971191/1000000000) := cos_encl2 _ (681/256) (isub (-1775372847/2000000000) (-884971191/1000000000) (imul_py (-8863307067/10000000000) (-4431634539/5000000000) pt233.1 hd28.1 (by norm_num)) (imul_px (-847323/625000000) (847323/625000000) pt233.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (575569769/1250000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (465647763/1000000000) := sin_encl2 _ (681/256) (iadd (575569769/1250000000) (465647763/1000000000) (imul_nn (4630507967/10000000000) (926105563/2000000000) pt233.2 hd28.1 (by norm_num)) (imul_nx (-5189963/2000000000) (5189963/2000000000) pt233.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-1775372847/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-884971191/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (575569769/1250000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (465647763/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-806662813/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-793794221/5000000000) := imul_px (-806662813/5000000000) (-793794221/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (413015891/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (423145747/5000000000) := imul_nn (413015891/5000000000) (423145747/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (5766129/80000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (694534449/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (2155640981/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4950307029/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2955769/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1497455/8388608) := rpow_mid 29 (by norm_num) rp174 rp175 h1 h2
  have hx29r : (48262188395246328251/1024000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (6178287450494195751/131072000000000000) := imul_nn (48262188395246328251/1024000000000000000) (6178287450494195751/131072000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (412671/131072) (413441/131072) hx29r (by norm_num)
  have hd29 := dtrig _ (3227/1024) (385/131072) (by norm_num) hx29
  have hc29r : (-4999904701/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9999192053/10000000000) := cos_encl2 _ (3227/1024) (isub (-4999904701/5000000000) (-9999192053/10000000000) (imul_py (-9999522297/10000000000) (-4999739579/5000000000) pt234.1 hd29.1 (by norm_num)) (imul_nx (-57421/2000000000) (57421/2000000000) pt234.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (-127115549/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-34185797/5000000000) := sin_encl2 _ (3227/1024) (iadd (-127115549/10000000000) (-34185797/5000000000) (imul_py (-97743783/10000000000) (-38181/3906250) pt234.2 hd29.1 (by norm_num)) (imul_nx (-14685883/5000000000) (14685883/5000000000) pt234.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-4999904701/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9999192053/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (-127115549/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-34185797/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-446267861/2500000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-176163327/1000000000) := imul_px (-446267861/2500000000) (-176163327/1000000000) hp29 hc29 (by norm_num)
  have hi29 : (-22691467/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-602277/500000000) := imul_px (-22691467/10000000000) (-602277/500000000) hp29 hs29 (by norm_num)
  have hS29 : (-1064305319/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-93141093/2500000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (857718099/2000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (4938261489/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (1452275/8388608) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1471701/8388608) := rpow_mid 30 (by norm_num) rp205 rp206 h1 h2
  have hx30r : (389984692978655885149/8192000000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (780061218287040459893/16384000000000000000) := imul_nn (389984692978655885149/8192000000000000000) (780061218287040459893/16384000000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (3799077/1048576) (3805147/1048576) hx30r (by norm_num)
  have hd30 := dtrig _ (3713/1024) (3035/1048576) (by norm_num) hx30
  have hc30r : (-1772619649/2000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4418052423/5000000000) := cos_encl2 _ (3713/1024) (isub (-1772619649/2000000000) (-4418052423/5000000000) (imul_py (-8849620081/10000000000) (-884958301/1000000000) pt235.1 hd30.1 (by norm_num)) (imul_nx (-3369541/2500000000) (3369541/2500000000) pt235.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-2341123331/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-926199689/2000000000) := sin_encl2 _ (3713/1024) (iadd (-2341123331/5000000000) (-926199689/2000000000) (imul_py (-4656632307/10000000000) (-2910383/6250000) pt235.2 hd30.1 (by norm_num)) (imul_nx (-5122871/2000000000) (5122871/2000000000) pt235.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-1772619649/2000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-4418052423/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-2341123331/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-926199689/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-1554945773/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-47804617/312500000) := imul_px (-1554945773/10000000000) (-47804617/312500000) hp30 hc30 (by norm_num)
  have hi30 : (-821455371/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-400870041/5000000000) := imul_px (-821455371/10000000000) (-400870041/5000000000) hp30 hs30 (by norm_num)
  have hS30 : (-654812773/2500000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-475578029/2500000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (866783781/2500000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (4136521407/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2855855/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2894427/16777216) := rpow_mid 31 (by norm_num) rp237 rp238 h1 h2
  have hx31r : (393744406853362741539/8192000000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (24611922855052206961/512000000000000000) := imul_nn (393744406853362741539/8192000000000000000) (24611922855052206961/512000000000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (4280337/1048576) (4286447/1048576) hx31r (by norm_num)
  have hd31 := dtrig _ (4183/1024) (3055/1048576) (by norm_num) hx31
  have hc31r : (-1178846349/2000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5847035329/10000000000) := cos_encl2 _ (4183/1024) (isub (-1178846349/2000000000) (-5847035329/10000000000) (imul_py (-1467661499/2500000000) (-2935310539/5000000000) pt236.1 hd31.1 (by norm_num)) (imul_nx (-23585749/10000000000) (23585749/10000000000) pt236.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-8112504873/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8078262551/10000000000) := sin_encl2 _ (4183/1024) (iadd (-8112504873/10000000000) (-8078262551/10000000000) (imul_py (-2023850223/2500000000) (-2023841633/2500000000) pt236.2 hd31.1 (by norm_num)) (imul_nx (-17103981/10000000000) (17103981/10000000000) pt236.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-1178846349/2000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-5847035329/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-8112504873/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-8078262551/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-1016880483/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-19905907/200000000) := imul_px (-1016880483/10000000000) (-19905907/200000000) hp31 hc31 (by norm_num)
  have hi31 : (-174947479/1250000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1375099807/10000000000) := imul_px (-174947479/1250000000) (-1375099807/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-145445263/400000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-1448803733/5000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (516888823/2500000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (3451777/12500000) := SI_step 30 hI30 hi31 (by norm_num)
  have e1 := imul_nx (175441077/1250000000) (1775454871/10000000000) hM hS31 (by norm_num)
  have e2 := imul_nn (5787791927/2000000000) (19327675859/5000000000) hT hI31 (by norm_num)
  have e3 := icmul (-31523294973/10000000000) (-617083117/200000000) (((31:ℕ)):ℝ) (by positivity) hr31 (by norm_num)
  have hPR : (-590403361/5000000000) ≤ PRe 31 σ t ∧ PRe 31 σ t ≤ (9576650739/10000000000) := iadd (-590403361/5000000000) (9576650739/10000000000) (iadd (30342488251/10000000000) (40430806589/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5089984989/1000000000) (-633702411/156250000) hT hS31 (by norm_num)
  have f2 := imul_py (-1348350391/10000000000) (-500736047/5000000000) hM hI31 (by norm_num)
  have f3 := icmul (-5423371849/1250000000) (-42628094017/10000000000) (((31:ℕ)):ℝ) (by positivity) hi31 (by norm_num)
  have hPI : (-7270283779/10000000000) ≤ PIm 31 σ t ∧ PIm 31 σ t ≤ (4178370879/10000000000) := isub (-7270283779/10000000000) (4178370879/10000000000) (isub (-12474594449/2500000000) (-39208603913/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (131/256) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (3/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (96419237/2000000000) (248261837/5000000000) hM hr31 (by norm_num)
  have u2 := imul_px (-4897952803/2500000000) (-4811716277/2500000000) hT hi31 (by norm_num)
  have hY := iadd (-19109715027/10000000000) (-9375170717/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2846930199/2000000000) (-13930854507/10000000000) hT hr31 (by norm_num)
  have v2 := imul_nx (666063969/10000000000) (68338859/1000000000) hM hi31 (by norm_num)
  have hYI := isub (-2983607917/2000000000) (-3649229619/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-629425049/2500000000) (-495727539/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1962056301573/10000000000) (-1961555894761/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3280477523/10000000000) (546810627/1250000000) hT h2s (by norm_num)
  have g1 := imul_nx (97616373041/5000000000) (99758837981/5000000000) hw hr31 (by norm_num)
  have g2 := imul_px (-612244101/10000000000) (-563873/12500000) hwi hi31 (by norm_num)
  have hZ := iadd (194620501981/10000000000) (99533288781/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-111208211/2500000000) (-163252201/5000000000) hwi hr31 (by norm_num)
  have g4 := imul_nx (26973351323/1000000000) (137302721447/5000000000) hw hi31 (by norm_num)
  have hZI := isub (-137525137869/5000000000) (-8439375551/312500000) g3 g4 (by norm_num)
  have hPR2 : (8717537387/10000000000) ≤ PRe2 31 σ t ∧ PRe2 31 σ t ≤ (9833316731/5000000000) := PRe2_encl 31 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-711207003/10000000000) ≤ PIm2 31 σ t ∧ PIm2 31 σ t ≤ (10911422883/10000000000) := PIm2_encl 31 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8717537387/10000000000)^2 ≤ PRe2 31 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 31 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 31 σ t (131/256) (33/64) (229349/16384) (2894427/16777216) (8717537387/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp31.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (229349/16384) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (229349/16384) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp94 rp95 h1 h2
  have hx2r : (79486306357014650943/8192000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (79486306357014650943/8192000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3585849/1048576) (3587271/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (7005/2048) (711/1048576) (by norm_num) hx2
  have hc2r : (-9615681719/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9611947193/10000000000) := cos_encl2 _ (7005/2048) (isub (-9615681719/10000000000) (-9611947193/10000000000) (imul_py (-4806907781/5000000000) (-192276267/200000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1866157/10000000000) (1866157/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-275870887/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-27456707/100000000) := sin_encl2 _ (7005/2048) (iadd (-275870887/1000000000) (-27456707/100000000) (imul_py (-1376095051/5000000000) (-688047367/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-407423/625000000) (407423/625000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9615681719/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9611947193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-275870887/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-27456707/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1348861891/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-336172909/500000000) := imul_px (-1348861891/2000000000) (-336172909/500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1934921191/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1920568409/10000000000) := imul_px (-1934921191/10000000000) (-1920568409/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (651138109/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (163827091/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1934921191/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1920568409/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp97 rp98 h1 h2
  have hx3r : (125982814896764303561/8192000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (125982814896764303561/8192000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (737251/262144) (737821/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2881/1024) (285/262144) (by norm_num) hx3
  have hc3r : (-9470014897/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9463002147/10000000000) := cos_encl2 _ (2881/1024) (isub (-9470014897/10000000000) (-9463002147/10000000000) (imul_py (-236662783/250000000) (-2366626431/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3503577/10000000000) (3503577/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1606154089/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1616446927/5000000000) := sin_encl2 _ (2881/1024) (iadd (1606154089/5000000000) (1616446927/5000000000) (imul_nn (3222600063/10000000000) (3222601969/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-2058377/2000000000) (2058377/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9470014897/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9463002147/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1606154089/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1616446927/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1349394413/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-268524049/500000000) := imul_px (-1349394413/2500000000) (-268524049/500000000) hp3 hc3 (by norm_num)
  have hi3 : (1823062037/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (368527311/2000000000) := imul_nn (1823062037/10000000000) (368527311/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2141887107/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-52348479/250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-55929577/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-38965927/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp100 rp101 h1 h2
  have hx4r : (158972612714135949171/8192000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (158972612714135949171/8192000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (145825/262144) (146527/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (571/1024) (351/262144) (by norm_num) hx4
  have hc4r : (264940353/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (849226953/1000000000) := cos_encl2 _ (571/1024) (isub (264940353/312500000) (849226953/1000000000) (imul_nn (8485176609/10000000000) (8485184217/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-7085313/10000000000) (7085313/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5280292361/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (530301973/1000000000) := sin_encl2 _ (571/1024) (iadd (5280292361/10000000000) (530301973/1000000000) (imul_nn (5291653673/10000000000) (2645829209/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-355041/312500000) (355041/312500000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (264940353/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (849226953/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5280292361/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (530301973/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4148210413/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4177712059/10000000000) := imul_nn (4148210413/10000000000) (4177712059/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2583572527/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2608783129/10000000000) := imul_nn (2583572527/10000000000) (2608783129/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1003161653/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2083772899/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2471713373/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (101234051/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp103 rp104 h1 h2
  have hx5r : (369122975778634418283/16384000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (369122975778634418283/16384000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (482309/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7539/2048) (187/131072) (by norm_num) hx5
  have hc5r : (-8586679547/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2143002817/2500000000) := cos_encl2 _ (7539/2048) (isub (-8586679547/10000000000) (-2143002817/2500000000) (imul_py (-4289674887/5000000000) (-8579341041/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-7329773/10000000000) (7329773/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2574911487/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2562668741/5000000000) := sin_encl2 _ (7539/2048) (iadd (-2574911487/5000000000) (-2562668741/5000000000) (imul_py (-5137582843/10000000000) (-5137577613/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-12240131/10000000000) (12240131/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8586679547/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2143002817/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2574911487/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2562668741/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1884166901/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3738317521/10000000000) := imul_px (-1884166901/5000000000) (-3738317521/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-565010371/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-558799397/2500000000) := imul_px (-565010371/2500000000) (-558799397/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-13765707/78125000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-827272311/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (211671889/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (295653687/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp106 rp107 h1 h2
  have hx6r : (410938242507770974229/16384000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (410938242507770974229/16384000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1633607/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (6383/1024) (441/262144) (by norm_num) hx6
  have hc6r : (4993378777/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497111527/2500000000) := cos_encl2 _ (6383/1024) (isub (4993378777/5000000000) (2497111527/2500000000) (imul_nn (2496898691/2500000000) (4993804449/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-83721/1000000000) (83721/1000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-128616253/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240430183/5000000000) := sin_encl2 _ (6383/1024) (iadd (-128616253/2500000000) (-240430183/5000000000) (imul_py (-248831521/5000000000) (-3887987/78125000) pt12.2 hd6.1 (by norm_num)) (imul_px (-1680197/1000000000) (1680197/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4993378777/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2497111527/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-128616253/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-240430183/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (991128877/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3993038449/10000000000) := imul_nn (991128877/2500000000) (3993038449/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-102832741/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-190890623/10000000000) := imul_px (-102832741/5000000000) (-190890623/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (550626253/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2338493827/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (6006407/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (13095383/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp109 rp110 h1 h2
  have hx7r : (446292546775472769271/16384000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (446292546775472769271/16384000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1104565/524288) (1106251/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2159/1024) (843/524288) (by norm_num) hx7
  have hc7r : (-5134589089/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-638370099/1250000000) := cos_encl2 _ (2159/1024) (isub (-5134589089/10000000000) (-638370099/1250000000) (imul_py (-5120778251/10000000000) (-512077163/1000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-6905419/5000000000) (6905419/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8581145777/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (859762423/1000000000) := sin_encl2 _ (2159/1024) (iadd (8581145777/10000000000) (859762423/1000000000) (imul_nn (8589379451/10000000000) (2147347639/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-4116837/5000000000) (4116837/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5134589089/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-638370099/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8581145777/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (859762423/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-59279341/312500000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-468110839/2500000000) := imul_px (-59279341/312500000) (-468110839/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (3146237077/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3176333621/10000000000) := imul_nn (3146237077/10000000000) (3176333621/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3055661/100000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (466050471/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (788060871/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (656219337/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp112 rp113 h1 h2
  have hx8r : (476917838142514265449/16384000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (476917838142514265449/16384000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (260547/65536) (260797/65536) hx8r (by norm_num)
  have hd8 := dtrig _ (4073/1024) (125/65536) (by norm_num) hx8
  have hc8r : (-1343781869/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-669059471/1000000000) := cos_encl2 _ (4073/1024) (isub (-1343781869/2000000000) (-669059471/1000000000) (imul_py (-3352379063/5000000000) (-6704745929/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-14151219/10000000000) (14151219/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3716051097/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7406512073/10000000000) := sin_encl2 _ (4073/1024) (iadd (-3716051097/5000000000) (-7406512073/10000000000) (imul_py (-3709656941/5000000000) (-1483860077/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-1598539/1250000000) (1598539/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1343781869/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-669059471/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3716051097/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7406512073/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1159153327/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2289859159/10000000000) := imul_px (-1159153327/5000000000) (-2289859159/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2564388219/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-253488221/1000000000) := imul_px (-2564388219/10000000000) (-253488221/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1006370277/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-113988043/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (117571053/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29848579/400000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp115 rp116 h1 h2
  have hx9r : (125982814896817512529/4096000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (125982814896817512529/4096000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2948869/524288) (2950907/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11523/2048) (1019/524288) (by norm_num) hx9
  have hc9r : (3954053089/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7931853237/10000000000) := cos_encl2 _ (11523/2048) (isub (3954053089/5000000000) (7931853237/10000000000) (imul_nn (7919972227/10000000000) (1979996797/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-11866049/10000000000) (11866049/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3060310353/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6089822783/10000000000) := sin_encl2 _ (11523/2048) (iadd (-3060310353/5000000000) (-6089822783/10000000000) (imul_py (-6105227511/10000000000) (-3052607989/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-3078639/2000000000) (3078639/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3954053089/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7931853237/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3060310353/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6089822783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (101882831/400000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2576743077/10000000000) := imul_nn (101882831/400000000) (2576743077/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-397669159/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-490357909/2500000000) := imul_px (-397669159/2000000000) (-490357909/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (534330221/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (752934389/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-140049053/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1215217161/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp118 rp119 h1 h2
  have hx10r : (52809558849287678539/1638400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (52809558849287678539/1638400000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (856107/1048576) (860117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (419/512) (2005/1048576) (by norm_num) hx10
  have hc10r : (6820226809/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (856019649/1250000000) := cos_encl2 _ (419/512) (isub (6820226809/10000000000) (856019649/1250000000) (imul_nn (6834185753/10000000000) (854274781/1250000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-436217/312500000) (436217/312500000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7287174637/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3656661779/5000000000) := sin_encl2 _ (419/512) (iadd (7287174637/10000000000) (3656661779/5000000000) (imul_nn (912530303/1250000000) (7300255771/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-13067787/10000000000) (13067787/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6820226809/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (856019649/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7287174637/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3656661779/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (104026409/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2107925201/10000000000) := imul_nn (104026409/500000000) (2107925201/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1111485923/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2251107649/10000000000) := imul_nn (1111485923/5000000000) (2251107649/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2614858401/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (286085959/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (205620329/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (129486311/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp121 rp122 h1 h2
  have hx11r : (274977441460409345233/8192000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (274977441460409345233/8192000000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1127561/524288) (1129847/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4409/2048) (1143/524288) (by norm_num) hx11
  have hc11r : (-1378866817/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1095806297/2000000000) := cos_encl2 _ (4409/2048) (isub (-1378866817/2500000000) (-1095806297/2000000000) (imul_py (-5497255909/10000000000) (-1374310711/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-18211359/10000000000) (18211359/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (834144861/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8365437593/10000000000) := sin_encl2 _ (4409/2048) (iadd (834144861/1000000000) (8365437593/10000000000) (imul_nn (334137327/400000000) (2088363257/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-2396913/2000000000) (2396913/2000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1378866817/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1095806297/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (834144861/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8365437593/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1616897079/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-795619621/5000000000) := imul_px (-1616897079/10000000000) (-795619621/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2422552307/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2452385437/10000000000) := imul_nn (2422552307/10000000000) (2452385437/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (498980661/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (317405087/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3245033623/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (139531037/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp124 rp125 h1 h2
  have hx12r : (569910855222013111987/16384000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (569910855222013111987/16384000000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3532063/1048576) (3536609/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6903/2048) (2273/1048576) (by norm_num) hx12
  have hc12r : (-24359577/25000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9733965847/10000000000) := cos_encl2 _ (6903/2048) (isub (-24359577/25000000) (-9733965847/10000000000) (imul_py (-1947781953/2000000000) (-4869443441/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-984207/2000000000) (984207/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-572818323/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2249045853/10000000000) := sin_encl2 _ (6903/2048) (iadd (-572818323/2500000000) (-2249045853/10000000000) (imul_py (-7094257/31250000) (-454031381/2000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-5277763/2500000000) (5277763/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-24359577/25000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9733965847/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-572818323/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2249045853/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2732075277/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-337867743/1250000000) := imul_px (-2732075277/10000000000) (-337867743/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (-642450721/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-312259179/5000000000) := imul_px (-642450721/10000000000) (-312259179/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-346822791/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-358330399/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1301291451/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2863757567/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp127 rp128 h1 h2
  have hx13r : (588268570184230920051/16384000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (588268570184230920051/16384000000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4707111/1048576) (4711641/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4599/1024) (2265/1048576) (by norm_num) hx13
  have hc13r : (-34607277/156250000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1086355781/5000000000) := cos_encl2 _ (4599/1024) (isub (-34607277/156250000) (-1086355781/5000000000) (imul_py (-438758241/2000000000) (-438757217/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-21074523/10000000000) (21074523/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-610070977/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9751635373/10000000000) := sin_encl2 _ (4599/1024) (iadd (-610070977/625000000) (-9751635373/10000000000) (imul_py (-2439099221/2500000000) (-9756374121/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-1184687/2500000000) (1184687/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-34607277/156250000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1086355781/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-610070977/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9751635373/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-23844153/400000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-578928293/10000000000) := imul_px (-23844153/400000000) (-578928293/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-656772351/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-162397811/625000000) := imul_px (-656772351/2500000000) (-162397811/625000000) hp13 hs13 (by norm_num)
  have hS13 : (-116510889/500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2012249889/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-12253251/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (265392591/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp130 rp131 h1 h2
  have hx14r : (7565814493621433471/204800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (7565814493621433471/204800000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5794979/1048576) (5799773/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11323/2048) (2397/1048576) (by norm_num) hx14
  have hc14r : (7271311261/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3651320179/5000000000) := cos_encl2 _ (11323/2048) (isub (7271311261/10000000000) (3651320179/5000000000) (imul_nn (7286966289/10000000000) (728698533/1000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-3913757/2500000000) (3913757/2500000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1716250969/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1366334101/2000000000) := sin_encl2 _ (11323/2048) (iadd (-1716250969/2500000000) (-1366334101/2000000000) (imul_py (-3424173069/5000000000) (-6848328243/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-8328869/5000000000) (8328869/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7271311261/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3651320179/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1716250969/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1366334101/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1864834371/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (75691117/400000000) := imul_nn (1864834371/10000000000) (75691117/400000000) hp14 hc14 (by norm_num)
  have hi14 : (-111179781/625000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-876041027/5000000000) := imul_px (-111179781/625000000) (-876041027/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-465383409/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-29992991/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-901691499/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1486689463/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp133 rp134 h1 h2
  have hx15r : (621088605572375402579/16384000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (621088605572375402579/16384000000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (109641/524288) (112055/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (433/2048) (1207/524288) (by norm_num) hx15
  have hc15r : (2443117479/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (391286329/400000000) := cos_encl2 _ (433/2048) (isub (2443117479/2500000000) (391286329/400000000) (imul_nn (1955460223/2000000000) (4888663513/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-4831199/10000000000) (4831199/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1038013413/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (84842021/400000000) := sin_encl2 _ (433/2048) (iadd (1038013413/5000000000) (84842021/400000000) (imul_nn (1049267947/5000000000) (2098541457/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-5627267/2500000000) (5627267/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2443117479/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (391286329/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1038013413/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (84842021/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2418700307/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (611711987/2500000000) := imul_nn (2418700307/10000000000) (611711987/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (256909807/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (66318291/1250000000) := imul_nn (256909807/5000000000) (66318291/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (976658449/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (145429749/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-161195423/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-191228627/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp136 rp137 h1 h2
  have hx16r : (317945225428378086929/8192000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (317945225428378086929/8192000000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1166387/1048576) (1171405/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2283/2048) (2509/1048576) (by norm_num) hx16
  have hc16r : (4382559683/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2212768401/5000000000) := cos_encl2 _ (2283/2048) (isub (4382559683/10000000000) (2212768401/5000000000) (imul_nn (2202020969/5000000000) (4404054547/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-4296451/2000000000) (4296451/2000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8967426363/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2247131959/2500000000) := sin_encl2 _ (2283/2048) (iadd (8967426363/10000000000) (2247131959/2500000000) (imul_nn (1122245531/1250000000) (8977989951/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-2107577/2000000000) (2107577/2000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4382559683/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2212768401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8967426363/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2247131959/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1049187789/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (535507327/5000000000) := imul_nn (1049187789/10000000000) (535507327/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (536702003/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2175294311/10000000000) := imul_nn (536702003/2500000000) (2175294311/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (3002504687/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1698945319/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (214311157/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (152393897/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp139 rp140 h1 h2
  have hx17r : (162448661811433373831/4096000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (19832493408399777/500000000000000) := imul_nn (162448661811433373831/4096000000000000000) (19832493408399777/500000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1028063/524288) (1030689/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (4021/2048) (1313/524288) (by norm_num) hx17
  have hc17r : (-48111203/125000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3802607677/10000000000) := cos_encl2 _ (4021/2048) (isub (-48111203/125000000) (-3802607677/10000000000) (imul_py (-1912878979/5000000000) (-3825745959/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-11569141/5000000000) (11569141/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (922963109/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9248822131/10000000000) := sin_encl2 _ (4021/2048) (iadd (922963109/1000000000) (9248822131/10000000000) (imul_nn (9239212123/10000000000) (4619620549/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-9581033/10000000000) (9581033/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-48111203/125000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3802607677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (922963109/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9248822131/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-225752569/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-882329841/10000000000) := imul_px (-225752569/2500000000) (-882329841/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (8365537/39062500) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (216991597/1000000000) := imul_nn (8365537/39062500) (216991597/1000000000) hp17 hs17 (by norm_num)
  have hS17 : (2099494411/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2515560797/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (29988221/100000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1694533573/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3822731/16777216) := rpow_mid 18 (by norm_num) rp142 rp143 h1 h2
  have hx18r : (82862984037688966147/2048000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1011630115263971/25000000000000) := imul_nn (82862984037688966147/2048000000000000000) (1011630115263971/25000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2895373/1048576) (2900467/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1415/512) (2547/1048576) (by norm_num) hx18
  have hc18r : (-1162912663/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4642674173/5000000000) := cos_encl2 _ (1415/512) (isub (-1162912663/1250000000) (-4642674173/5000000000) (imul_py (-1858867707/2000000000) (-1858862223/2000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-8962769/10000000000) (8962769/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1833650391/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (148498549/400000000) := sin_encl2 _ (1415/512) (iadd (1833650391/5000000000) (148498549/400000000) (imul_nn (368987681/1000000000) (3689887697/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-5644007/2500000000) (5644007/2500000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1162912663/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4642674173/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1833650391/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (148498549/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1059890339/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-26149179/125000000) := imul_px (-1059890339/5000000000) (-26149179/125000000) hp18 hc18 (by norm_num)
  have hi18 : (826221277/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (211473557/2500000000) := imul_nn (826221277/10000000000) (211473557/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (-20286267/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (423626477/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3825043377/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2117480687/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (232401/1048576) := rpow_mid 19 (by norm_num) rp145 rp146 h1 h2
  have hx19r : (675304135432628030151/16384000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2576384106771419/62500000000000) := imul_nn (675304135432628030151/16384000000000000000) (2576384106771419/62500000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3688863/1048576) (3694177/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (3605/1024) (2657/1048576) (by norm_num) hx19
  have hc19r : (-9300038057/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9281261693/10000000000) := cos_encl2 _ (3605/1024) (isub (-9300038057/10000000000) (-9281261693/10000000000) (imul_py (-9290664789/10000000000) (-9290634961/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-2343317/2500000000) (2343317/2500000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-232666857/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3675574367/10000000000) := sin_encl2 _ (3605/1024) (iadd (-232666857/625000000) (-3675574367/10000000000) (imul_py (-1849563989/5000000000) (-3699116101/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-11770867/5000000000) (11770867/5000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9300038057/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9281261693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-232666857/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3675574367/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1030606339/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1016762211/5000000000) := imul_px (-1030606339/5000000000) (-1016762211/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-825073399/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-402659169/5000000000) := imul_px (-825073399/10000000000) (-402659169/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-416299789/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-321979589/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1499984989/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (857410759/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1811043/8388608) := rpow_mid 20 (by norm_num) rp148 rp149 h1 h2
  have hx20r : (687068201207118235101/16384000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (20970125914884209/500000000000000) := imul_nn (687068201207118235101/16384000000000000000) (20970125914884209/500000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (555247/131072) (555921/131072) hx20r (by norm_num)
  have hd20 := dtrig _ (8681/2048) (337/131072) (by norm_num) hx20
  have hc20r : (-91679677/200000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4538207033/10000000000) := cos_encl2 _ (8681/2048) (isub (-91679677/200000000) (-4538207033/10000000000) (imul_py (-228055149/500000000) (-4561087903/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-2288087/1000000000) (2288087/1000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-891095961/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4443738017/5000000000) := sin_encl2 _ (8681/2048) (iadd (-891095961/1000000000) (-4443738017/5000000000) (imul_py (-889923253/1000000000) (-4449601557/5000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-293177/250000000) (293177/250000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-91679677/200000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4538207033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-891095961/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4443738017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-989650711/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-968367931/10000000000) := imul_px (-989650711/10000000000) (-968367931/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-384763027/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-379284009/2000000000) := imul_px (-384763027/2000000000) (-379284009/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-383893707/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-644566469/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1076154843/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1533222991/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1766387/8388608) := rpow_mid 21 (by norm_num) rp151 rp152 h1 h2
  have hx21r : (698258176569213294869/16384000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (133197856650439/3125000000000) := imul_nn (698258176569213294869/16384000000000000000) (133197856650439/3125000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5158135/1048576) (5163785/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (315/64) (2825/1048576) (by norm_num) hx21
  have hc21r : (2053211981/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (131620259/625000000) := cos_encl2 _ (315/64) (isub (2053211981/10000000000) (131620259/625000000) (imul_nn (4061649/19531250) (2079571837/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-26352307/10000000000) (26352307/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-611686371/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4887870581/5000000000) := sin_encl2 _ (315/64) (iadd (-611686371/625000000) (-4887870581/5000000000) (imul_py (-9781379299/10000000000) (-9781343799/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-5602637/10000000000) (5602637/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (2053211981/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (131620259/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-611686371/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4887870581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (26702021/625000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (443443899/10000000000) := imul_nn (26702021/625000000) (443443899/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-515210559/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2034136159/10000000000) := imul_px (-515210559/2500000000) (-2034136159/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-66097933/250000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2134821977/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-984687393/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-31307073/625000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (862417/4194304) := rpow_mid 22 (by norm_num) rp154 rp155 h1 h2
  have hx22r : (708927495635060140177/16384000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (21637297173514491/500000000000000) := imul_nn (708927495635060140177/16384000000000000000) (21637297173514491/500000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2920293/524288) (2923163/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11413/2048) (1435/524288) (by norm_num) hx22
  have hc22r : (3781463851/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7598655977/10000000000) := cos_encl2 _ (11413/2048) (isub (3781463851/5000000000) (7598655977/10000000000) (imul_nn (7580777641/10000000000) (3790403019/5000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-17849939/10000000000) (17849939/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3271178847/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1625208811/2500000000) := sin_encl2 _ (11413/2048) (iadd (-3271178847/5000000000) (-1625208811/2500000000) (imul_py (-1630402171/2500000000) (-3260792127/5000000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-2074901/1000000000) (2074901/1000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3781463851/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7598655977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3271178847/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1625208811/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (307279009/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1562407039/10000000000) := imul_nn (307279009/2000000000) (1562407039/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-672607481/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-165079111/1250000000) := imul_px (-672607481/5000000000) (-165079111/1250000000) hp22 hs22 (by norm_num)
  have hS22 : (-44300891/400000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-286207469/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-465980471/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-227693257/1250000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3372085/16777216) := rpow_mid 23 (by norm_num) rp157 rp158 h1 h2
  have hx23r : (359561231464459058947/8192000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (21948459511510329/500000000000000) := imul_nn (359561231464459058947/8192000000000000000) (21948459511510329/500000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6493449/1048576) (6499063/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (793/128) (2807/1048576) (by norm_num) hx23
  have hc23r : (4979515847/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (311367687/312500000) := cos_encl2 _ (793/128) (isub (4979515847/5000000000) (311367687/312500000) (imul_nn (77823289/78125000) (4980708343/5000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-1174649/5000000000) (1174649/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-113032999/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-425464071/5000000000) := sin_encl2 _ (793/128) (iadd (-113032999/1250000000) (-425464071/5000000000) (imul_py (-21939941/250000000) (-438797247/5000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-1666647/625000000) (1666647/625000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4979515847/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (311367687/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-113032999/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-425464071/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (395463029/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1001318271/5000000000) := imul_nn (395463029/2000000000) (1001318271/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-45437441/2500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-168947459/10000000000) := imul_px (-45437441/2500000000) (-168947459/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (86979287/1000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (357555401/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2511652119/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-398098703/2000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (206215/1048576) := rpow_mid 24 (by norm_num) rp160 rp161 h1 h2
  have hx24r : (728883467936254332349/16384000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (22246376812441901/500000000000000) := imul_nn (728883467936254332349/16384000000000000000) (22246376812441901/500000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (529697/1048576) (535263/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (65/128) (2783/1048576) (by norm_num) hx24
  have hc24r : (4362583197/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4375504479/5000000000) := cos_encl2 _ (65/128) (isub (4362583197/5000000000) (4375504479/5000000000) (imul_nn (8738072287/10000000000) (1747620613/2000000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-12905893/10000000000) (12905893/10000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4839460803/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (977172221/2000000000) := sin_encl2 _ (65/128) (iadd (4839460803/10000000000) (977172221/2000000000) (imul_nn (486265239/1000000000) (2431334759/5000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-23191587/10000000000) (23191587/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4362583197/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4375504479/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4839460803/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (977172221/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (211841941/1250000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1720990479/10000000000) := imul_nn (211841941/1250000000) (1720990479/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (939994241/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (960862969/10000000000) := imul_nn (939994241/10000000000) (960862969/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (1282264199/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3151212083/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-785828939/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-514815273/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (6311/32768) := rpow_mid 25 (by norm_num) rp163 rp164 h1 h2
  have hx25r : (92280743944685037043/2048000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (22532130774083693/500000000000000) := imul_nn (92280743944685037043/2048000000000000000) (22532130774083693/500000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (282127/262144) (283633/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (1105/1024) (753/262144) (by norm_num) hx25
  have hc25r : (2347932163/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4746527353/10000000000) := cos_encl2 _ (1105/1024) (isub (2347932163/5000000000) (4746527353/10000000000) (imul_nn (47211861/100000000) (4721205579/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-12660887/5000000000) (12660887/5000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8801742043/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2207225357/2500000000) := sin_encl2 _ (1105/1024) (iadd (8801742043/10000000000) (2207225357/2500000000) (imul_nn (8815303551/10000000000) (110191749/125000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-3390377/2500000000) (3390377/2500000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (2347932163/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (4746527353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8801742043/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (2207225357/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (893104837/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (3656657/40000000) := imul_nn (893104837/10000000000) (3656657/40000000) hp25 hc25 (by norm_num)
  have hi25 : (1674000323/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (340082989/2000000000) := imul_nn (1674000323/10000000000) (340082989/2000000000) hp25 hs25 (by norm_num)
  have hS25 : (691526647/2000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4065376333/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (20468489/2000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (670784399/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (791757/4194304) := rpow_mid 26 (by norm_num) rp166 rp167 h1 h2
  have hx26r : (747241182898472140413/16384000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (22806675766156667/500000000000000) := imul_nn (747241182898472140413/16384000000000000000) (22806675766156667/500000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1704649/1048576) (1710391/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3335/2048) (2871/1048576) (by norm_num) hx26
  have hc26r : (-603232157/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548560901/10000000000) := cos_encl2 _ (3335/2048) (isub (-603232157/10000000000) (-548560901/10000000000) (imul_py (-575897609/10000000000) (-575895449/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-6833637/2500000000) (6833637/2500000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (1996357819/2000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9984980133/10000000000) := sin_encl2 _ (3335/2048) (iadd (1996357819/2000000000) (9984980133/10000000000) (imul_nn (9983365903/10000000000) (399336133/400000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-197101/1250000000) (197101/1250000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-603232157/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-548560901/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (1996357819/2000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9984980133/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-113871881/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-163587/16000000) := imul_px (-113871881/10000000000) (-163587/16000000) hp26 hc26 (by norm_num)
  have hi26 : (1860425771/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (117803781/625000000) := imul_nn (1860425771/10000000000) (117803781/625000000) hp26 hs26 (by norm_num)
  have hS26 : (1671880677/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (1981567229/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (245346027/1250000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (511128979/2000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3106451/16777216) := rpow_mid 27 (by norm_num) rp168 rp169 h1 h2
  have hx27r : (94487111172626264627/2048000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (23070858062036603/500000000000000) := imul_nn (94487111172626264627/2048000000000000000) (23070858062036603/500000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (1129307/524288) (1132197/524288) hx27r (by norm_num)
  have hd27 := dtrig _ (4417/2048) (1445/524288) (by norm_num) hx27
  have hc27r : (-5552808311/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5506859807/10000000000) := cos_encl2 _ (4417/2048) (isub (-5552808311/10000000000) (-5506859807/10000000000) (imul_py (-5529844561/10000000000) (-5529823557/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_px (-18371/8000000) (18371/8000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8316643139/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2086789151/2500000000) := sin_encl2 _ (4417/2048) (iadd (8316643139/10000000000) (2086789151/2500000000) (imul_nn (520742753/625000000) (1666383139/2000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-15240909/10000000000) (15240909/10000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-5552808311/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-5506859807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8316643139/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (2086789151/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-514075963/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1006599457/10000000000) := imul_px (-514075963/5000000000) (-1006599457/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (304040007/2000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (309110081/2000000000) := imul_nn (304040007/2000000000) (309110081/2000000000) hp27 hs27 (by norm_num)
  have hS27 : (578902357/2500000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (2956535001/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3482968251/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (41011953/100000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1504869/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3049175/16777216) := rpow_mid 28 (by norm_num) rp171 rp172 h1 h2
  have hx28r : (382118886101977949021/8192000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2915678946404091/62500000000000) := imul_nn (382118886101977949021/8192000000000000000) (2915678946404091/62500000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (2792431/1048576) (2798609/1048576) hx28r (by norm_num)
  have hd28 := dtrig _ (1365/512) (3089/1048576) (by norm_num) hx28
  have hc28r : (-8903774611/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8876760337/10000000000) := cos_encl2 _ (1365/512) (isub (-8903774611/10000000000) (-8876760337/10000000000) (imul_py (-8890286763/10000000000) (-1778049637/2000000000) pt78.1 hd28.1 (by norm_num)) (imul_px (-1685981/1250000000) (1685981/1250000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (227615271/500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (115117627/250000000) := sin_encl2 _ (1365/512) (iadd (227615271/500000000) (115117627/250000000) (imul_nn (1144623829/2500000000) (286157199/625000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-3273737/1250000000) (3273737/1250000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-8903774611/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-8876760337/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (227615271/500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (115117627/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-404554113/2500000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-796220389/5000000000) := imul_px (-404554113/2500000000) (-796220389/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (816657937/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (209220523/2500000000) := imul_nn (816657937/10000000000) (209220523/2500000000) hp28 hs28 (by norm_num)
  have hS28 : (43587061/625000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (1364094223/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (1074906547/2500000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (308629837/625000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2955769/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1497455/8388608) := rpow_mid 29 (by norm_num) rp174 rp175 h1 h2
  have hx29r : (96535741413918857659/2048000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (188568566479293/4000000000000) := imul_nn (96535741413918857659/2048000000000000000) (188568566479293/4000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (3307513/1048576) (3313671/1048576) hx29r (by norm_num)
  have hd29 := dtrig _ (3233/1024) (3079/1048576) (by norm_num) hx29
  have hc29r : (-499961849/500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9998275773/10000000000) := cos_encl2 _ (3233/1024) (isub (-499961849/500000000) (-9998275773/10000000000) (imul_py (-999877793/1000000000) (-9998734823/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-9181/200000000) (9181/200000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (-37138553/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-63486001/5000000000) := sin_encl2 _ (3233/1024) (iadd (-37138553/2000000000) (-63486001/5000000000) (imul_py (-156332721/10000000000) (-78166023/5000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-7340011/2500000000) (7340011/2500000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-499961849/500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9998275773/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (-37138553/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-63486001/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-89248463/500000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-880735921/5000000000) := imul_px (-89248463/500000000) (-880735921/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (-33148117/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-22369617/10000000000) := imul_px (-33148117/10000000000) (-22369617/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-271894071/2500000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-397377619/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (4266478071/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (196628311/400000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (1452275/8388608) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1471701/8388608) := rpow_mid 30 (by norm_num) rp205 rp206 h1 h2
  have hx30r : (780061218286616622941/16384000000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (23808381671641399/500000000000000) := imul_nn (780061218286616622941/16384000000000000000) (23808381671641399/500000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (3805131/1048576) (3811381/1048576) hx30r (by norm_num)
  have hd30 := dtrig _ (3719/1024) (3125/1048576) (by norm_num) hx30
  have hc30r : (-883621551/1000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404056023/5000000000) := cos_encl2 _ (3719/1024) (isub (-883621551/1000000000) (-4404056023/5000000000) (imul_py (-1102772921/1250000000) (-2205536047/2500000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-7016071/5000000000) (7016071/5000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-4734697473/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18728369/40000000) := sin_encl2 _ (3719/1024) (iadd (-4734697473/10000000000) (-18728369/40000000) (imul_py (-4708405317/10000000000) (-2354192203/5000000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-6573039/2500000000) (6573039/2500000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-883621551/1000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-4404056023/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-4734697473/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-18728369/40000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-310045891/2000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1524901499/10000000000) := imul_px (-310045891/2000000000) (-1524901499/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-207664341/2500000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-10132321/125000000) := imul_px (-207664341/2500000000) (-10132321/125000000) hp30 hs30 (by norm_num)
  have hS30 : (-2637805739/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-961139559/5000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (3435820707/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (821024419/2000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2855855/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2894427/16777216) := rpow_mid 31 (by norm_num) rp237 rp238 h1 h2
  have hx31r : (787581531361246556451/16384000000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (751184700981323/15625000000000) := imul_nn (787581531361246556451/16384000000000000000) (751184700981323/15625000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (4286431/1048576) (4292641/1048576) hx31r (by norm_num)
  have hd31 := dtrig _ (4189/1024) (3105/1048576) (by norm_num) hx31
  have hc31r : (-1461796179/2500000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5799012757/10000000000) := cos_encl2 _ (4189/1024) (isub (-1461796179/2500000000) (-5799012757/10000000000) (imul_py (-2911555751/5000000000) (-5823085971/10000000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-12036607/5000000000) (12036607/5000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-8146903203/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8112381243/10000000000) := sin_encl2 _ (4189/1024) (iadd (-8146903203/10000000000) (-8112381243/10000000000) (imul_py (-1625932009/2000000000) (-8129624401/10000000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-8621579/5000000000) (8621579/5000000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-1461796179/2500000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-5799012757/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-8146903203/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-8112381243/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-1008763869/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-987120841/10000000000) := imul_px (-1008763869/10000000000) (-987120841/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-351378569/2500000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1380907567/10000000000) := imul_px (-351378569/2500000000) (-1380907567/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-455821201/1250000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-2909399959/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (2030306431/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (10641463/39062500) := SI_step 30 hI30 hi31 (by norm_num)
  have e1 := imul_nx (281848121/2000000000) (1780551567/10000000000) hM hS31 (by norm_num)
  have e2 := imul_nn (444077253/156250000) (74490241/19531250) hT hI31 (by norm_num)
  have e3 := icmul (-31271679939/10000000000) (-30600746071/10000000000) (((31:ℕ)):ℝ) (by positivity) hr31 (by norm_num)
  have hPR : (-720747571/5000000000) ≤ PRe 31 σ t ∧ PRe 31 σ t ≤ (1164851111/1250000000) := iadd (-720747571/5000000000) (1164851111/1250000000) (iadd (29830184797/10000000000) (39919554959/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3190748407/625000000) (-20363402441/5000000000) hT hS31 (by norm_num)
  have f2 := imul_py (-10641463/80000000) (-983429677/10000000000) hM hI31 (by norm_num)
  have f3 := icmul (-10892735639/2500000000) (-42808134577/10000000000) (((31:ℕ)):ℝ) (by positivity) hi31 (by norm_num)
  have hPI : (-3630205129/5000000000) ≤ PIm 31 σ t ∧ PIm 31 σ t ≤ (4174320549/10000000000) := isub (-3630205129/5000000000) (4174320549/10000000000) (isub (-10013708967/2000000000) (-39396622007/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (131/256) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (3/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (478136657/10000000000) (492560483/10000000000) hM hr31 (by norm_num)
  have u2 := imul_px (-2459649983/1250000000) (-302037973/156250000) hT hi31 (by norm_num)
  have hY := iadd (-19199063207/10000000000) (-18837869789/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-7061347083/5000000000) (-1727258131/1250000000) hT hr31 (by norm_num)
  have v2 := imul_nx (334438551/5000000000) (171571567/2500000000) hM hi31 (by norm_num)
  have hYI := isub (-7404490217/5000000000) (-289738843/200000000) v1 v2 (by norm_num)
  have hm := imul_py (-629425049/2500000000) (-495727539/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-490629425049/2500000000) (-1962017239071/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3280863761/10000000000) (7/16) hT h2s (by norm_num)
  have g1 := imul_nx (48418702677/2500000000) (24746461853/1250000000) hw hr31 (by norm_num)
  have g2 := imul_px (-38432031/625000000) (-453056959/10000000000) hwi hi31 (by norm_num)
  have hZ := iadd (48264974553/2500000000) (39503727573/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-441334193/10000000000) (-323860899/10000000000) hwi hr31 (by norm_num)
  have g4 := imul_nx (270936445201/10000000000) (275834664453/10000000000) hw hi31 (by norm_num)
  have hZI := isub (-138137999323/5000000000) (-2712603061/100000000) g3 g4 (by norm_num)
  have hPR2 : (8496417973/10000000000) ≤ PRe2 31 σ t ∧ PRe2 31 σ t ≤ (19449304573/10000000000) := PRe2_encl 31 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-759616599/10000000000) ≤ PIm2 31 σ t ∧ PIm2 31 σ t ≤ (2169923279/2000000000) := PIm2_encl 31 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8496417973/10000000000)^2 ≤ PRe2 31 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 31 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 31 σ t (131/256) (33/64) (14) (2894427/16777216) (8496417973/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp31.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (114499/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (114499/8192) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp240 rp241 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39682329513517466083/4096000000000000000) := imul_nn (4959121503309465663/512000000000000000) (39682329513517466083/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1783941/524288) (1785211/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6971/2048) (635/524288) (by norm_num) hx2
  have hc2r : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9655032621/10000000000) := cos_encl2 _ (6971/2048) (isub (-37739527/39062500) (-9655032621/10000000000) (imul_py (-9658179309/10000000000) (-150908941/156250000) pt239.1 hd2.1 (by norm_num)) (imul_nx (-3139603/10000000000) (3139603/10000000000) pt239.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-322564281/1250000000) := sin_encl2 _ (6971/2048) (iadd (-2603911477/10000000000) (-322564281/1250000000) (imul_py (-1296106907/5000000000) (-2592211911/10000000000) pt239.2 hd2.1 (by norm_num)) (imul_nx (-11697663/10000000000) (11697663/10000000000) pt239.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9655032621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-322564281/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-675799607/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1347066827/2000000000) := imul_px (-675799607/1000000000) (-1347066827/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-455352517/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1800162297/10000000000) := imul_px (-455352517/2500000000) (-1800162297/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (324200393/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (652933173/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-455352517/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1800162297/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp243 rp244 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125790008440311716501/8192000000000000000) := imul_nn (7860021619269325001/512000000000000000) (125790008440311716501/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (182779/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (1427/512) (123/65536) (by norm_num) hx3
  have hc3r : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4685864301/5000000000) := cos_encl2 _ (1427/512) (isub (-9384774301/10000000000) (-4685864301/5000000000) (imul_py (-9378259711/10000000000) (-1172280399/1250000000) pt242.1 hd3.1 (by norm_num)) (imul_px (-651459/1000000000) (651459/1000000000) pt242.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3488659579/10000000000) := sin_encl2 _ (1427/512) (iadd (863362661/2500000000) (3488659579/10000000000) (imul_nn (1735526027/5000000000) (3471058169/10000000000) pt242.2 hd3.1 (by norm_num)) (imul_nx (-1760141/1000000000) (1760141/1000000000) pt242.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4685864301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3488659579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5326087597/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2647952377/5000000000) := imul_px (-5326087597/10000000000) (-2647952377/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (487880797/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (395979827/2000000000) := imul_nn (487880797/2500000000) (395979827/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2084083667/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-2031238889/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (813207/62500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (89868419/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp246 rp247 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7936465902698409461/409600000000000000) := imul_nn (9918243006625585011/512000000000000000) (7936465902698409461/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (547367/1048576) (552409/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (537/1024) (2521/1048576) (by norm_num) hx4
  have hc4r : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4334106381/5000000000) := cos_encl2 _ (537/1024) (isub (8644111671/10000000000) (4334106381/5000000000) (imul_nn (8656149707/10000000000) (4328087363/5000000000) pt245.1 hd4.1 (by norm_num)) (imul_px (-3009509/2500000000) (3009509/2500000000) pt245.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2513935109/5000000000) := sin_encl2 _ (537/1024) (iadd (4986233169/10000000000) (2513935109/5000000000) (imul_nn (5007044457/10000000000) (500705893/1000000000) pt245.2 hd4.1 (by norm_num)) (imul_px (-2601411/1250000000) (2601411/1250000000) pt245.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4334106381/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2513935109/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4206600183/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1060309187/2500000000) := imul_nn (4206600183/10000000000) (1060309187/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (2426517629/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (492013487/2000000000) := imul_nn (2426517629/10000000000) (492013487/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (530629129/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2209997859/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2556630749/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2639804273/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp249 rp250 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18427903153589392001/819200000000000000) := imul_nn (23029447089006186603/1024000000000000000) (18427903153589392001/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816511/1048576) (3822529/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1865/512) (3009/1048576) (by norm_num) hx5
  have hc5r : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8757278207/10000000000) := cos_encl2 _ (1865/512) (isub (-1098109899/1250000000) (-8757278207/10000000000) (imul_py (-8771096757/10000000000) (-4385530321/5000000000) pt248.1 hd5.1 (by norm_num)) (imul_nx (-2756487/2000000000) (2756487/2000000000) pt248.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1194428003/2500000000) := sin_encl2 _ (1865/512) (iadd (-193122839/400000000) (-1194428003/2500000000) (imul_py (-2401450691/5000000000) (-960576321/2000000000) pt248.2 hd5.1 (by norm_num)) (imul_nx (-25169593/10000000000) (25169593/10000000000) pt248.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8757278207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1194428003/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3831153417/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-759035733/2000000000) := imul_px (-3831153417/10000000000) (-759035733/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-421111781/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-414107449/2000000000) := imul_px (-421111781/2000000000) (-414107449/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1708636901/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-792590403/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (112767961/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (142316757/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp252 rp253 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41030933493448994711/1638400000000000000) := imul_nn (25638286245170874389/1024000000000000000) (41030933493448994711/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3247443/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12679/2048) (1619/524288) (by norm_num) hx6
  have hc6r : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4980154527/5000000000) := cos_encl2 _ (12679/2048) (isub (9954571231/10000000000) (4980154527/5000000000) (imul_nn (2489354101/2500000000) (9957463881/10000000000) pt251.1 hd6.1 (by norm_num)) (imul_nx (-2845173/10000000000) (2845173/10000000000) pt251.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-178122353/2000000000) := sin_encl2 _ (12679/2048) (iadd (-190422681/2000000000) (-178122353/2000000000) (imul_py (-460682391/5000000000) (-230340097/2500000000) pt251.2 hd6.1 (by norm_num)) (imul_px (-30748623/10000000000) (30748623/10000000000) pt251.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4980154527/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-178122353/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1962088251/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (158160761/400000000) := imul_nn (1962088251/5000000000) (158160761/400000000) hp6 hc6 (by norm_num)
  have hi6 : (-377967641/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-351086719/10000000000) := imul_px (-377967641/10000000000) (-351086719/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2215539601/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2368838219/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (73104203/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (218180309/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp255 rp256 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55701191539196575449/2048000000000000000) := imul_nn (27844028322819109111/1024000000000000000) (55701191539196575449/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (539673/262144) (541415/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4223/2048) (871/262144) (by norm_num) hx7
  have hc7r : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4687655791/10000000000) := cos_encl2 _ (4223/2048) (isub (-4746276583/10000000000) (-4687655791/10000000000) (imul_py (-2358489603/5000000000) (-294809573/625000000) pt254.1 hd7.1 (by norm_num)) (imul_px (-29297377/10000000000) (29297377/10000000000) pt254.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2208318691/2500000000) := sin_encl2 _ (4223/2048) (iadd (8801880807/10000000000) (2208318691/2500000000) (imul_nn (8817553449/10000000000) (4408801061/5000000000) pt254.2 hd7.1 (by norm_num)) (imul_nx (-7836321/5000000000) (7836321/5000000000) pt254.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4687655791/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2208318691/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-435050397/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1705692399/10000000000) := imul_px (-435050397/2500000000) (-1705692399/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3202731143/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (809670407/2500000000) := imul_nn (3202731143/10000000000) (809670407/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (475338013/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (33157291/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1637917673/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3456861937/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp258 rp259 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238093977080901560773/8192000000000000000) := imul_nn (29754729019883394409/1024000000000000000) (238093977080901560773/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2061415/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8045/2048) (1895/524288) (by norm_num) hx8
  have hc8r : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1407343317/2000000000) := cos_encl2 _ (8045/2048) (isub (-221498167/312500000) (-1407343317/2000000000) (imul_py (-7062352031/10000000000) (-3531152949/5000000000) pt257.1 hd8.1 (by norm_num)) (imul_nx (-25589313/10000000000) (25589313/10000000000) pt257.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-705420027/1000000000) := sin_encl2 _ (8045/2048) (iadd (-7105299211/10000000000) (-705420027/1000000000) (imul_py (-110621451/156250000) (-7079726617/10000000000) pt257.2 hd8.1 (by norm_num)) (imul_nx (-25526347/10000000000) (25526347/10000000000) pt257.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1407343317/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-705420027/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2425853343/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2388836169/10000000000) := imul_px (-2425853343/10000000000) (-2388836169/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2431794087/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2394771559/10000000000) := imul_px (-2431794087/10000000000) (-2394771559/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-195051533/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1725690349/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (844041259/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (531045189/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp261 rp262 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251580016880521872389/8192000000000000000) := imul_nn (7860021619272644689/256000000000000000) (251580016880521872389/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (182533/32768) (182779/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (1427/256) (123/32768) (by norm_num) hx9
  have hc9r : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1522957849/2000000000) := cos_encl2 _ (1427/256) (isub (3782929679/5000000000) (1522957849/2000000000) (imul_nn (1897574391/2500000000) (7590351039/10000000000) pt260.1 hd9.1 (by norm_num)) (imul_nx (-12219103/5000000000) (12219103/5000000000) pt260.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6481959513/10000000000) := sin_encl2 _ (1427/256) (iadd (-6538988609/10000000000) (-6481959513/10000000000) (imul_py (-1302099399/2000000000) (-6510451127/10000000000) pt260.2 hd9.1 (by norm_num)) (imul_px (-14245807/5000000000) (14245807/5000000000) pt260.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1522957849/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6481959513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (241601291/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (613150123/2500000000) := imul_nn (241601291/1000000000) (613150123/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-2106102501/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-517472541/2500000000) := imul_px (-2106102501/10000000000) (-517472541/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (23274879/500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (726910143/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-631030621/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-503899893/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp264 rp265 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131821845281413703031/4096000000000000000) := imul_nn (3294769009563841099/102400000000000000) (131821845281413703031/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (796099/1048576) (804413/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1563/2048) (4157/1048576) (by norm_num) hx10
  have hc10r : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1450758813/2000000000) := cos_encl2 _ (1563/2048) (isub (1799732763/2500000000) (1450758813/2000000000) (imul_nn (1806583541/2500000000) (7226390953/10000000000) pt263.1 hd10.1 (by norm_num)) (imul_px (-3425389/1250000000) (3425389/1250000000) pt263.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3470451907/5000000000) := sin_encl2 _ (1563/2048) (iadd (860444067/1250000000) (3470451907/5000000000) (imul_nn (1382440203/2000000000) (1382451067/2000000000) pt263.2 hd10.1 (by norm_num)) (imul_px (-28648479/10000000000) (28648479/10000000000) pt263.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1450758813/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3470451907/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2176389013/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1106395589/5000000000) := imul_nn (2176389013/10000000000) (1106395589/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1040521711/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (132333943/625000000) := imul_nn (1040521711/5000000000) (132333943/625000000) hp10 hs10 (by norm_num)
  have hS10 : (2641886593/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2939701321/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (40949109/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (554771651/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp267 rp268 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274556610840242814237/8192000000000000000) := imul_nn (17155741729229241553/512000000000000000) (274556610840242814237/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2192717/1048576) (2201267/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4291/2048) (4275/1048576) (by norm_num) hx11
  have hc11r : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485882553/5000000000) := cos_encl2 _ (4291/2048) (isub (-157574633/312500000) (-2485882553/5000000000) (imul_py (-312943593/625000000) (-2503527937/5000000000) pt266.1 hd11.1 (by norm_num)) (imul_px (-2205673/625000000) (2205673/625000000) pt266.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8676566147/10000000000) := sin_encl2 _ (4291/2048) (iadd (2158916689/2500000000) (8676566147/10000000000) (imul_nn (8656080481/10000000000) (4328076211/5000000000) pt266.2 hd11.1 (by norm_num)) (imul_nx (-816549/400000000) (816549/400000000) pt266.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2485882553/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8676566147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1464429311/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-715227669/5000000000) := imul_px (-1464429311/10000000000) (-715227669/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (496923541/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1259940443/5000000000) := imul_nn (496923541/2000000000) (1259940443/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (588728641/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1509245983/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (660719977/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (907356047/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp270 rp271 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284519326494178459607/8192000000000000000) := imul_nn (35556529251803084467/1024000000000000000) (284519326494178459607/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3467895/1048576) (3476873/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3391/1024) (4489/1048576) (by norm_num) hx12
  have hc12r : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4924317289/5000000000) := cos_encl2 _ (3391/1024) (isub (-4931602299/5000000000) (-4924317289/5000000000) (imul_py (-9855964747/10000000000) (-9855874429/10000000000) pt269.1 hd12.1 (by norm_num)) (imul_nx (-7239851/10000000000) (7239851/10000000000) pt269.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-824465993/5000000000) := sin_encl2 _ (3391/1024) (iadd (-1733335123/10000000000) (-824465993/5000000000) (imul_py (-211392663/1250000000) (-338225161/2000000000) pt269.2 hd12.1 (by norm_num)) (imul_nx (-42193819/10000000000) (42193819/10000000000) pt269.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4924317289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-824465993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2738832091/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-541673211/2000000000) := imul_px (-2738832091/10000000000) (-541673211/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-240657781/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-2834093/62500000) := imul_px (-240657781/5000000000) (-2834093/62500000) hp12 hs12 (by norm_num)
  have hS12 : (-1561374809/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-149890009/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2822284323/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (793992327/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp273 rp274 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29368413648009077257/819200000000000000) := imul_nn (36701860355903711091/1024000000000000000) (29368413648009077257/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2320357/524288) (2325019/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9073/2048) (2331/524288) (by norm_num) hx13
  have hc13r : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2742090733/10000000000) := cos_encl2 _ (9073/2048) (isub (-2827521283/10000000000) (-2742090733/10000000000) (imul_py (-2784819771/10000000000) (-556958449/2000000000) pt272.1 hd13.1 (by norm_num)) (imul_nx (-5337689/1250000000) (5337689/1250000000) pt272.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-959193823/1000000000) := sin_encl2 _ (9073/2048) (iadd (-4808397971/5000000000) (-959193823/1000000000) (imul_py (-192088291/200000000) (-4802159811/5000000000) pt272.2 hd13.1 (by norm_num)) (imul_nx (-773837/625000000) (773837/625000000) pt272.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2742090733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-959193823/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-753405989/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-723357883/10000000000) := imul_px (-753405989/10000000000) (-723357883/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-25624393/100000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1265166767/5000000000) := imul_px (-25624393/100000000) (-1265166767/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1157390399/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-384495591/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (259845023/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (322817887/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp276 rp277 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37771178147964973481/1024000000000000000) := imul_nn (472028391618141311/12800000000000000) (37771178147964973481/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5736081/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5597/1024) (4753/1048576) (by norm_num) hx14
  have hc14r : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (343725699/500000000) := cos_encl2 _ (5597/1024) (isub (6808323931/10000000000) (343725699/500000000) (imul_nn (6841383813/10000000000) (3420727049/5000000000) pt275.1 hd14.1 (by norm_num)) (imul_nx (-16529941/5000000000) (16529941/5000000000) pt275.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3631185201/5000000000) := sin_encl2 _ (5597/1024) (iadd (-7324467411/10000000000) (-3631185201/5000000000) (imul_py (-7293456371/10000000000) (-3646690721/5000000000) pt275.2 hd14.1 (by norm_num)) (imul_px (-193819/62500000) (193819/62500000) pt275.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (343725699/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3631185201/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1728186593/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1763071941/10000000000) := imul_nn (1728186593/10000000000) (1763071941/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1878469229/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-230429899/1250000000) := imul_px (-1878469229/10000000000) (-230429899/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-117318841/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-79703007/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-809312103/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-598901709/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp279 rp280 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211207187406657441/32000000000000000) := imul_nn (38749490327558086739/1024000000000000000) (1211207187406657441/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (74369/524288) (79231/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (75/512) (2431/524288) (by norm_num) hx15
  have hc15r : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9899671221/10000000000) := cos_encl2 _ (75/512) (isub (9886029129/10000000000) (9899671221/10000000000) (imul_nn (9892797001/10000000000) (9892903349/10000000000) pt278.1 hd15.1 (by norm_num)) (imul_px (-26437/39062500) (26437/39062500) pt278.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1505481743/10000000000) := sin_encl2 _ (75/512) (iadd (1413723923/10000000000) (1505481743/10000000000) (imul_nn (1459594987/10000000000) (1459610679/10000000000) pt278.2 hd15.1 (by norm_num)) (imul_px (-5733883/1250000000) (5733883/1250000000) pt278.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9899671221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1505481743/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2421059543/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2450185763/10000000000) := imul_nn (2421059543/10000000000) (2450185763/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (346216843/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (186304669/5000000000) := imul_nn (346216843/10000000000) (186304669/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (917232669/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2290779749/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1272407363/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-5157463/62500000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp282 rp283 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79364659026958790331/2048000000000000000) := imul_nn (19836486013257795089/512000000000000000) (79364659026958790331/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1104817/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (537/512) (5041/1048576) (by norm_num) hx16
  have hc16r : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5027545247/10000000000) := cos_encl2 _ (537/512) (isub (4944141487/10000000000) (5027545247/10000000000) (imul_nn (2492907279/5000000000) (311617011/625000000) pt281.1 hd16.1 (by norm_num)) (imul_px (-41673071/10000000000) (41673071/10000000000) pt281.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4346182417/5000000000) := sin_encl2 _ (537/512) (iadd (345773031/400000000) (4346182417/5000000000) (imul_nn (4334147609/5000000000) (8668395391/10000000000) pt281.2 hd16.1 (by norm_num)) (imul_px (-23969443/10000000000) (23969443/10000000000) pt281.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5027545247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4346182417/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (292720159/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (601799637/5000000000) := imul_nn (292720159/2500000000) (601799637/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (2047165051/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (416192137/2000000000) := imul_nn (2047165051/10000000000) (416192137/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (1502672987/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3494379023/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (96844711/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (251153321/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp285 rp286 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324400094681195152389/8192000000000000000) := imul_nn (10135112435021736071/256000000000000000) (324400094681195152389/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (247879/131072) (249145/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3883/2048) (633/131072) (by norm_num) hx17
  have hc17r : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3149180801/10000000000) := cos_encl2 _ (3883/2048) (isub (-648148743/2000000000) (-3149180801/10000000000) (imul_py (-399372611/1250000000) (-798735907/2500000000) pt284.1 hd17.1 (by norm_num)) (imul_px (-45762827/10000000000) (45762827/10000000000) pt284.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1898259813/2000000000) := sin_encl2 _ (3883/2048) (iadd (4730164417/5000000000) (1898259813/2000000000) (imul_nn (9475758697/10000000000) (4737934601/5000000000) pt284.2 hd17.1 (by norm_num)) (imul_nx (-15429863/10000000000) (15429863/10000000000) pt284.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3149180801/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1898259813/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-9399499/125000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-144534219/2000000000) := imul_px (-9399499/125000000) (-144534219/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (434189501/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (275286983/1250000000) := imul_nn (434189501/2000000000) (275286983/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (1126693027/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (346463491/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2945705193/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3458062469/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp288 rp289 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16547233795372773647/409600000000000000) := imul_nn (5169791185465345027/128000000000000000) (16547233795372773647/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2820541/1048576) (2830915/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5519/2048) (5187/1048576) (by norm_num) hx18
  have hc18r : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8996997411/10000000000) := cos_encl2 _ (5519/2048) (isub (-9039852601/10000000000) (-8996997411/10000000000) (imul_py (-9018480177/10000000000) (-1803673967/2000000000) pt287.1 hd18.1 (by norm_num)) (imul_px (-2671553/1250000000) (2671553/1250000000) pt287.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4365145941/10000000000) := sin_encl2 _ (5519/2048) (iadd (267241843/625000000) (4365145941/10000000000) (imul_nn (4320481283/10000000000) (2160267073/5000000000) pt287.2 hd18.1 (by norm_num)) (imul_nx (-8922359/2000000000) (8922359/2000000000) pt287.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8996997411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4365145941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-2036628269/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2004213703/10000000000) := imul_px (-2036628269/10000000000) (-2004213703/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (952512913/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (196688597/2000000000) := imul_nn (952512913/10000000000) (196688597/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (43351557/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (30699769/400000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1949109053/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2220752727/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp291 rp292 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42141914834460100583/1024000000000000000) := imul_nn (42131977352879125191/1024000000000000000) (42141914834460100583/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1806319/524288) (1811473/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3533/1024) (2577/524288) (by norm_num) hx19
  have hc19r : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2378136271/2500000000) := cos_encl2 _ (3533/1024) (isub (-9542518043/10000000000) (-2378136271/2500000000) (imul_py (-952758911/1000000000) (-9527474017/10000000000) pt290.1 hd19.1 (by norm_num)) (imul_nx (-14928933/10000000000) (14928933/10000000000) pt290.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990408989/10000000000) := sin_encl2 _ (3533/1024) (iadd (-1542053203/5000000000) (-2990408989/10000000000) (imul_py (-3037276043/10000000000) (-379654919/1250000000) pt290.2 hd19.1 (by norm_num)) (imul_nx (-46830363/10000000000) (46830363/10000000000) pt290.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2378136271/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2990408989/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2090768533/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-257545497/1250000000) := imul_px (-2090768533/10000000000) (-257545497/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-168932157/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-323852917/5000000000) := imul_px (-168932157/2500000000) (-323852917/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-468502687/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1292869751/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1611244739/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (189689981/500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp294 rp295 h1 h2
  have hx20r : (42865933102270578141/1024000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343008349589761006613/8192000000000000000) := imul_nn (42865933102270578141/1024000000000000000) (343008349589761006613/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2182061/524288) (2187347/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4267/1024) (2643/524288) (by norm_num) hx20
  have hc20r : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-643051253/1250000000) := cos_encl2 _ (4267/1024) (isub (-5230671223/10000000000) (-643051253/1250000000) (imul_py (-2593786791/5000000000) (-1037501533/2000000000) pt293.1 hd20.1 (by norm_num)) (imul_nx (-43097641/10000000000) (43097641/10000000000) pt293.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8522955363/10000000000) := sin_encl2 _ (4267/1024) (iadd (-8575366383/10000000000) (-8522955363/10000000000) (imul_py (-8549215189/10000000000) (-8549106557/10000000000) pt293.2 hd20.1 (by norm_num)) (imul_nx (-13075597/5000000000) (13075597/5000000000) pt293.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-643051253/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8522955363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1116128311/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-271237343/2500000000) := imul_px (-1116128311/10000000000) (-271237343/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-1829824279/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1797480183/10000000000) := imul_px (-1829824279/10000000000) (-1797480183/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2990139059/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2377819123/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1392665199/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1996319437/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp297 rp298 h1 h2
  have hx21r : (43564071561370980629/1024000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2178717341231230723/51200000000000000) := imul_nn (43564071561370980629/1024000000000000000) (2178717341231230723/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5079221/1048576) (5090123/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9931/2048) (5451/1048576) (by norm_num) hx21
  have hc21r : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (176820527/1250000000) := cos_encl2 _ (9931/2048) (isub (1311546599/10000000000) (176820527/1250000000) (imul_nn (681523099/5000000000) (1363064617/10000000000) pt296.1 hd21.1 (by norm_num)) (imul_nx (-51499599/10000000000) (51499599/10000000000) pt296.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2474861867/2500000000) := sin_encl2 _ (9931/2048) (iadd (-1982750611/2000000000) (-2474861867/2500000000) (imul_py (-1238333399/1250000000) (-9906533331/10000000000) pt296.2 hd21.1 (by norm_num)) (imul_px (-7085863/10000000000) (7085863/10000000000) pt296.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (176820527/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2474861867/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (269680277/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (58868587/2000000000) := imul_nn (269680277/10000000000) (58868587/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2062856629/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2035524887/10000000000) := imul_px (-2062856629/10000000000) (-2035524887/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1360229391/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-520869047/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-67019143/1000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-784109/200000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1704133/8388608) := rpow_mid 22 (by norm_num) rp300 rp301 h1 h2
  have hx22r : (44229726465090650257/1024000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353921269867176529287/8192000000000000000) := imul_nn (44229726465090650257/1024000000000000000) (353921269867176529287/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5760741/1048576) (5771547/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5631/1024) (5403/1048576) (by norm_num) hx22
  have hc22r : (70433203/100000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7116194359/10000000000) := cos_encl2 _ (5631/1024) (isub (70433203/100000000) (7116194359/10000000000) (imul_nn (55310237/78125000) (7079804323/10000000000) pt299.1 hd22.1 (by norm_num)) (imul_nx (-9097509/2500000000) (9097509/2500000000) pt299.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7098800619/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3512873307/5000000000) := sin_encl2 _ (5631/1024) (iadd (-7098800619/10000000000) (-3512873307/5000000000) (imul_py (-3531160247/5000000000) (-7062226739/10000000000) pt299.2 hd22.1 (by norm_num)) (imul_px (-291841/80000000) (291841/80000000) pt299.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (70433203/100000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7116194359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7098800619/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3512873307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1413665227/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (722822049/5000000000) := imul_nn (1413665227/10000000000) (722822049/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-721055293/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1410138011/10000000000) := imul_px (-721055293/5000000000) (-1410138011/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-261358711/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-63783209/1000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-33004719/156250000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1449343461/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (832759/4194304) := rpow_mid 23 (by norm_num) rp303 rp304 h1 h2
  have hx23r : (22432893367858349827/512000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359010952229774451453/8192000000000000000) := imul_nn (22432893367858349827/512000000000000000) (359010952229774451453/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6411789/1048576) (6423027/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (6267/1024) (5619/1048576) (by norm_num) hx23
  have hc23r : (4929248489/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9876037953/10000000000) := cos_encl2 _ (6267/1024) (isub (4929248489/5000000000) (9876037953/10000000000) (imul_nn (2466799157/2500000000) (9867338303/10000000000) pt302.1 hd23.1 (by norm_num)) (imul_nx (-173993/200000000) (173993/200000000) pt302.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-838169951/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1570564457/10000000000) := sin_encl2 _ (6267/1024) (iadd (-838169951/5000000000) (-1570564457/10000000000) (imul_py (-324692767/2000000000) (-405860131/2500000000) pt302.2 hd23.1 (by norm_num)) (imul_px (-52876067/10000000000) (52876067/10000000000) pt302.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4929248489/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9876037953/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-838169951/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1570564457/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1933526813/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (245105013/1250000000) := imul_nn (1933526813/10000000000) (245105013/1250000000) hp23 hc23 (by norm_num)
  have hi23 : (-332829271/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-308031589/10000000000) := imul_px (-332829271/10000000000) (-308031589/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (313366629/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (661504007/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2445131287/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-35147501/200000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (804631/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3258733/16777216) := rpow_mid 24 (by norm_num) rp306 rp307 h1 h2
  have hx24r : (45474772258435237309/1024000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (363883985521112174657/8192000000000000000) := imul_nn (45474772258435237309/1024000000000000000) (363883985521112174657/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (111845/262144) (114715/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (885/2048) (1435/262144) (by norm_num) hx24
  have hc24r : (9057700297/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (227592197/250000000) := cos_encl2 _ (885/2048) (isub (9057700297/10000000000) (227592197/250000000) (imul_nn (454031303/500000000) (9080762117/10000000000) pt305.1 hd24.1 (by norm_num)) (imul_px (-22925763/10000000000) (22925763/10000000000) pt305.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4138277927/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4237758507/10000000000) := sin_encl2 _ (885/2048) (iadd (4138277927/10000000000) (4237758507/10000000000) (imul_nn (2093993421/5000000000) (523506199/1250000000) pt305.2 hd24.1 (by norm_num)) (imul_px (-9941783/2000000000) (9941783/2000000000) pt305.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9057700297/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (227592197/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4138277927/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4237758507/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1737619983/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (884130243/5000000000) := imul_nn (1737619983/10000000000) (884130243/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (158776603/2000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (51445229/625000000) := imul_nn (158776603/2000000000) (51445229/625000000) hp24 hs24 (by norm_num)
  have hS24 : (2364353241/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (6182537/20000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-103203017/625000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-467125693/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3150983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1595429/8388608) := rpow_mid 25 (by norm_num) rp309 rp310 h1 h2
  have hx25r : (5757361772253195763/128000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368558063071686966401/8192000000000000000) := imul_nn (5757361772253195763/128000000000000000) (368558063071686966401/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1045521/1048576) (1056751/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (2053/2048) (5615/1048576) (by norm_num) hx25
  have hc25r : (1067451161/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5427593527/10000000000) := cos_encl2 _ (2053/2048) (isub (1067451161/2000000000) (5427593527/10000000000) (imul_nn (33639913/62500000) (1345615813/2500000000) pt308.1 hd25.1 (by norm_num)) (imul_px (-1805211/400000000) (1805211/400000000) pt308.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1679786489/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1057087273/1250000000) := sin_encl2 _ (2053/2048) (iadd (1679786489/2000000000) (1057087273/1250000000) (imul_nn (8427754897/10000000000) (2106968933/2500000000) pt308.2 hd25.1 (by norm_num)) (imul_px (-7205613/2500000000) (7205613/2500000000) pt308.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1067451161/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5427593527/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1679786489/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (1057087273/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (1002407211/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (1032273783/10000000000) := imul_nn (1002407211/10000000000) (1032273783/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (1577430567/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (160837907/1000000000) := imul_nn (1577430567/10000000000) (160837907/1000000000) hp25 hs25 (by norm_num)
  have hS25 : (841690113/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4123542283/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-14763541/2000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (168531921/2500000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3087427/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (48859/262144) := rpow_mid 26 (by norm_num) rp312 rp313 h1 h2
  have hx26r : (46620103362535863933/1024000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373048795507024602119/8192000000000000000) := imul_nn (46620103362535863933/1024000000000000000) (373048795507024602119/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1619725/1048576) (1631475/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3175/2048) (5875/1048576) (by norm_num) hx26
  have hc26r : (148999407/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (130517903/5000000000) := cos_encl2 _ (3175/2048) (isub (148999407/10000000000) (130517903/5000000000) (imul_nn (205015997/10000000000) (12813701/625000000) pt311.1 hd26.1 (by norm_num)) (imul_px (-5601659/1000000000) (5601659/1000000000) pt311.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9996592519/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4999523413/5000000000) := sin_encl2 _ (3175/2048) (iadd (9996592519/10000000000) (4999523413/5000000000) (imul_nn (9997741209/10000000000) (1249737267/1250000000) pt311.2 hd26.1 (by norm_num)) (imul_px (-114869/1000000000) (114869/1000000000) pt311.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (148999407/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (130517903/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9996592519/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (4999523413/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (13709807/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (48652453/10000000000) := imul_nn (13709807/5000000000) (48652453/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (919811417/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1863645283/10000000000) := imul_nn (919811417/5000000000) (1863645283/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (1697090033/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (260762171/625000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1765805129/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2537772967/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (378435/2097152) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (1533357/8388608) := rpow_mid 27 (by norm_num) rp315 rp316 h1 h2
  have hx27r : (5895016214455302707/128000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (377370025320732715271/8192000000000000000) := imul_nn (5895016214455302707/128000000000000000) (377370025320732715271/8192000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (1086593/524288) (1092479/524288) hx27r (by norm_num)
  have hd27 := dtrig _ (133/64) (2943/524288) (by norm_num) hx27
  have hc27r : (-1226876063/2500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-961860329/2000000000) := cos_encl2 _ (133/64) (isub (-1226876063/2500000000) (-961860329/2000000000) (imul_py (-4858441221/10000000000) (-1214591169/2500000000) pt314.1 hd27.1 (by norm_num)) (imul_px (-49063031/10000000000) (49063031/10000000000) pt314.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8713045007/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (273991461/312500000) := sin_encl2 _ (133/64) (iadd (8713045007/10000000000) (273991461/312500000) (imul_nn (8740317027/10000000000) (2185113683/2500000000) pt314.2 hd27.1 (by norm_num)) (imul_nx (-1363601/500000000) (1363601/500000000) pt314.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-1226876063/2500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-961860329/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8713045007/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (273991461/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-897044659/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-34713899/400000000) := imul_px (-897044659/10000000000) (-34713899/400000000) hp27 hc27 (by norm_num)
  have hi27 : (98267829/625000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (400664067/2500000000) := imul_nn (98267829/625000000) (400664067/2500000000) hp27 hs27 (by norm_num)
  have hS27 : (2497135407/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3304347261/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3338090393/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (828085847/2000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (46419/262144) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3009743/16777216) := rpow_mid 28 (by norm_num) rp318 rp319 h1 h2
  have hx28r : (23840257168041728861/512000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (47691760526331716487/1024000000000000000) := imul_nn (23840257168041728861/512000000000000000) (47691760526331716487/1024000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (676515/262144) (679517/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (5297/2048) (1501/262144) (by norm_num) hx28
  have hc28r : (-4264152561/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8467805493/10000000000) := cos_encl2 _ (5297/2048) (isub (-4264152561/5000000000) (-8467805493/10000000000) (imul_py (-4249062481/5000000000) (-8497985653/10000000000) pt317.1 hd28.1 (by norm_num)) (imul_px (-94313/31250000) (94313/31250000) pt317.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (2611052847/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5319510257/10000000000) := sin_encl2 _ (5297/2048) (iadd (2611052847/5000000000) (5319510257/10000000000) (imul_nn (5270764773/10000000000) (2635425589/5000000000) pt317.2 hd28.1 (by norm_num)) (imul_nx (-48659079/10000000000) (48659079/10000000000) pt317.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-4264152561/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-8467805493/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (2611052847/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (5319510257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-1529932419/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1499431851/10000000000) := imul_px (-1529932419/10000000000) (-1499431851/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (924701401/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (954291747/10000000000) := imul_nn (924701401/10000000000) (954291747/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (241800747/2500000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (180491541/1000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (2131395897/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (2547360491/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have e1 := imul_py (-437127951/5000000000) (-46471081/1000000000) hM hS28 (by norm_num)
  have e2 := imul_nn (11913337457/2000000000) (2225267249/312500000) hT hI28 (by norm_num)
  have e3 := icmul (-10709526933/2500000000) (-10496022957/2500000000) (((28:ℕ)):ℝ) (by positivity) hr28 (by norm_num)
  have hPR : (15854323651/10000000000) ≤ PRe 28 σ t ∧ PRe 28 σ t ≤ (2875974933/1000000000) := iadd (15854323651/10000000000) (2875974933/1000000000) (iadd (58692431383/10000000000) (35371920579/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (13515339409/10000000000) (5045434803/2000000000) hT hS28 (by norm_num)
  have f2 := imul_py (-616938869/2500000000) (-512034561/2500000000) hM hI28 (by norm_num)
  have f3 := icmul (6472909807/2500000000) (6680042229/2500000000) (((28:ℕ)):ℝ) (by positivity) hi28 (by norm_num)
  have hPI : (-11156691263/10000000000) ≤ PIm 28 σ t ∧ PIm 28 σ t ≤ (1803290263/10000000000) := isub (-11156691263/10000000000) (1803290263/10000000000) (isub (15563477653/10000000000) (27694929491/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (133/256) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (720430147/10000000000) (92632627/1250000000) hM hr28 (by norm_num)
  have u2 := imul_nn (6460718919/5000000000) (6669033859/5000000000) hT hi28 (by norm_num)
  have hY := iadd (2728373597/2000000000) (7039564367/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-21383756353/10000000000) (-20952510113/10000000000) hT hr28 (by norm_num)
  have v2 := imul_py (-92447013/2000000000) (-222145063/5000000000) hM hi28 (by norm_num)
  have hYI := isub (-20939466227/10000000000) (-2561284381/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-2516479493/10000000000) (-77419281/312500000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-9780309207/50000000) (-1955101556777/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4366760253/10000000000) (2729868889/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (293154154617/10000000000) (299264242473/10000000000) hw hr28 (by norm_num)
  have g2 := imul_nn (100948733/2500000000) (521018271/10000000000) hwi hi28 (by norm_num)
  have hZ := iadd (293557949549/10000000000) (37473157593/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-835302983/10000000000) (-32738297/500000000) hwi hr28 (by norm_num)
  have g4 := imul_py (-186665367187/10000000000) (-11299282179/625000000) hw hi28 (by norm_num)
  have hZI := isub (179953211881/10000000000) (186010601247/10000000000) g3 g4 (by norm_num)
  have hPR2 : (9688443657/10000000000) ≤ PRe2 28 σ t ∧ PRe2 28 σ t ≤ (713469793/312500000) := PRe2_encl 28 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-23498669/625000000) ≤ PIm2 28 σ t ∧ PIm2 28 σ t ≤ (12826626357/10000000000) := PIm2_encl 28 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9688443657/10000000000)^2 ≤ PRe2 28 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 28 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 28 σ t (33/64) (133/256) (114499/8192) (3009743/16777216) (9688443657/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp28.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (114499/8192) ≤ t) (h4 : t ≤ (57263/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114499/8192) ≤ t ∧ t ≤ (57263/4096) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp240 rp241 h1 h2
  have hx2r : (39682329513413271993/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19845843500227518671/2048000000000000000) := imul_nn (39682329513413271993/4096000000000000000) (19845843500227518671/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1785139/524288) (1786573/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (109/32) (717/524288) (by norm_num) hx2
  have hc2r : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9648235589/10000000000) := cos_encl2 _ (109/32) (isub (-603462447/625000000) (-9648235589/10000000000) (imul_py (-2412955471/2500000000) (-9651812857/10000000000) pt320.1 hd2.1 (by norm_num)) (imul_nx (-894317/2500000000) (894317/2500000000) pt320.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2602583623/10000000000) := sin_encl2 _ (109/32) (iadd (-2628985137/10000000000) (-2602583623/10000000000) (imul_py (-653946401/2500000000) (-653945789/2500000000) pt320.2 hd2.1 (by norm_num)) (imul_nx (-13199533/10000000000) (13199533/10000000000) pt320.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9648235589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2602583623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6753855257/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6730592537/10000000000) := imul_px (-6753855257/10000000000) (-6730592537/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-919474421/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-363111571/2000000000) := imul_px (-919474421/5000000000) (-363111571/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3246144743/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3269407463/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-919474421/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-363111571/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp243 rp244 h1 h2
  have hx3r : (62895004220051606911/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62909835486052889737/4096000000000000000) := imul_nn (62895004220051606911/4096000000000000000) (62909835486052889737/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1462017/524288) (1464063/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5715/2048) (1023/524288) (by norm_num) hx3
  have hc3r : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1172917599/1250000000) := cos_encl2 _ (5715/2048) (isub (-9396779081/10000000000) (-1172917599/1250000000) (imul_py (-75120551/80000000) (-4695025499/5000000000) pt321.1 hd3.1 (by norm_num)) (imul_px (-3355103/5000000000) (3355103/5000000000) pt321.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1728652713/5000000000) := sin_encl2 _ (5715/2048) (iadd (171032737/500000000) (1728652713/5000000000) (imul_nn (3438976809/10000000000) (3438983357/10000000000) pt321.2 hd3.1 (by norm_num)) (imul_nx (-18322069/10000000000) (18322069/10000000000) pt321.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1172917599/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1728652713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2666450301/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-530246673/1000000000) := imul_px (-2666450301/5000000000) (-530246673/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (193299043/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (196210489/1000000000) := imul_nn (193299043/1000000000) (196210489/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2086755859/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-2033059267/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (23510397/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (29309407/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp246 rp247 h1 h2
  have hx4r : (79364659026879786021/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3969168700042961257/204800000000000000) := imul_nn (79364659026879786021/4096000000000000000) (3969168700042961257/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (138009/262144) (139239/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (1083/2048) (615/262144) (by norm_num) hx4
  have hc4r : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (432296171/500000000) := cos_encl2 _ (1083/2048) (isub (862222789/1000000000) (432296171/500000000) (imul_nn (4317031887/5000000000) (539630471/625000000) pt322.1 hd4.1 (by norm_num)) (imul_px (-2958971/2500000000) (2958971/2500000000) pt322.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1013061239/2000000000) := sin_encl2 _ (1083/2048) (iadd (10049561/20000000) (1013061239/2000000000) (imul_nn (1009007281/2000000000) (504505029/1000000000) pt322.2 hd4.1 (by norm_num)) (imul_px (-4051181/2000000000) (4051181/2000000000) pt322.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (432296171/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1013061239/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (839190117/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4230330881/10000000000) := imul_nn (839190117/2000000000) (4230330881/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (489055287/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2478384341/10000000000) := imul_nn (489055287/2000000000) (2478384341/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1054597363/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1098635807/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2539318023/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (164058211/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp249 rp250 h1 h2
  have hx5r : (184279031535685188333/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9216124317976483237/409600000000000000) := imul_nn (184279031535685188333/8192000000000000000) (9216124317976483237/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3822213/1048576) (3828091/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7471/2048) (2939/1048576) (by norm_num) hx5
  have hc5r : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2182886381/2500000000) := cos_encl2 _ (7471/2048) (isub (-4379383593/5000000000) (-2182886381/2500000000) (imul_py (-8745173531/10000000000) (-8745139179/10000000000) pt323.1 hd5.1 (by norm_num)) (imul_nx (-2718731/2000000000) (2718731/2000000000) pt323.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-150794119/312500000) := sin_encl2 _ (7471/2048) (iadd (-243722683/500000000) (-150794119/312500000) (imul_py (-242497113/500000000) (-606240401/1250000000) pt323.2 hd5.1 (by norm_num)) (imul_nx (-122557/50000000) (122557/50000000) pt323.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2182886381/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-150794119/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-381976577/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-118250837/312500000) := imul_px (-381976577/1000000000) (-118250837/312500000) hp5 hc5 (by norm_num)
  have hi5 : (-2125786751/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2091209107/10000000000) := imul_px (-2125786751/10000000000) (-2091209107/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-427642761/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-158675517/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (51691409/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (533722269/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp252 rp253 h1 h2
  have hx6r : (205154667467036127379/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20520304497291415507/819200000000000000) := imul_nn (205154667467036127379/8192000000000000000) (20520304497291415507/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6494603/1048576) (6500981/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12691/2048) (3189/1048576) (by norm_num) hx6
  have hc6r : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9965316171/10000000000) := cos_encl2 _ (12691/2048) (isub (4980010419/5000000000) (9965316171/10000000000) (imul_nn (9962645467/10000000000) (4981345771/5000000000) pt324.1 hd6.1 (by norm_num)) (imul_nx (-2624629/10000000000) (2624629/10000000000) pt324.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832701583/10000000000) := sin_encl2 _ (12691/2048) (iadd (-446651997/5000000000) (-832701583/10000000000) (imul_py (-172600957/2000000000) (-107875099/1250000000) pt324.2 hd6.1 (by norm_num)) (imul_px (-30299209/10000000000) (30299209/10000000000) pt324.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9965316171/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-832701583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3926324783/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1978003369/5000000000) := imul_nn (3926324783/10000000000) (1978003369/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-177310813/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-164129017/5000000000) := imul_px (-177310813/5000000000) (-164129017/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2215753739/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (148078223/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (29454823/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (41092847/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp255 rp256 h1 h2
  have hx7r : (222804766156577341121/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27857163216351352413/1024000000000000000) := imul_nn (222804766156577341121/8192000000000000000) (27857163216351352413/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2165417/1048576) (2172247/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1059/512) (3415/1048576) (by norm_num) hx7
  have hc7r : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4744210539/10000000000) := cos_encl2 _ (1059/512) (isub (-4801473963/10000000000) (-4744210539/10000000000) (imul_py (-1193213727/2500000000) (-2386414797/5000000000) pt325.1 hd7.1 (by norm_num)) (imul_px (-5723811/2000000000) (5723811/2000000000) pt325.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4401513571/5000000000) := sin_encl2 _ (1059/512) (iadd (8771892089/10000000000) (4401513571/5000000000) (imul_nn (8787436313/10000000000) (4393741459/5000000000) pt325.2 hd7.1 (by norm_num)) (imul_nx (-485757/312500000) (485757/312500000) pt325.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4744210539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4401513571/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1760439467/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-345254183/2000000000) := imul_px (-1760439467/10000000000) (-345254183/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (3191819179/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (322759147/1000000000) := imul_nn (3191819179/10000000000) (322759147/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (14228571/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (642980653/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (130029153/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (686611141/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp258 rp259 h1 h2
  have hx8r : (238093977080692485599/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119075061001263470201/4096000000000000000) := imul_nn (238093977080692485599/8192000000000000000) (119075061001263470201/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1030609/262144) (1032495/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8059/2048) (943/262144) (by norm_num) hx8
  have hc8r : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6988104277/10000000000) := cos_encl2 _ (8059/2048) (isub (-7039431363/10000000000) (-6988104277/10000000000) (imul_py (-7013790511/10000000000) (-7013745129/10000000000) pt326.1 hd8.1 (by norm_num)) (imul_nx (-6410213/2500000000) (6410213/2500000000) pt326.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3551304161/5000000000) := sin_encl2 _ (8059/2048) (iadd (-1788278823/2500000000) (-3551304161/5000000000) (imul_py (-7127884867/10000000000) (-7127838747/10000000000) pt326.2 hd8.1 (by norm_num)) (imul_nx (-1009217/400000000) (1009217/400000000) pt326.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6988104277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3551304161/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-481850153/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1186166591/5000000000) := imul_px (-481850153/2000000000) (-1186166591/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2448159177/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-482241041/2000000000) := imul_px (-2448159177/10000000000) (-482241041/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1953936493/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1729352529/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (50160603/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2043701/20000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp261 rp262 h1 h2
  have hx9r : (62895004220078170679/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125819670972054987193/4096000000000000000) := imul_nn (62895004220078170679/2048000000000000000) (125819670972054987193/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5848649/1048576) (5856695/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11431/2048) (4023/1048576) (by norm_num) hx9
  have hc9r : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (30650383/40000000) := cos_encl2 _ (11431/2048) (isub (7613010693/10000000000) (30650383/40000000) (imul_nn (3818887557/5000000000) (7637831329/10000000000) pt327.1 hd9.1 (by norm_num)) (imul_nx (-24764421/10000000000) (24764421/10000000000) pt327.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3212689211/5000000000) := sin_encl2 _ (11431/2048) (iadd (-6484033023/10000000000) (-3212689211/5000000000) (imul_py (-1613682369/2500000000) (-6454681969/10000000000) pt327.2 hd9.1 (by norm_num)) (imul_px (-29303547/10000000000) (29303547/10000000000) pt327.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (30650383/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3212689211/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (243106979/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1233999097/5000000000) := imul_nn (243106979/1000000000) (1233999097/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-522100549/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2051822071/10000000000) := imul_px (-522100549/2500000000) (-2051822071/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (477133297/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (147729133/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-321458137/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1029971571/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp264 rp265 h1 h2
  have hx10r : (26364369056261810189/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65926465090084567347/2048000000000000000) := imul_nn (26364369056261810189/819200000000000000) (65926465090084567347/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (402201/524288) (406247/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1579/2048) (2023/524288) (by norm_num) hx10
  have hc10r : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7199057397/10000000000) := cos_encl2 _ (1579/2048) (isub (1786306791/2500000000) (7199057397/10000000000) (imul_nn (56032153/78125000) (7172168977/10000000000) pt328.1 hd10.1 (by norm_num)) (imul_px (-1344421/500000000) (1344421/500000000) pt328.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1399234857/2000000000) := sin_encl2 _ (1579/2048) (iadd (1735193457/2500000000) (1399234857/2000000000) (imul_nn (3484224059/5000000000) (1393699999/2000000000) pt328.2 hd10.1 (by norm_num)) (imul_px (-2767429/1000000000) (2767429/1000000000) pt328.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7199057397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1399234857/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2160153193/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (549023399/2500000000) := imul_nn (2160153193/10000000000) (549023399/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (524585657/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2134203507/10000000000) := imul_nn (524585657/2500000000) (2134203507/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (263728649/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2934739261/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1269547/15625000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2156703/19531250) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp267 rp268 h1 h2
  have hx11r : (137278305420016697783/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137310677006304197169/4096000000000000000) := imul_nn (137278305420016697783/4096000000000000000) (137310677006304197169/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1100407/524288) (1104777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4307/2048) (2185/524288) (by norm_num) hx11
  have hc11r : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1007723047/2000000000) := cos_encl2 _ (4307/2048) (isub (-5110481069/10000000000) (-1007723047/2000000000) (imul_py (-5074570187/10000000000) (-5074526117/10000000000) pt329.1 hd11.1 (by norm_num)) (imul_px (-17955441/5000000000) (17955441/5000000000) pt329.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2159479817/2500000000) := sin_encl2 _ (4307/2048) (iadd (2148886829/2500000000) (2159479817/2500000000) (imul_nn (2154173969/2500000000) (2154192677/2500000000) pt329.2 hd11.1 (by norm_num)) (imul_nx (-264357/125000000) (264357/125000000) pt329.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1007723047/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2159479817/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1484205081/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-181211147/1250000000) := imul_px (-1484205081/10000000000) (-181211147/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (2473074709/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1254328457/5000000000) := imul_nn (2473074709/10000000000) (1254328457/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1153081409/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (297010017/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3285584789/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (72257777/200000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp270 rp271 h1 h2
  have hx12r : (284519326493968926437/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142293209486861379859/4096000000000000000) := imul_nn (284519326493968926437/8192000000000000000) (142293209486861379859/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1738035/524288) (1742541/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3399/1024) (2253/524288) (by norm_num) hx12
  have hc12r : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2458690813/2500000000) := cos_encl2 _ (3399/1024) (isub (-9850049993/10000000000) (-2458690813/2500000000) (imul_py (-4921226031/5000000000) (-9842361183/10000000000) pt330.1 hd12.1 (by norm_num)) (imul_nx (-7597931/10000000000) (7597931/10000000000) pt330.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-13482631/78125000) := sin_encl2 _ (3399/1024) (iadd (-1810384177/10000000000) (-13482631/78125000) (imul_py (-442022159/2500000000) (-1768072309/10000000000) pt330.2 hd12.1 (by norm_num)) (imul_nx (-42295541/10000000000) (42295541/10000000000) pt330.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2458690813/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-13482631/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2735179297/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2704551453/10000000000) := imul_px (-2735179297/10000000000) (-2704551453/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-502710679/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-474587129/10000000000) := imul_px (-502710679/10000000000) (-474587129/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-49440559/312500000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-152437671/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (278287411/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3138301721/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp273 rp274 h1 h2
  have hx13r : (293684136479881124901/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14687669505637112909/409600000000000000) := imul_nn (293684136479881124901/8192000000000000000) (14687669505637112909/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4649579/1048576) (4658581/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4545/1024) (4501/1048576) (by norm_num) hx13
  have hc13r : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16647819/62500000) := cos_encl2 _ (4545/1024) (isub (-1373162621/5000000000) (-16647819/62500000) (imul_py (-1352500301/5000000000) (-8453049/31250000) pt331.1 hd13.1 (by norm_num)) (imul_nx (-258279/62500000) (258279/62500000) pt331.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9615499703/10000000000) := sin_encl2 _ (4545/1024) (iadd (-9638810763/10000000000) (-9615499703/10000000000) (imul_py (-481359979/500000000) (-4813555443/5000000000) pt331.2 hd13.1 (by norm_num)) (imul_nx (-11611183/10000000000) (11611183/10000000000) pt331.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-16647819/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9615499703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-182942733/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-351332827/5000000000) := imul_px (-182942733/2500000000) (-351332827/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2568305249/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1268274501/5000000000) := imul_px (-2568305249/10000000000) (-1268274501/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-115693441/500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-961083511/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (214568861/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (601752719/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp276 rp277 h1 h2
  have hx14r : (3777117814793875321/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18890042483226213997/512000000000000000) := imul_nn (3777117814793875321/102400000000000000) (18890042483226213997/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1433809/262144) (1436207/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11211/2048) (1199/262144) (by norm_num) hx14
  have hc14r : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6934857173/10000000000) := cos_encl2 _ (11211/2048) (isub (3434294409/5000000000) (6934857173/10000000000) (imul_nn (6901686899/10000000000) (1725439773/2500000000) pt332.1 hd14.1 (by norm_num)) (imul_nx (-33098081/10000000000) (33098081/10000000000) pt332.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1801193307/2500000000) := sin_encl2 _ (11211/2048) (iadd (-3633991879/5000000000) (-1801193307/2500000000) (imul_py (-361820817/500000000) (-3618170323/5000000000) pt332.2 hd14.1 (by norm_num)) (imul_px (-15783709/5000000000) (15783709/5000000000) pt332.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6934857173/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1801193307/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1743483893/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (355709571/2000000000) := imul_nn (1743483893/10000000000) (355709571/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1863983151/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-36576381/200000000) := imul_px (-1863983151/10000000000) (-36576381/200000000) hp14 hs14 (by norm_num)
  have hS14 : (-570384927/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-143619167/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-164941429/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1227066331/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp279 rp280 h1 h2
  have hx15r : (310069039975894428229/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605746401038152517/16000000000000000) := imul_nn (310069039975894428229/8192000000000000000) (605746401038152517/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (9903/65536) (10513/65536) hx15r (by norm_num)
  have hd15 := dtrig _ (319/2048) (305/65536) (by norm_num) hx15
  have hc15r : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4943078133/5000000000) := cos_encl2 _ (319/2048) (isub (2467902437/2500000000) (4943078133/5000000000) (imul_nn (4939414757/5000000000) (19757873/20000000) pt333.1 hd15.1 (by norm_num)) (imul_px (-3609883/5000000000) (3609883/5000000000) pt333.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (15973023/100000000) := sin_encl2 _ (319/2048) (iadd (752666863/5000000000) (15973023/100000000) (imul_nn (387827403/2500000000) (775663207/5000000000) pt333.2 hd15.1 (by norm_num)) (imul_px (-22987943/5000000000) (22987943/5000000000) pt333.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4943078133/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (15973023/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2417528279/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (611710197/2500000000) := imul_nn (2417528279/10000000000) (611710197/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (73730363/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (79067017/2000000000) := imul_nn (73730363/2000000000) (79067017/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (230892919/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2303221621/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-51230499/400000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-415865623/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp282 rp283 h1 h2
  have hx16r : (158729318053812585079/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39691687000416957447/1024000000000000000) := imul_nn (158729318053812585079/4096000000000000000) (39691687000416957447/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (138009/131072) (139239/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1083/1024) (615/131072) (by norm_num) hx16
  have hc16r : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950370339/10000000000) := cos_encl2 _ (1083/1024) (isub (4868562649/10000000000) (4950370339/10000000000) (imul_nn (306839967/625000000) (1227373379/2500000000) pt334.1 hd16.1 (by norm_num)) (imul_px (-40876823/10000000000) (40876823/10000000000) pt334.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (873491689/1000000000) := sin_encl2 _ (1083/1024) (iadd (434437477/500000000) (873491689/1000000000) (imul_nn (1742357053/2000000000) (1742376233/2000000000) pt334.2 hd16.1 (by norm_num)) (imul_px (-921429/400000000) (921429/400000000) pt334.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4950370339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (873491689/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1152981917/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (47404941/400000000) := imul_nn (1152981917/10000000000) (47404941/400000000) hp16 hc16 (by norm_num)
  have hi16 : (32151337/156250000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2091147689/10000000000) := imul_nn (32151337/156250000) (2091147689/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (3000125269/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1744172573/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (776923093/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1259416443/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp285 rp286 h1 h2
  have hx17r : (81100023670246261681/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162238295720742347193/4096000000000000000) := imul_nn (81100023670246261681/2048000000000000000) (162238295720742347193/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1992823/1048576) (2002825/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1951/1024) (5001/1048576) (by norm_num) hx17
  have hc17r : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6475331/20000000) := cos_encl2 _ (1951/1024) (isub (-3327803223/10000000000) (-6475331/20000000) (imul_py (-328275303/1000000000) (-3282715693/10000000000) pt335.1 hd17.1 (by norm_num)) (imul_px (-45050193/10000000000) (45050193/10000000000) pt335.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9461477421/10000000000) := sin_encl2 _ (1951/1024) (iadd (2357514239/2500000000) (9461477421/10000000000) (imul_nn (9445713473/10000000000) (1180727613/1250000000) pt335.2 hd17.1 (by norm_num)) (imul_nx (-15656517/10000000000) (15656517/10000000000) pt335.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-6475331/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9461477421/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-77216061/1000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-371488241/5000000000) := imul_px (-77216061/1000000000) (-371488241/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1082000371/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1097688127/5000000000) := imul_nn (1082000371/5000000000) (1097688127/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2227964659/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (343171083/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (588184767/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3454792697/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp288 rp289 h1 h2
  have hx18r : (41368084488405656597/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8275567898622967339/204800000000000000) := imul_nn (41368084488405656597/1024000000000000000) (8275567898622967339/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (707595/262144) (710133/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (2769/1024) (1269/262144) (by norm_num) hx18
  have hc18r : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9037559299/10000000000) := cos_encl2 _ (2769/1024) (isub (-2269670931/2500000000) (-9037559299/10000000000) (imul_py (-9058174579/10000000000) (-2264517111/2500000000) pt336.1 hd18.1 (by norm_num)) (imul_px (-4101829/2000000000) (4101829/2000000000) pt336.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2140265573/5000000000) := sin_encl2 _ (2769/1024) (iadd (52409787/125000000) (2140265573/5000000000) (imul_nn (529579029/1250000000) (2118340937/5000000000) pt336.2 hd18.1 (by norm_num)) (imul_nx (-5481159/1250000000) (5481159/1250000000) pt336.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9037559299/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2140265573/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-31959011/156250000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2013249461/10000000000) := imul_px (-31959011/156250000) (-2013249461/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (186800833/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (192875949/2000000000) := imul_nn (186800833/2000000000) (192875949/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (36517591/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (732119203/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (242183/625000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2209586221/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp291 rp292 h1 h2
  have hx19r : (337135318675470470001/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21075926158007395171/512000000000000000) := imul_nn (337135318675470470001/8192000000000000000) (21075926158007395171/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (905733/262144) (908283/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3543/1024) (1275/262144) (by norm_num) hx19
  have hc19r : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-296316803/312500000) := cos_encl2 _ (3543/1024) (isub (-9512698719/10000000000) (-296316803/312500000) (imul_py (-1187184297/1250000000) (-9497362039/10000000000) pt337.1 hd19.1 (by norm_num)) (imul_nx (-15224343/10000000000) (15224343/10000000000) pt337.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3083942337/10000000000) := sin_encl2 _ (3543/1024) (iadd (-794091459/2500000000) (-3083942337/10000000000) (imul_py (-3130172599/10000000000) (-1565067787/5000000000) pt337.2 hd19.1 (by norm_num)) (imul_nx (-46193237/10000000000) (46193237/10000000000) pt337.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-296316803/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3083942337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-208423511/1000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1026888953/5000000000) := imul_px (-208423511/1000000000) (-1026888953/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-695942697/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-333982317/5000000000) := imul_px (-695942697/10000000000) (-333982317/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-380329431/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1321658703/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3178985303/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (29306311/78125000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp294 rp295 h1 h2
  have hx20r : (343008349589550557451/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171544617180573494281/4096000000000000000) := imul_nn (343008349589550557451/8192000000000000000) (171544617180573494281/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4374249/1048576) (4385047/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4277/1024) (5399/1048576) (by norm_num) hx20
  have hc20r : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2529746887/5000000000) := cos_encl2 _ (4277/1024) (isub (-2574058403/5000000000) (-2529746887/5000000000) (imul_py (-2551919559/5000000000) (-2551885731/5000000000) pt338.1 hd20.1 (by norm_num)) (imul_nx (-5534711/1250000000) (5534711/1250000000) pt338.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-428653677/500000000) := sin_encl2 _ (4277/1024) (iadd (-4312872861/5000000000) (-428653677/500000000) (imul_py (-8599466627/10000000000) (-1719870527/2000000000) pt338.2 hd20.1 (by norm_num)) (imul_nx (-5255819/2000000000) (5255819/2000000000) pt338.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2529746887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-428653677/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-137314091/1250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-533520323/5000000000) := imul_px (-137314091/1250000000) (-533520323/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-230071787/1250000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-904025021/5000000000) := imul_px (-230071787/1250000000) (-904025021/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-3000159883/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2388699349/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1338411007/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (971578883/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp297 rp298 h1 h2
  have hx21r : (348594774596786352019/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1089615552196298351/25600000000000000) := imul_nn (348594774596786352019/8192000000000000000) (1089615552196298351/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2544773/524288) (2550139/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (9951/2048) (2683/524288) (by norm_num) hx21
  have hc21r : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1510368887/10000000000) := cos_encl2 _ (9951/2048) (isub (8806861/62500000) (1510368887/10000000000) (imul_nn (729861883/5000000000) (1459742881/10000000000) pt339.1 hd21.1 (by norm_num)) (imul_nx (-25313003/5000000000) (25313003/5000000000) pt339.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885284191/10000000000) := sin_encl2 _ (9951/2048) (iadd (-2475088489/2500000000) (-9885284191/10000000000) (imul_py (-9892883843/10000000000) (-77287143/78125000) pt339.2 hd21.1 (by norm_num)) (imul_px (-7470113/10000000000) (7470113/10000000000) pt339.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1510368887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9885284191/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (282948/9765625) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (314277999/10000000000) := imul_nn (282948/9765625) (314277999/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-103003427/500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2032612633/10000000000) := imul_px (-103003427/500000000) (-2032612633/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2710421131/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-41488427/200000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-721657533/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-89454867/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1704133/8388608) := rpow_mid 22 (by norm_num) rp300 rp301 h1 h2
  have hx22r : (353921269866965851127/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177002364006708614019/4096000000000000000) := imul_nn (353921269866965851127/8192000000000000000) (177002364006708614019/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2885767/524288) (2891129/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11283/2048) (2681/524288) (by norm_num) hx22
  have hc22r : (142320259/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1796897003/2500000000) := cos_encl2 _ (11283/2048) (isub (142320259/200000000) (1796897003/2500000000) (imul_nn (7151753727/10000000000) (1430369447/2000000000) pt340.1 hd22.1 (by norm_num)) (imul_nx (-35740777/10000000000) (35740777/10000000000) pt340.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7025926543/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6952691761/10000000000) := sin_encl2 _ (11283/2048) (iadd (-7025926543/10000000000) (-6952691761/10000000000) (imul_py (-1747338711/2500000000) (-349463173/500000000) pt340.2 hd22.1 (by norm_num)) (imul_px (-36571699/10000000000) (36571699/10000000000) pt340.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (142320259/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1796897003/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7025926543/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6952691761/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1428255373/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (146014761/1000000000) := imul_nn (1428255373/10000000000) (146014761/1000000000) hp22 hc22 (by norm_num)
  have hi22 : (-178413291/1250000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-43608599/312500000) := imul_px (-178413291/1250000000) (-43608599/312500000) hp22 hs22 (by norm_num)
  have hS22 : (-641082879/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-30713687/500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2148963861/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-296986007/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (832759/4194304) := rpow_mid 23 (by norm_num) rp303 rp304 h1 h2
  have hx23r : (179505476114781829397/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179547805286802281361/4096000000000000000) := imul_nn (179505476114781829397/4096000000000000000) (179547805286802281361/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6423013/1048576) (6434331/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (3139/512) (5659/1048576) (by norm_num) hx23
  have hc23r : (395035009/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2473099311/2500000000) := cos_encl2 _ (3139/512) (isub (395035009/400000000) (2473099311/2500000000) (imul_nn (4942032131/5000000000) (9884208207/10000000000) pt341.1 hd23.1 (by norm_num)) (imul_nx (-8189037/10000000000) (8189037/10000000000) pt341.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1570718927/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-366002447/2500000000) := sin_encl2 _ (3139/512) (iadd (-1570718927/10000000000) (-366002447/2500000000) (imul_py (-1517375407/10000000000) (-379338327/2500000000) pt341.2 hd23.1 (by norm_num)) (imul_px (-333397/62500000) (333397/62500000) pt341.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (395035009/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2473099311/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1570718927/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-366002447/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1936935173/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1964088163/10000000000) := imul_nn (1936935173/10000000000) (1964088163/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-77964683/2500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-7178331/250000000) := imul_px (-77964683/2500000000) (-7178331/250000000) hp23 hs23 (by norm_num)
  have hS23 : (130953883/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1349814423/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2460822593/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-70882531/400000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (804631/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3258733/16777216) := rpow_mid 24 (by norm_num) rp306 rp307 h1 h2
  have hx24r : (363883985520901267499/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181984896487265796709/4096000000000000000) := imul_nn (363883985520901267499/8192000000000000000) (181984896487265796709/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (458363/1048576) (469381/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (453/1024) (5509/1048576) (by norm_num) hx24
  have hc24r : (4507362859/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9059832793/10000000000) := cos_encl2 _ (453/1024) (isub (4507362859/5000000000) (9059832793/10000000000) (imul_nn (2259304223/2500000000) (9037341619/10000000000) pt342.1 hd24.1 (by norm_num)) (imul_px (-11245587/5000000000) (11245587/5000000000) pt342.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (52917521/125000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4328421387/10000000000) := sin_encl2 _ (453/1024) (iadd (52917521/125000000) (4328421387/10000000000) (imul_nn (535110249/1250000000) (171237643/400000000) pt342.2 hd24.1 (by norm_num)) (imul_px (-5935039/1250000000) (5935039/1250000000) pt342.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4507362859/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9059832793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (52917521/125000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4328421387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (216171973/1250000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (879871133/5000000000) := imul_nn (216171973/1250000000) (879871133/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (812131459/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (6725869/80000000) := imul_nn (812131459/10000000000) (6725869/80000000) hp24 hs24 (by norm_num)
  have hS24 : (2384145199/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3109556689/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-824345567/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-18626593/200000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3150983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1595429/8388608) := rpow_mid 25 (by norm_num) rp309 rp310 h1 h2
  have hx25r : (46069757883934493093/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (184322486359479216037/4096000000000000000) := imul_nn (46069757883934493093/1024000000000000000) (184322486359479216037/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1056645/1048576) (1068155/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (2075/2048) (5755/1048576) (by norm_num) hx25
  have hc25r : (5244970743/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5338190799/10000000000) := cos_encl2 _ (2075/2048) (isub (5244970743/10000000000) (5338190799/10000000000) (imul_nn (5291540921/10000000000) (5291620621/10000000000) pt343.1 hd25.1 (by norm_num)) (imul_px (-23285089/5000000000) (23285089/5000000000) pt343.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8456037481/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1064281287/1250000000) := sin_encl2 _ (2075/2048) (iadd (8456037481/10000000000) (1064281287/1250000000) (imul_nn (8485079989/10000000000) (2121301947/2500000000) pt343.2 hd25.1 (by norm_num)) (imul_px (-7260627/2500000000) (7260627/2500000000) pt343.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (5244970743/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5338190799/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8456037481/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (1064281287/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (123134357/1250000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (507635141/5000000000) := imul_nn (123134357/1250000000) (507635141/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (6203733/39062500) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1619324903/10000000000) := imul_nn (6203733/39062500) (1619324903/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (673844011/2000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4124826971/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-30267743/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (687995253/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3087427/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (48859/262144) := rpow_mid 26 (by norm_num) rp312 rp313 h1 h2
  have hx26r : (373048795506813465963/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (186568382056775603203/4096000000000000000) := imul_nn (373048795506813465963/8192000000000000000) (186568382056775603203/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1630993/1048576) (1642735/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3197/2048) (5871/1048576) (by norm_num) hx26
  have hc26r : (41621073/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (38399427/2500000000) := cos_encl2 _ (3197/2048) (isub (41621073/10000000000) (38399427/2500000000) (imul_nn (780869/80000000) (24402539/2500000000) pt344.1 hd26.1 (by norm_num)) (imul_px (-1749611/312500000) (1749611/312500000) pt344.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9998820341/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500017531/2500000000) := sin_encl2 _ (3197/2048) (iadd (9998820341/10000000000) (2500017531/2500000000) (imul_nn (9999366863/10000000000) (4999761801/5000000000) pt344.2 hd26.1 (by norm_num)) (imul_px (-273261/5000000000) (273261/5000000000) pt344.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (41621073/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (38399427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9998820341/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (2500017531/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (7659317/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (14313947/5000000000) := imul_nn (7659317/10000000000) (14313947/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (1840032809/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1863836007/10000000000) := imul_nn (1840032809/10000000000) (1863836007/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (844219843/2500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (830690973/2000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1779497323/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (127591563/500000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (378435/2097152) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (1533357/8388608) := rpow_mid 27 (by norm_num) rp315 rp316 h1 h2
  have hx27r : (47171253165065183077/1024000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (188729506458057428227/4096000000000000000) := imul_nn (47171253165065183077/1024000000000000000) (188729506458057428227/4096000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (17067/8192) (17157/8192) hx27r (by norm_num)
  have hd27 := dtrig _ (2139/1024) (45/8192) (by norm_num) hx27
  have hc27r : (-4999774001/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-490425269/1000000000) := cos_encl2 _ (2139/1024) (isub (-4999774001/10000000000) (-490425269/1000000000) (imul_py (-4952050703/10000000000) (-1237993997/2500000000) pt345.1 hd27.1 (by norm_num)) (imul_px (-23861649/5000000000) (23861649/5000000000) pt345.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8660427649/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (435748179/500000000) := sin_encl2 _ (2139/1024) (iadd (8660427649/10000000000) (435748179/500000000) (imul_nn (2171907519/2500000000) (8687761153/10000000000) pt345.2 hd27.1 (by norm_num)) (imul_nx (-27202427/10000000000) (27202427/10000000000) pt345.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-4999774001/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-490425269/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8660427649/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (435748179/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-913910683/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-13827837/156250000) := imul_px (-913910683/10000000000) (-13827837/156250000) hp27 hc27 (by norm_num)
  have hi27 : (1562790363/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1593011667/10000000000) := imul_nn (1562790363/10000000000) (1593011667/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (2462968689/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3268473297/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (1671143843/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4144842927/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (46419/262144) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3009743/16777216) := rpow_mid 28 (by norm_num) rp318 rp319 h1 h2
  have hx28r : (190767042105221183371/4096000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (23851503358276780419/512000000000000000) := imul_nn (190767042105221183371/4096000000000000000) (23851503358276780419/512000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (679387/262144) (682277/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (5319/2048) (1445/262144) (by norm_num) hx28
  have hc28r : (-1716560669/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2131393689/2500000000) := cos_encl2 _ (5319/2048) (isub (-1716560669/2000000000) (-2131393689/2500000000) (imul_py (-8554254031/10000000000) (-855412407/1000000000) pt346.1 hd28.1 (by norm_num)) (imul_px (-14274657/5000000000) (14274657/5000000000) pt346.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (5132028603/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1306603363/2500000000) := sin_encl2 _ (5319/2048) (iadd (5132028603/10000000000) (1306603363/2500000000) (imul_nn (1294795421/2500000000) (5179260371/10000000000) pt346.2 hd28.1 (by norm_num)) (imul_nx (-47153081/10000000000) (47153081/10000000000) pt346.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-1716560669/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2131393689/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (5132028603/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (1306603363/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-1539709109/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-150966131/1000000000) := imul_px (-1539709109/10000000000) (-150966131/1000000000) hp28 hc28 (by norm_num)
  have hi28 : (908751051/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (937590677/10000000000) := imul_nn (908751051/10000000000) (937590677/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (46162979/500000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (1758811987/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (4251038737/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (1270608401/2500000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2917145/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1477887/8388608) := rpow_mid 29 (by norm_num) rp348 rp349 h1 h2
  have hx29r : (48194000654689121309/1024000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (1542571688900536437/32768000000000000) := imul_nn (48194000654689121309/1024000000000000000) (1542571688900536437/32768000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (1615935/524288) (1621953/524288) hx29r (by norm_num)
  have hd29 := dtrig _ (1581/512) (3009/524288) (by norm_num) hx29
  have hc29r : (-9988664519/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2495584719/2500000000) := cos_encl2 _ (1581/512) (isub (-9988664519/10000000000) (-2495584719/2500000000) (imul_py (-4992791963/5000000000) (-9985419469/10000000000) pt347.1 hd29.1 (by norm_num)) (imul_px (-3080593/10000000000) (3080593/10000000000) pt347.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (239721989/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (148517897/2500000000) := sin_encl2 _ (1581/512) (iadd (239721989/5000000000) (148517897/2500000000) (imul_nn (268376681/5000000000) (134190551/2500000000) pt347.2 hd29.1 (by norm_num)) (imul_nx (-7163673/1250000000) (7163673/1250000000) pt347.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-9988664519/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-2495584719/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (239721989/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (148517897/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-1759781533/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1735683079/10000000000) := imul_px (-1759781533/10000000000) (-1735683079/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (83363509/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (104662261/10000000000) := imul_nn (83363509/10000000000) (104662261/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-836521953/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (5782227/2500000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (2167201123/5000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (1037419173/2000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (-2240613/2000000000) (405190321/10000000000) hM hS29 (by norm_num)
  have e2 := imul_nn (15145407799/2500000000) (4532297829/625000000) hT hI29 (by norm_num)
  have e3 := icmul (-51033664457/10000000000) (-50334809291/10000000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (4768381837/5000000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (11293573147/5000000000) := iadd (4768381837/5000000000) (11293573147/5000000000) (iadd (60570428131/10000000000) (14584391117/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5847382397/5000000000) (323347329/10000000000) hT hS29 (by norm_num)
  have f2 := imul_py (-62812489/250000000) (-2082544829/10000000000) hM hI29 (by norm_num)
  have f3 := icmul (2417541761/10000000000) (3035205569/10000000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (-6323712767/5000000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (52288141/1250000000) := isub (-6323712767/5000000000) (52288141/1250000000) (isub (-1922443993/2000000000) (2835846889/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (133/256) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (833941479/10000000000) (852394181/10000000000) hM hr29 (by norm_num)
  have u2 := imul_nn (582582911/5000000000) (1463201917/10000000000) hT hi29 (by norm_num)
  have hY := iadd (1999107301/10000000000) (1157798049/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4920428219/2000000000) (-24259518659/10000000000) hT hr29 (by norm_num)
  have v2 := imul_py (-50695783/10000000000) (-1001339/250000000) hM hi29 (by norm_num)
  have hYI := isub (-4912417507/2000000000) (-6052205719/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-2516479493/10000000000) (-77419281/312500000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1956983280779/10000000000) (-978011389449/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2183895111/5000000000) (5461025239/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (339503563947/10000000000) (344386303791/10000000000) hw hr29 (by norm_num)
  have g2 := imul_nn (36411431/10000000000) (2286253/400000000) hwi hi29 (by norm_num)
  have hZ := iadd (169769987689/5000000000) (86110865029/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-961021137/10000000000) (-379054979/5000000000) hwi hr29 (by norm_num)
  have g4 := imul_py (-20482229491/10000000000) (-16306092253/10000000000) hw hi29 (by norm_num)
  have hZI := isub (3836267779/2500000000) (19724119533/10000000000) g3 g4 (by norm_num)
  have hPR2 : (9354655209/10000000000) ≤ PRe2 29 σ t ∧ PRe2 29 σ t ≤ (11288686351/5000000000) := PRe2_encl 29 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-99783813/2000000000) ≤ PIm2 29 σ t ∧ PIm2 29 σ t ≤ (12756027401/10000000000) := PIm2_encl 29 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9354655209/10000000000)^2 ≤ PRe2 29 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 29 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 29 σ t (33/64) (133/256) (57263/4096) (1477887/8388608) (9354655209/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (114499/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (114499/8192) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp350 rp351 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39682329513517466083/4096000000000000000) := imul_nn (4959121503309465663/512000000000000000) (39682329513517466083/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1783941/524288) (1785211/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6971/2048) (635/524288) (by norm_num) hx2
  have hc2r : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9655032621/10000000000) := cos_encl2 _ (6971/2048) (isub (-37739527/39062500) (-9655032621/10000000000) (imul_py (-9658179309/10000000000) (-150908941/156250000) pt239.1 hd2.1 (by norm_num)) (imul_nx (-3139603/10000000000) (3139603/10000000000) pt239.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-322564281/1250000000) := sin_encl2 _ (6971/2048) (iadd (-2603911477/10000000000) (-322564281/1250000000) (imul_py (-1296106907/5000000000) (-2592211911/10000000000) pt239.2 hd2.1 (by norm_num)) (imul_nx (-11697663/10000000000) (11697663/10000000000) pt239.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9655032621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-322564281/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6739722321/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6717122343/10000000000) := imul_px (-6739722321/10000000000) (-6717122343/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-90824247/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-359058961/2000000000) := imul_px (-90824247/500000000) (-359058961/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3260277679/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3282877657/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-90824247/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-359058961/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp352 rp353 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125790008440311716501/8192000000000000000) := imul_nn (7860021619269325001/512000000000000000) (125790008440311716501/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (182779/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (1427/512) (123/65536) (by norm_num) hx3
  have hc3r : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4685864301/5000000000) := cos_encl2 _ (1427/512) (isub (-9384774301/10000000000) (-4685864301/5000000000) (imul_py (-9378259711/10000000000) (-1172280399/1250000000) pt242.1 hd3.1 (by norm_num)) (imul_px (-651459/1000000000) (651459/1000000000) pt242.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3488659579/10000000000) := sin_encl2 _ (1427/512) (iadd (863362661/2500000000) (3488659579/10000000000) (imul_nn (1735526027/5000000000) (3471058169/10000000000) pt242.2 hd3.1 (by norm_num)) (imul_nx (-1760141/1000000000) (1760141/1000000000) pt242.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4685864301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3488659579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2651639797/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-527322677/1000000000) := imul_px (-2651639797/5000000000) (-527322677/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (1943166427/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (61606893/312500000) := imul_nn (1943166427/10000000000) (61606893/312500000) hp3 hs3 (by norm_num)
  have hS3 : (-408600383/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1990349113/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (126681487/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (176125771/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp354 rp355 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7936465902698409461/409600000000000000) := imul_nn (9918243006625585011/512000000000000000) (7936465902698409461/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (547367/1048576) (552409/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (537/1024) (2521/1048576) (by norm_num) hx4
  have hc4r : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4334106381/5000000000) := cos_encl2 _ (537/1024) (isub (8644111671/10000000000) (4334106381/5000000000) (imul_nn (8656149707/10000000000) (4328087363/5000000000) pt245.1 hd4.1 (by norm_num)) (imul_px (-3009509/2500000000) (3009509/2500000000) pt245.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2513935109/5000000000) := sin_encl2 _ (537/1024) (iadd (4986233169/10000000000) (2513935109/5000000000) (imul_nn (5007044457/10000000000) (500705893/1000000000) pt245.2 hd4.1 (by norm_num)) (imul_px (-2601411/1250000000) (2601411/1250000000) pt245.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4334106381/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2513935109/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2091941091/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (843666281/2000000000) := imul_nn (2091941091/5000000000) (843666281/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (2413413073/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (97871261/400000000) := imul_nn (2413413073/10000000000) (97871261/400000000) hp4 hs4 (by norm_num)
  have hS4 : (2140880267/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (556995573/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15875591/62500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (81965853/312500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp356 rp357 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18427903153589392001/819200000000000000) := imul_nn (23029447089006186603/1024000000000000000) (18427903153589392001/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816511/1048576) (3822529/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1865/512) (3009/1048576) (by norm_num) hx5
  have hc5r : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8757278207/10000000000) := cos_encl2 _ (1865/512) (isub (-1098109899/1250000000) (-8757278207/10000000000) (imul_py (-8771096757/10000000000) (-4385530321/5000000000) pt248.1 hd5.1 (by norm_num)) (imul_nx (-2756487/2000000000) (2756487/2000000000) pt248.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1194428003/2500000000) := sin_encl2 _ (1865/512) (iadd (-193122839/400000000) (-1194428003/2500000000) (imul_py (-2401450691/5000000000) (-960576321/2000000000) pt248.2 hd5.1 (by norm_num)) (imul_nx (-25169593/10000000000) (25169593/10000000000) pt248.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8757278207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1194428003/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-95178571/250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-754278771/2000000000) := imul_px (-95178571/250000000) (-754278771/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1046181481/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-514390239/2500000000) := imul_px (-1046181481/5000000000) (-514390239/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-1666262573/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1543411563/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (223865799/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (28267317/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp358 rp359 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41030933493448994711/1638400000000000000) := imul_nn (25638286245170874389/1024000000000000000) (41030933493448994711/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3247443/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12679/2048) (1619/524288) (by norm_num) hx6
  have hc6r : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4980154527/5000000000) := cos_encl2 _ (12679/2048) (isub (9954571231/10000000000) (4980154527/5000000000) (imul_nn (2489354101/2500000000) (9957463881/10000000000) pt251.1 hd6.1 (by norm_num)) (imul_nx (-2845173/10000000000) (2845173/10000000000) pt251.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-178122353/2000000000) := sin_encl2 _ (12679/2048) (iadd (-190422681/2000000000) (-178122353/2000000000) (imul_py (-460682391/5000000000) (-230340097/2500000000) pt251.2 hd6.1 (by norm_num)) (imul_px (-30748623/10000000000) (30748623/10000000000) pt251.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4980154527/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-178122353/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3896806381/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3926441369/10000000000) := imul_nn (3896806381/10000000000) (3926441369/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-375331473/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-17431899/500000000) := imul_px (-375331473/10000000000) (-17431899/500000000) hp6 hs6 (by norm_num)
  have hS6 : (34852247/156250000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1191514903/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (579201/80000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5417709/250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp360 rp361 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55701191539196575449/2048000000000000000) := imul_nn (27844028322819109111/1024000000000000000) (55701191539196575449/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (539673/262144) (541415/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4223/2048) (871/262144) (by norm_num) hx7
  have hc7r : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4687655791/10000000000) := cos_encl2 _ (4223/2048) (isub (-4746276583/10000000000) (-4687655791/10000000000) (imul_py (-2358489603/5000000000) (-294809573/625000000) pt254.1 hd7.1 (by norm_num)) (imul_px (-29297377/10000000000) (29297377/10000000000) pt254.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2208318691/2500000000) := sin_encl2 _ (4223/2048) (iadd (8801880807/10000000000) (2208318691/2500000000) (imul_nn (8817553449/10000000000) (4408801061/5000000000) pt254.2 hd7.1 (by norm_num)) (imul_nx (-7836321/5000000000) (7836321/5000000000) pt254.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4687655791/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2208318691/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-17270241/100000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-338555203/2000000000) := imul_px (-17270241/100000000) (-338555203/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (3178478409/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1607078531/5000000000) := imul_nn (3178478409/10000000000) (1607078531/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (125879927/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (690253791/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1625439267/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1715432711/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp362 rp363 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238093977080901560773/8192000000000000000) := imul_nn (29754729019883394409/1024000000000000000) (238093977080901560773/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2061415/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8045/2048) (1895/524288) (by norm_num) hx8
  have hc8r : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1407343317/2000000000) := cos_encl2 _ (8045/2048) (isub (-221498167/312500000) (-1407343317/2000000000) (imul_py (-7062352031/10000000000) (-3531152949/5000000000) pt257.1 hd8.1 (by norm_num)) (imul_nx (-25589313/10000000000) (25589313/10000000000) pt257.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-705420027/1000000000) := sin_encl2 _ (8045/2048) (iadd (-7105299211/10000000000) (-705420027/1000000000) (imul_py (-110621451/156250000) (-7079726617/10000000000) pt257.2 hd8.1 (by norm_num)) (imul_nx (-25526347/10000000000) (25526347/10000000000) pt257.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1407343317/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-705420027/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-601557037/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2369510927/10000000000) := imul_px (-601557037/2500000000) (-2369510927/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2412120831/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2375398301/10000000000) := imul_px (-2412120831/10000000000) (-2375398301/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-47567711/250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-104953571/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (838757703/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1055467121/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp364 rp365 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251580016880521872389/8192000000000000000) := imul_nn (7860021619272644689/256000000000000000) (251580016880521872389/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (182533/32768) (182779/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (1427/256) (123/32768) (by norm_num) hx9
  have hc9r : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1522957849/2000000000) := cos_encl2 _ (1427/256) (isub (3782929679/5000000000) (1522957849/2000000000) (imul_nn (1897574391/2500000000) (7590351039/10000000000) pt260.1 hd9.1 (by norm_num)) (imul_nx (-12219103/5000000000) (12219103/5000000000) pt260.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6481959513/10000000000) := sin_encl2 _ (1427/256) (iadd (-6538988609/10000000000) (-6481959513/10000000000) (imul_py (-1302099399/2000000000) (-6510451127/10000000000) pt260.2 hd9.1 (by norm_num)) (imul_px (-14245807/5000000000) (14245807/5000000000) pt260.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1522957849/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6481959513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2395365239/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2431640007/10000000000) := imul_nn (2395365239/10000000000) (2431640007/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-522025817/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1026100259/5000000000) := imul_px (-522025817/2500000000) (-1026100259/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (492656799/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (752382871/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-249869113/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-996733397/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp366 rp367 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131821845281413703031/4096000000000000000) := imul_nn (3294769009563841099/102400000000000000) (131821845281413703031/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (796099/1048576) (804413/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1563/2048) (4157/1048576) (by norm_num) hx10
  have hc10r : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1450758813/2000000000) := cos_encl2 _ (1563/2048) (isub (1799732763/2500000000) (1450758813/2000000000) (imul_nn (1806583541/2500000000) (7226390953/10000000000) pt263.1 hd10.1 (by norm_num)) (imul_px (-3425389/1250000000) (3425389/1250000000) pt263.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3470451907/5000000000) := sin_encl2 _ (1563/2048) (iadd (860444067/1250000000) (3470451907/5000000000) (imul_nn (1382440203/2000000000) (1382451067/2000000000) pt263.2 hd10.1 (by norm_num)) (imul_px (-28648479/10000000000) (28648479/10000000000) pt263.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1450758813/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3470451907/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1078450737/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (137061089/625000000) := imul_nn (1078450737/5000000000) (137061089/625000000) hp10 hc10 (by norm_num)
  have hi10 : (1031204807/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (419676799/2000000000) := imul_nn (1031204807/5000000000) (419676799/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (2649558273/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (589072059/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (813064049/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (550825299/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp368 rp369 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274556610840242814237/8192000000000000000) := imul_nn (17155741729229241553/512000000000000000) (274556610840242814237/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2192717/1048576) (2201267/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4291/2048) (4275/1048576) (by norm_num) hx11
  have hc11r : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485882553/5000000000) := cos_encl2 _ (4291/2048) (isub (-157574633/312500000) (-2485882553/5000000000) (imul_py (-312943593/625000000) (-2503527937/5000000000) pt266.1 hd11.1 (by norm_num)) (imul_px (-2205673/625000000) (2205673/625000000) pt266.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8676566147/10000000000) := sin_encl2 _ (4291/2048) (iadd (2158916689/2500000000) (8676566147/10000000000) (imul_nn (8656080481/10000000000) (4328076211/5000000000) pt266.2 hd11.1 (by norm_num)) (imul_nx (-816549/400000000) (816549/400000000) pt266.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2485882553/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8676566147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1450776237/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-44284973/312500000) := imul_px (-1450776237/10000000000) (-44284973/312500000) hp11 hc11 (by norm_num)
  have hi11 : (1230726749/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2496387693/10000000000) := imul_nn (1230726749/5000000000) (2496387693/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (299695509/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1528241159/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3274517547/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3598038291/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp370 rp371 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284519326494178459607/8192000000000000000) := imul_nn (35556529251803084467/1024000000000000000) (284519326494178459607/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3467895/1048576) (3476873/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3391/1024) (4489/1048576) (by norm_num) hx12
  have hc12r : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4924317289/5000000000) := cos_encl2 _ (3391/1024) (isub (-4931602299/5000000000) (-4924317289/5000000000) (imul_py (-9855964747/10000000000) (-9855874429/10000000000) pt269.1 hd12.1 (by norm_num)) (imul_nx (-7239851/10000000000) (7239851/10000000000) pt269.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-824465993/5000000000) := sin_encl2 _ (3391/1024) (iadd (-1733335123/10000000000) (-824465993/5000000000) (imul_py (-211392663/1250000000) (-338225161/2000000000) pt269.2 hd12.1 (by norm_num)) (imul_nx (-42193819/10000000000) (42193819/10000000000) pt269.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4924317289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-824465993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2712375739/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-134110207/500000000) := imul_px (-2712375739/10000000000) (-134110207/500000000) hp12 hc12 (by norm_num)
  have hi12 : (-119166547/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-449074657/10000000000) := imul_px (-119166547/2500000000) (-449074657/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1513593703/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1153962981/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2797851359/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1574481817/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (553225/2097152) := rpow_mid 13 (by norm_num) rp372 rp373 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29368413648009077257/819200000000000000) := imul_nn (36701860355903711091/1024000000000000000) (29368413648009077257/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2320357/524288) (2325019/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9073/2048) (2331/524288) (by norm_num) hx13
  have hc13r : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2742090733/10000000000) := cos_encl2 _ (9073/2048) (isub (-2827521283/10000000000) (-2742090733/10000000000) (imul_py (-2784819771/10000000000) (-556958449/2000000000) pt272.1 hd13.1 (by norm_num)) (imul_nx (-5337689/1250000000) (5337689/1250000000) pt272.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-959193823/1000000000) := sin_encl2 _ (9073/2048) (iadd (-4808397971/5000000000) (-959193823/1000000000) (imul_py (-192088291/200000000) (-4802159811/5000000000) pt272.2 hd13.1 (by norm_num)) (imul_nx (-773837/625000000) (773837/625000000) pt272.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2742090733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-959193823/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-74589513/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-179036631/2500000000) := imul_px (-74589513/1000000000) (-179036631/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1268446907/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-626276981/2500000000) := imul_px (-1268446907/5000000000) (-626276981/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-2259488833/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-374021901/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (52191509/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (64385571/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4258639/16777216) := rpow_mid 14 (by norm_num) rp374 rp375 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37771178147964973481/1024000000000000000) := imul_nn (472028391618141311/12800000000000000) (37771178147964973481/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5736081/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5597/1024) (4753/1048576) (by norm_num) hx14
  have hc14r : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (343725699/500000000) := cos_encl2 _ (5597/1024) (isub (6808323931/10000000000) (343725699/500000000) (imul_nn (6841383813/10000000000) (3420727049/5000000000) pt275.1 hd14.1 (by norm_num)) (imul_nx (-16529941/5000000000) (16529941/5000000000) pt275.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3631185201/5000000000) := sin_encl2 _ (5597/1024) (iadd (-7324467411/10000000000) (-3631185201/5000000000) (imul_py (-7293456371/10000000000) (-3646690721/5000000000) pt275.2 hd14.1 (by norm_num)) (imul_px (-193819/62500000) (193819/62500000) pt275.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (343725699/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3631185201/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (342092507/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (6816367/39062500) := imul_nn (342092507/2000000000) (6816367/39062500) hp14 hc14 (by norm_num)
  have hi14 : (-1859203731/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-912266559/5000000000) := imul_px (-1859203731/10000000000) (-912266559/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-274513149/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-125119553/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-799123093/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-36896169/312500000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (513587/2097152) := rpow_mid 15 (by norm_num) rp376 rp377 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211207187406657441/32000000000000000) := imul_nn (38749490327558086739/1024000000000000000) (1211207187406657441/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (74369/524288) (79231/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (75/512) (2431/524288) (by norm_num) hx15
  have hc15r : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9899671221/10000000000) := cos_encl2 _ (75/512) (isub (9886029129/10000000000) (9899671221/10000000000) (imul_nn (9892797001/10000000000) (9892903349/10000000000) pt278.1 hd15.1 (by norm_num)) (imul_px (-26437/39062500) (26437/39062500) pt278.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1505481743/10000000000) := sin_encl2 _ (75/512) (iadd (1413723923/10000000000) (1505481743/10000000000) (imul_nn (1459594987/10000000000) (1459610679/10000000000) pt278.2 hd15.1 (by norm_num)) (imul_px (-5733883/1250000000) (5733883/1250000000) pt278.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9899671221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1505481743/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (299447971/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2424403403/10000000000) := imul_nn (299447971/1250000000) (2424403403/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (342573751/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (368688513/10000000000) := imul_nn (342573751/10000000000) (368688513/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (184655747/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (45985677/200000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-251134487/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-162397779/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (124163/524288) := rpow_mid 16 (by norm_num) rp378 rp379 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79364659026958790331/2048000000000000000) := imul_nn (19836486013257795089/512000000000000000) (79364659026958790331/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1104817/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (537/512) (5041/1048576) (by norm_num) hx16
  have hc16r : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5027545247/10000000000) := cos_encl2 _ (537/512) (isub (4944141487/10000000000) (5027545247/10000000000) (imul_nn (2492907279/5000000000) (311617011/625000000) pt281.1 hd16.1 (by norm_num)) (imul_px (-41673071/10000000000) (41673071/10000000000) pt281.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4346182417/5000000000) := sin_encl2 _ (537/512) (iadd (345773031/400000000) (4346182417/5000000000) (imul_nn (4334147609/5000000000) (8668395391/10000000000) pt281.2 hd16.1 (by norm_num)) (imul_px (-23969443/10000000000) (23969443/10000000000) pt281.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5027545247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4346182417/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (289567009/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (595316983/5000000000) := imul_nn (289567009/2500000000) (595316983/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (202511321/1000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (102927217/500000000) := imul_nn (202511321/1000000000) (102927217/500000000) hp16 hs16 (by norm_num)
  have hS16 : (1502412753/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (436239727/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (30777631/400000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (249311089/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3850025/16777216) := rpow_mid 17 (by norm_num) rp380 rp381 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324400094681195152389/8192000000000000000) := imul_nn (10135112435021736071/256000000000000000) (324400094681195152389/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (247879/131072) (249145/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3883/2048) (633/131072) (by norm_num) hx17
  have hc17r : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3149180801/10000000000) := cos_encl2 _ (3883/2048) (isub (-648148743/2000000000) (-3149180801/10000000000) (imul_py (-399372611/1250000000) (-798735907/2500000000) pt284.1 hd17.1 (by norm_num)) (imul_px (-45762827/10000000000) (45762827/10000000000) pt284.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1898259813/2000000000) := sin_encl2 _ (3883/2048) (iadd (4730164417/5000000000) (1898259813/2000000000) (imul_nn (9475758697/10000000000) (4737934601/5000000000) pt284.2 hd17.1 (by norm_num)) (imul_nx (-15429863/10000000000) (15429863/10000000000) pt284.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3149180801/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1898259813/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-148736767/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-357358531/5000000000) := imul_px (-148736767/2000000000) (-357358531/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (2147053109/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1089028677/5000000000) := imul_nn (2147053109/10000000000) (1089028677/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2261141671/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1387600377/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (729123471/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3424612799/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3737377/16777216) := rpow_mid 18 (by norm_num) rp382 rp383 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16547233795372773647/409600000000000000) := imul_nn (5169791185465345027/128000000000000000) (16547233795372773647/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2820541/1048576) (2830915/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5519/2048) (5187/1048576) (by norm_num) hx18
  have hc18r : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8996997411/10000000000) := cos_encl2 _ (5519/2048) (isub (-9039852601/10000000000) (-8996997411/10000000000) (imul_py (-9018480177/10000000000) (-1803673967/2000000000) pt287.1 hd18.1 (by norm_num)) (imul_px (-2671553/1250000000) (2671553/1250000000) pt287.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4365145941/10000000000) := sin_encl2 _ (5519/2048) (iadd (267241843/625000000) (4365145941/10000000000) (imul_nn (4320481283/10000000000) (2160267073/5000000000) pt287.2 hd18.1 (by norm_num)) (imul_nx (-8922359/2000000000) (8922359/2000000000) pt287.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8996997411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4365145941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-2013763023/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-990856057/5000000000) := imul_px (-2013763023/10000000000) (-990856057/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (941818917/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (48620093/500000000) := imul_nn (941818917/10000000000) (48620093/500000000) hp18 hs18 (by norm_num)
  have hS18 : (30922331/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (619913/7812500) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3858312801/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4397014659/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (56779/262144) := rpow_mid 19 (by norm_num) rp384 rp385 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42141914834460100583/1024000000000000000) := imul_nn (42131977352879125191/1024000000000000000) (42141914834460100583/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1806319/524288) (1811473/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3533/1024) (2577/524288) (by norm_num) hx19
  have hc19r : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2378136271/2500000000) := cos_encl2 _ (3533/1024) (isub (-9542518043/10000000000) (-2378136271/2500000000) (imul_py (-952758911/1000000000) (-9527474017/10000000000) pt290.1 hd19.1 (by norm_num)) (imul_nx (-14928933/10000000000) (14928933/10000000000) pt290.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990408989/10000000000) := sin_encl2 _ (3533/1024) (iadd (-1542053203/5000000000) (-2990408989/10000000000) (imul_py (-3037276043/10000000000) (-379654919/1250000000) pt290.2 hd19.1 (by norm_num)) (imul_nx (-46830363/10000000000) (46830363/10000000000) pt290.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2378136271/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2990408989/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-516714699/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2036802061/10000000000) := imul_px (-516714699/2500000000) (-2036802061/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-66800109/1000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-640298799/10000000000) := imul_px (-66800109/1000000000) (-640298799/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-454870037/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1243313421/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3190311711/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (187835793/500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1769149/8388608) := rpow_mid 20 (by norm_num) rp386 rp387 h1 h2
  have hx20r : (42865933102270578141/1024000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343008349589761006613/8192000000000000000) := imul_nn (42865933102270578141/1024000000000000000) (343008349589761006613/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2182061/524288) (2187347/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4267/1024) (2643/524288) (by norm_num) hx20
  have hc20r : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-643051253/1250000000) := cos_encl2 _ (4267/1024) (isub (-5230671223/10000000000) (-643051253/1250000000) (imul_py (-2593786791/5000000000) (-1037501533/2000000000) pt293.1 hd20.1 (by norm_num)) (imul_nx (-43097641/10000000000) (43097641/10000000000) pt293.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8522955363/10000000000) := sin_encl2 _ (4267/1024) (iadd (-8575366383/10000000000) (-8522955363/10000000000) (imul_py (-8549215189/10000000000) (-8549106557/10000000000) pt293.2 hd20.1 (by norm_num)) (imul_nx (-13075597/5000000000) (13075597/5000000000) pt293.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-643051253/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8522955363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1103143307/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-42893089/400000000) := imul_px (-1103143307/10000000000) (-42893089/400000000) hp20 hc20 (by norm_num)
  have hi20 : (-452134039/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1776568553/10000000000) := imul_px (-452134039/2500000000) (-1776568553/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-584524691/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1157820323/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (276355111/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1980147307/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3449737/16777216) := rpow_mid 21 (by norm_num) rp388 rp389 h1 h2
  have hx21r : (43564071561370980629/1024000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2178717341231230723/51200000000000000) := imul_nn (43564071561370980629/1024000000000000000) (2178717341231230723/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5079221/1048576) (5090123/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9931/2048) (5451/1048576) (by norm_num) hx21
  have hc21r : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (176820527/1250000000) := cos_encl2 _ (9931/2048) (isub (1311546599/10000000000) (176820527/1250000000) (imul_nn (681523099/5000000000) (1363064617/10000000000) pt296.1 hd21.1 (by norm_num)) (imul_nx (-51499599/10000000000) (51499599/10000000000) pt296.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2474861867/2500000000) := sin_encl2 _ (9931/2048) (iadd (-1982750611/2000000000) (-2474861867/2500000000) (imul_py (-1238333399/1250000000) (-9906533331/10000000000) pt296.2 hd21.1 (by norm_num)) (imul_px (-7085863/10000000000) (7085863/10000000000) pt296.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (176820527/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2474861867/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (133246009/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (72715797/2500000000) := imul_nn (133246009/5000000000) (72715797/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-1019234679/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-502865041/2500000000) := imul_px (-1019234679/5000000000) (-502865041/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-2656131437/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1012388729/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-656693803/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-31312857/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3367361/16777216) := rpow_mid 22 (by norm_num) rp390 rp391 h1 h2
  have hx22r : (44229726465090650257/1024000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353921269867176529287/8192000000000000000) := imul_nn (44229726465090650257/1024000000000000000) (353921269867176529287/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5760741/1048576) (5771547/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5631/1024) (5403/1048576) (by norm_num) hx22
  have hc22r : (70433203/100000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7116194359/10000000000) := cos_encl2 _ (5631/1024) (isub (70433203/100000000) (7116194359/10000000000) (imul_nn (55310237/78125000) (7079804323/10000000000) pt299.1 hd22.1 (by norm_num)) (imul_nx (-9097509/2500000000) (9097509/2500000000) pt299.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7098800619/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3512873307/5000000000) := sin_encl2 _ (5631/1024) (iadd (-7098800619/10000000000) (-3512873307/5000000000) (imul_py (-3531160247/5000000000) (-7062226739/10000000000) pt299.2 hd22.1 (by norm_num)) (imul_px (-291841/80000000) (291841/80000000) pt299.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (70433203/100000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7116194359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7098800619/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3512873307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1396698839/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (285658781/2000000000) := imul_nn (1396698839/10000000000) (285658781/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-712401401/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1393213957/10000000000) := imul_px (-712401401/5000000000) (-1393213957/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-629716299/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-596483553/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-416299321/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-712263407/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1645243/8388608) := rpow_mid 23 (by norm_num) rp392 rp393 h1 h2
  have hx23r : (22432893367858349827/512000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359010952229774451453/8192000000000000000) := imul_nn (22432893367858349827/512000000000000000) (359010952229774451453/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6411789/1048576) (6423027/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (6267/1024) (5619/1048576) (by norm_num) hx23
  have hc23r : (4929248489/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9876037953/10000000000) := cos_encl2 _ (6267/1024) (isub (4929248489/5000000000) (9876037953/10000000000) (imul_nn (2466799157/2500000000) (9867338303/10000000000) pt302.1 hd23.1 (by norm_num)) (imul_nx (-173993/200000000) (173993/200000000) pt302.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-838169951/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1570564457/10000000000) := sin_encl2 _ (6267/1024) (iadd (-838169951/5000000000) (-1570564457/10000000000) (imul_py (-324692767/2000000000) (-405860131/2500000000) pt302.2 hd23.1 (by norm_num)) (imul_px (-52876067/10000000000) (52876067/10000000000) pt302.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4929248489/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9876037953/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-838169951/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1570564457/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (954994709/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1936970033/10000000000) := imul_nn (954994709/5000000000) (1936970033/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-32877761/1000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-304281829/10000000000) := imul_px (-32877761/1000000000) (-304281829/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (32527841/500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (16756081/125000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-482054843/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1728808643/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3178815/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3218529/16777216) := rpow_mid 24 (by norm_num) rp394 rp395 h1 h2
  have hx24r : (45474772258435237309/1024000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (363883985521112174657/8192000000000000000) := imul_nn (45474772258435237309/1024000000000000000) (363883985521112174657/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (111845/262144) (114715/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (885/2048) (1435/262144) (by norm_num) hx24
  have hc24r : (9057700297/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (227592197/250000000) := cos_encl2 _ (885/2048) (isub (9057700297/10000000000) (227592197/250000000) (imul_nn (454031303/500000000) (9080762117/10000000000) pt305.1 hd24.1 (by norm_num)) (imul_px (-22925763/10000000000) (22925763/10000000000) pt305.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4138277927/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4237758507/10000000000) := sin_encl2 _ (885/2048) (iadd (4138277927/10000000000) (4237758507/10000000000) (imul_nn (2093993421/5000000000) (523506199/1250000000) pt305.2 hd24.1 (by norm_num)) (imul_px (-9941783/2000000000) (9941783/2000000000) pt305.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9057700297/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (227592197/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4138277927/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4237758507/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (214522731/1250000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (436611227/2500000000) := imul_nn (214522731/1250000000) (436611227/2500000000) hp24 hc24 (by norm_num)
  have hi24 : (78408837/1000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (203242133/2500000000) := imul_nn (78408837/1000000000) (203242133/2500000000) hp24 hs24 (by norm_num)
  have hS24 : (591684667/2500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (771732847/2500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-325237169/2000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-915840111/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3111611/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (787747/4194304) := rpow_mid 25 (by norm_num) rp396 rp397 h1 h2
  have hx25r : (5757361772253195763/128000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368558063071686966401/8192000000000000000) := imul_nn (5757361772253195763/128000000000000000) (368558063071686966401/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1045521/1048576) (1056751/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (2053/2048) (5615/1048576) (by norm_num) hx25
  have hc25r : (1067451161/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5427593527/10000000000) := cos_encl2 _ (2053/2048) (isub (1067451161/2000000000) (5427593527/10000000000) (imul_nn (33639913/62500000) (1345615813/2500000000) pt308.1 hd25.1 (by norm_num)) (imul_px (-1805211/400000000) (1805211/400000000) pt308.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1679786489/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1057087273/1250000000) := sin_encl2 _ (2053/2048) (iadd (1679786489/2000000000) (1057087273/1250000000) (imul_nn (8427754897/10000000000) (2106968933/2500000000) pt308.2 hd25.1 (by norm_num)) (imul_px (-7205613/2500000000) (7205613/2500000000) pt308.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1067451161/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5427593527/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1679786489/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (1057087273/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (7733453/78125000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (127421931/1250000000) := imul_nn (7733453/78125000) (127421931/1250000000) hp25 hc25 (by norm_num)
  have hi25 : (778860169/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (794141129/5000000000) := imul_nn (778860169/5000000000) (794141129/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (839155163/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (1026576709/2500000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-68465507/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (672442147/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1524191/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (385929/2097152) := rpow_mid 26 (by norm_num) rp398 rp399 h1 h2
  have hx26r : (46620103362535863933/1024000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373048795507024602119/8192000000000000000) := imul_nn (46620103362535863933/1024000000000000000) (373048795507024602119/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1619725/1048576) (1631475/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3175/2048) (5875/1048576) (by norm_num) hx26
  have hc26r : (148999407/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (130517903/5000000000) := cos_encl2 _ (3175/2048) (isub (148999407/10000000000) (130517903/5000000000) (imul_nn (205015997/10000000000) (12813701/625000000) pt311.1 hd26.1 (by norm_num)) (imul_px (-5601659/1000000000) (5601659/1000000000) pt311.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9996592519/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4999523413/5000000000) := sin_encl2 _ (3175/2048) (iadd (9996592519/10000000000) (4999523413/5000000000) (imul_nn (9997741209/10000000000) (1249737267/1250000000) pt311.2 hd26.1 (by norm_num)) (imul_px (-114869/1000000000) (114869/1000000000) pt311.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (148999407/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (130517903/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9996592519/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (4999523413/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (27072853/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (4803719/1000000000) := imul_nn (27072853/10000000000) (4803719/1000000000) hp26 hc26 (by norm_num)
  have hi26 : (181635813/1000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1840077469/10000000000) := imul_nn (181635813/1000000000) (1840077469/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (676738701/2000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (2077172013/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1747892623/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (39258119/156250000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2988753/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3027485/16777216) := rpow_mid 27 (by norm_num) rp400 rp401 h1 h2
  have hx27r : (5895016214455302707/128000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (377370025320732715271/8192000000000000000) := imul_nn (5895016214455302707/128000000000000000) (377370025320732715271/8192000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (1086593/524288) (1092479/524288) hx27r (by norm_num)
  have hd27 := dtrig _ (133/64) (2943/524288) (by norm_num) hx27
  have hc27r : (-1226876063/2500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-961860329/2000000000) := cos_encl2 _ (133/64) (isub (-1226876063/2500000000) (-961860329/2000000000) (imul_py (-4858441221/10000000000) (-1214591169/2500000000) pt314.1 hd27.1 (by norm_num)) (imul_px (-49063031/10000000000) (49063031/10000000000) pt314.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8713045007/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (273991461/312500000) := sin_encl2 _ (133/64) (iadd (8713045007/10000000000) (273991461/312500000) (imul_nn (8740317027/10000000000) (2185113683/2500000000) pt314.2 hd27.1 (by norm_num)) (imul_nx (-1363601/500000000) (1363601/500000000) pt314.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-1226876063/2500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-961860329/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8713045007/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (273991461/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-442784891/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-21418653/250000000) := imul_px (-442784891/5000000000) (-21418653/250000000) hp27 hc27 (by norm_num)
  have hi27 : (1552172863/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1582155301/10000000000) := imul_nn (1552172863/10000000000) (1582155301/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (2498123723/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (1648798953/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (1650032743/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4094674917/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2932397/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2970821/16777216) := rpow_mid 28 (by norm_num) rp402 rp403 h1 h2
  have hx28r : (23840257168041728861/512000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (47691760526331716487/1024000000000000000) := imul_nn (23840257168041728861/512000000000000000) (47691760526331716487/1024000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (676515/262144) (679517/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (5297/2048) (1501/262144) (by norm_num) hx28
  have hc28r : (-4264152561/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8467805493/10000000000) := cos_encl2 _ (5297/2048) (isub (-4264152561/5000000000) (-8467805493/10000000000) (imul_py (-4249062481/5000000000) (-8497985653/10000000000) pt317.1 hd28.1 (by norm_num)) (imul_px (-94313/31250000) (94313/31250000) pt317.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (2611052847/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5319510257/10000000000) := sin_encl2 _ (5297/2048) (iadd (2611052847/5000000000) (5319510257/10000000000) (imul_nn (5270764773/10000000000) (2635425589/5000000000) pt317.2 hd28.1 (by norm_num)) (imul_nx (-48659079/10000000000) (48659079/10000000000) pt317.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-4264152561/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-8467805493/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (2611052847/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (5319510257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-1510147331/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-46251281/312500000) := imul_px (-1510147331/10000000000) (-46251281/312500000) hp28 hc28 (by norm_num)
  have hi28 : (228185759/2500000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (188390169/2000000000) := imul_nn (228185759/2500000000) (188390169/2000000000) hp28 hs28 (by norm_num)
  have hS28 : (123497049/1250000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (908778457/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (2106404261/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (2518312881/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have e1 := imul_py (-873279299/10000000000) (-470832499/10000000000) hM hS28 (by norm_num)
  have e2 := imul_nn (11773647879/2000000000) (3519827961/500000000) hT hI28 (by norm_num)
  have e3 := icmul (-10571031317/2500000000) (-323758967/78125000) (((28:ℕ)):ℝ) (by positivity) hr28 (by norm_num)
  have hPR : (3927708707/2500000000) ≤ PRe 28 σ t ∧ PRe 28 σ t ≤ (5696915789/2000000000) := iadd (3927708707/2500000000) (5696915789/2000000000) (iadd (1812342503/312500000) (69925726721/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (13805619329/10000000000) (3175482927/1250000000) hT hS28 (by norm_num)
  have f2 := imul_py (-483988257/2000000000) (-2007666561/10000000000) hM hI28 (by norm_num)
  have f3 := icmul (1597300313/625000000) (1318731183/500000000) (((28:ℕ)):ℝ) (by positivity) hi28 (by norm_num)
  have hPI : (-1056133777/1000000000) ≤ PIm 28 σ t ∧ PIm 28 σ t ≤ (2266999693/10000000000) := isub (-1056133777/1000000000) (2266999693/10000000000) (isub (1581328589/1000000000) (27823804701/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (133/256) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (5/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (141066407/2000000000) (725578601/10000000000) hM hr28 (by norm_num)
  have u2 := imul_nn (12754336037/10000000000) (1316557981/1000000000) hT hi28 (by norm_num)
  have hY := iadd (1682458509/1250000000) (13891158411/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-21107221589/10000000000) (-20681549369/10000000000) hT hr28 (by norm_num)
  have v2 := imul_py (-226288973/5000000000) (-434979103/10000000000) hM hi28 (by norm_num)
  have hYI := isub (-10336121243/5000000000) (-20228971423/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1257476807/5000000000) (-2475891113/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1956060315521/10000000000) (-977550015449/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (5458450317/10000000000) (3275842667/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (144681409459/5000000000) (73848481619/2500000000) hw hr28 (by norm_num)
  have g2 := imul_nn (498216251/10000000000) (308568277/5000000000) hwi hi28 (by norm_num)
  have hZ := iadd (289861035169/10000000000) (29601106303/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-989401013/10000000000) (-403936511/5000000000) hwi hr28 (by norm_num)
  have g4 := imul_py (-46062816677/2500000000) (-44612598447/2500000000) hw hi28 (by norm_num)
  have hZI := isub (7098439711/400000000) (91721696843/5000000000) g3 g4 (by norm_num)
  have hPR2 : (4813968637/5000000000) ≤ PRe2 28 σ t ∧ PRe2 28 σ t ≤ (2829466277/1250000000) := PRe2_encl 28 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (81305657/10000000000) ≤ PIm2 28 σ t ∧ PIm2 28 σ t ≤ (6574541709/5000000000) := PIm2_encl 28 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4813968637/5000000000)^2 ≤ PRe2 28 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (81305657/10000000000)^2 ≤ PIm2 28 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 28 σ t (133/256) (67/128) (114499/8192) (2970821/16777216) (4813968637/5000000000) (81305657/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp28.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (114499/8192) ≤ t) (h4 : t ≤ (57263/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114499/8192) ≤ t ∧ t ≤ (57263/4096) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp350 rp351 h1 h2
  have hx2r : (39682329513413271993/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19845843500227518671/2048000000000000000) := imul_nn (39682329513413271993/4096000000000000000) (19845843500227518671/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1785139/524288) (1786573/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (109/32) (717/524288) (by norm_num) hx2
  have hc2r : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9648235589/10000000000) := cos_encl2 _ (109/32) (isub (-603462447/625000000) (-9648235589/10000000000) (imul_py (-2412955471/2500000000) (-9651812857/10000000000) pt320.1 hd2.1 (by norm_num)) (imul_nx (-894317/2500000000) (894317/2500000000) pt320.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2602583623/10000000000) := sin_encl2 _ (109/32) (iadd (-2628985137/10000000000) (-2602583623/10000000000) (imul_py (-653946401/2500000000) (-653945789/2500000000) pt320.2 hd2.1 (by norm_num)) (imul_nx (-13199533/10000000000) (13199533/10000000000) pt320.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9648235589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2602583623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1347118541/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3356196783/5000000000) := imul_px (-1347118541/2000000000) (-3356196783/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-183397629/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-362129747/2000000000) := imul_px (-183397629/1000000000) (-362129747/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (652881459/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1643803217/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-183397629/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-362129747/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp352 rp353 h1 h2
  have hx3r : (62895004220051606911/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62909835486052889737/4096000000000000000) := imul_nn (62895004220051606911/4096000000000000000) (62909835486052889737/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1462017/524288) (1464063/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5715/2048) (1023/524288) (by norm_num) hx3
  have hc3r : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1172917599/1250000000) := cos_encl2 _ (5715/2048) (isub (-9396779081/10000000000) (-1172917599/1250000000) (imul_py (-75120551/80000000) (-4695025499/5000000000) pt321.1 hd3.1 (by norm_num)) (imul_px (-3355103/5000000000) (3355103/5000000000) pt321.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1728652713/5000000000) := sin_encl2 _ (5715/2048) (iadd (171032737/500000000) (1728652713/5000000000) (imul_nn (3438976809/10000000000) (3438983357/10000000000) pt321.2 hd3.1 (by norm_num)) (imul_nx (-18322069/10000000000) (18322069/10000000000) pt321.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1172917599/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1728652713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5310063423/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2639880323/5000000000) := imul_px (-5310063423/10000000000) (-2639880323/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1924713029/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1953702533/10000000000) := imul_nn (1924713029/10000000000) (1953702533/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-31963377/156250000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-498038553/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (90736739/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (71526899/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp354 rp355 h1 h2
  have hx4r : (79364659026879786021/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3969168700042961257/204800000000000000) := imul_nn (79364659026879786021/4096000000000000000) (3969168700042961257/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (138009/262144) (139239/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (1083/2048) (615/262144) (by norm_num) hx4
  have hc4r : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (432296171/500000000) := cos_encl2 _ (1083/2048) (isub (862222789/1000000000) (432296171/500000000) (imul_nn (4317031887/5000000000) (539630471/625000000) pt322.1 hd4.1 (by norm_num)) (imul_px (-2958971/2500000000) (2958971/2500000000) pt322.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1013061239/2000000000) := sin_encl2 _ (1083/2048) (iadd (10049561/20000000) (1013061239/2000000000) (imul_nn (1009007281/2000000000) (504505029/1000000000) pt322.2 hd4.1 (by norm_num)) (imul_px (-4051181/2000000000) (4051181/2000000000) pt322.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (432296171/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1013061239/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4173290097/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4207484437/10000000000) := imul_nn (4173290097/10000000000) (4207484437/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (243207057/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2464999509/10000000000) := imul_nn (243207057/1000000000) (2464999509/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2127633969/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (88613209/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2522807309/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2608053307/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp356 rp357 h1 h2
  have hx5r : (184279031535685188333/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9216124317976483237/409600000000000000) := imul_nn (184279031535685188333/8192000000000000000) (9216124317976483237/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3822213/1048576) (3828091/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7471/2048) (2939/1048576) (by norm_num) hx5
  have hc5r : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2182886381/2500000000) := cos_encl2 _ (7471/2048) (isub (-4379383593/5000000000) (-2182886381/2500000000) (imul_py (-8745173531/10000000000) (-8745139179/10000000000) pt323.1 hd5.1 (by norm_num)) (imul_nx (-2718731/2000000000) (2718731/2000000000) pt323.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-150794119/312500000) := sin_encl2 _ (7471/2048) (iadd (-243722683/500000000) (-150794119/312500000) (imul_py (-242497113/500000000) (-606240401/1250000000) pt323.2 hd5.1 (by norm_num)) (imul_nx (-122557/50000000) (122557/50000000) pt323.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2182886381/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-150794119/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1897913281/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-470038983/1250000000) := imul_px (-1897913281/5000000000) (-470038983/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-528116009/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1039051633/5000000000) := imul_px (-528116009/2500000000) (-1039051633/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1668192593/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1544981639/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (410343273/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (529950041/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp358 rp359 h1 h2
  have hx6r : (205154667467036127379/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20520304497291415507/819200000000000000) := imul_nn (205154667467036127379/8192000000000000000) (20520304497291415507/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6494603/1048576) (6500981/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12691/2048) (3189/1048576) (by norm_num) hx6
  have hc6r : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9965316171/10000000000) := cos_encl2 _ (12691/2048) (isub (4980010419/5000000000) (9965316171/10000000000) (imul_nn (9962645467/10000000000) (4981345771/5000000000) pt324.1 hd6.1 (by norm_num)) (imul_nx (-2624629/10000000000) (2624629/10000000000) pt324.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832701583/10000000000) := sin_encl2 _ (12691/2048) (iadd (-446651997/5000000000) (-832701583/10000000000) (imul_py (-172600957/2000000000) (-107875099/1250000000) pt324.2 hd6.1 (by norm_num)) (imul_px (-30299209/10000000000) (30299209/10000000000) pt324.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9965316171/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-832701583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3898939679/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3928415219/10000000000) := imul_nn (3898939679/10000000000) (3928415219/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-176074143/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-325968519/10000000000) := imul_px (-176074143/5000000000) (-325968519/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1115373543/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (119171679/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (58194987/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (101990761/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp360 rp361 h1 h2
  have hx7r : (222804766156577341121/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27857163216351352413/1024000000000000000) := imul_nn (222804766156577341121/8192000000000000000) (27857163216351352413/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2165417/1048576) (2172247/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1059/512) (3415/1048576) (by norm_num) hx7
  have hc7r : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4744210539/10000000000) := cos_encl2 _ (1059/512) (isub (-4801473963/10000000000) (-4744210539/10000000000) (imul_py (-1193213727/2500000000) (-2386414797/5000000000) pt325.1 hd7.1 (by norm_num)) (imul_px (-5723811/2000000000) (5723811/2000000000) pt325.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4401513571/5000000000) := sin_encl2 _ (1059/512) (iadd (8771892089/10000000000) (4401513571/5000000000) (imul_nn (8787436313/10000000000) (4393741459/5000000000) pt325.2 hd7.1 (by norm_num)) (imul_nx (-485757/312500000) (485757/312500000) pt325.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4744210539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4401513571/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1747108729/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1713198701/10000000000) := imul_px (-1747108729/10000000000) (-1713198701/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3167649077/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3203150883/10000000000) := imul_nn (3167649077/10000000000) (3203150883/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (483638357/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (670234879/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (100807627/312500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (681426481/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp362 rp363 h1 h2
  have hx8r : (238093977080692485599/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119075061001263470201/4096000000000000000) := imul_nn (238093977080692485599/8192000000000000000) (119075061001263470201/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1030609/262144) (1032495/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8059/2048) (943/262144) (by norm_num) hx8
  have hc8r : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6988104277/10000000000) := cos_encl2 _ (8059/2048) (isub (-7039431363/10000000000) (-6988104277/10000000000) (imul_py (-7013790511/10000000000) (-7013745129/10000000000) pt326.1 hd8.1 (by norm_num)) (imul_nx (-6410213/2500000000) (6410213/2500000000) pt326.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3551304161/5000000000) := sin_encl2 _ (8059/2048) (iadd (-1788278823/2500000000) (-3551304161/5000000000) (imul_py (-7127884867/10000000000) (-7127838747/10000000000) pt326.2 hd8.1 (by norm_num)) (imul_nx (-1009217/400000000) (1009217/400000000) pt326.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6988104277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3551304161/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-477951977/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2353141447/10000000000) := imul_px (-477951977/2000000000) (-2353141447/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2428353527/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1195849501/5000000000) := imul_px (-2428353527/10000000000) (-1195849501/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-238265191/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-210363321/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (797490537/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1015433403/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp364 rp365 h1 h2
  have hx9r : (62895004220078170679/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125819670972054987193/4096000000000000000) := imul_nn (62895004220078170679/2048000000000000000) (125819670972054987193/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5848649/1048576) (5856695/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11431/2048) (4023/1048576) (by norm_num) hx9
  have hc9r : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (30650383/40000000) := cos_encl2 _ (11431/2048) (isub (7613010693/10000000000) (30650383/40000000) (imul_nn (3818887557/5000000000) (7637831329/10000000000) pt327.1 hd9.1 (by norm_num)) (imul_nx (-24764421/10000000000) (24764421/10000000000) pt327.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3212689211/5000000000) := sin_encl2 _ (11431/2048) (iadd (-6484033023/10000000000) (-3212689211/5000000000) (imul_py (-1613682369/2500000000) (-6454681969/10000000000) pt327.2 hd9.1 (by norm_num)) (imul_px (-29303547/10000000000) (29303547/10000000000) pt327.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (30650383/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3212689211/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (7532167/31250000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2446906117/10000000000) := imul_nn (7532167/31250000) (2446906117/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2070554233/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2034286839/10000000000) := imul_px (-2070554233/10000000000) (-2034286839/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (63021489/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (763999549/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-79566481/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-254713359/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp366 rp367 h1 h2
  have hx10r : (26364369056261810189/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65926465090084567347/2048000000000000000) := imul_nn (26364369056261810189/819200000000000000) (65926465090084567347/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (402201/524288) (406247/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1579/2048) (2023/524288) (by norm_num) hx10
  have hc10r : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7199057397/10000000000) := cos_encl2 _ (1579/2048) (isub (1786306791/2500000000) (7199057397/10000000000) (imul_nn (56032153/78125000) (7172168977/10000000000) pt328.1 hd10.1 (by norm_num)) (imul_px (-1344421/500000000) (1344421/500000000) pt328.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1399234857/2000000000) := sin_encl2 _ (1579/2048) (iadd (1735193457/2500000000) (1399234857/2000000000) (imul_nn (3484224059/5000000000) (1393699999/2000000000) pt328.2 hd10.1 (by norm_num)) (imul_px (-2767429/1000000000) (2767429/1000000000) pt328.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7199057397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1399234857/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (214081103/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (544107339/2500000000) := imul_nn (214081103/1000000000) (544107339/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1039776961/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2115093443/10000000000) := imul_nn (1039776961/5000000000) (2115093443/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1322491471/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (588085781/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (403245113/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1096240007/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp368 rp369 h1 h2
  have hx11r : (137278305420016697783/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137310677006304197169/4096000000000000000) := imul_nn (137278305420016697783/4096000000000000000) (137310677006304197169/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1100407/524288) (1104777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4307/2048) (2185/524288) (by norm_num) hx11
  have hc11r : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1007723047/2000000000) := cos_encl2 _ (4307/2048) (isub (-5110481069/10000000000) (-1007723047/2000000000) (imul_py (-5074570187/10000000000) (-5074526117/10000000000) pt329.1 hd11.1 (by norm_num)) (imul_px (-17955441/5000000000) (17955441/5000000000) pt329.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2159479817/2500000000) := sin_encl2 _ (4307/2048) (iadd (2148886829/2500000000) (2159479817/2500000000) (imul_nn (2154173969/2500000000) (2154192677/2500000000) pt329.2 hd11.1 (by norm_num)) (imul_nx (-264357/125000000) (264357/125000000) pt329.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1007723047/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2159479817/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-294073527/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-179521707/1250000000) := imul_px (-294073527/2000000000) (-179521707/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (2450018117/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (621317091/2500000000) := imul_nn (2450018117/10000000000) (621317091/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1174615307/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1504255249/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3256508343/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3581508371/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp370 rp371 h1 h2
  have hx12r : (284519326493968926437/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142293209486861379859/4096000000000000000) := imul_nn (284519326493968926437/8192000000000000000) (142293209486861379859/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1738035/524288) (1742541/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3399/1024) (2253/524288) (by norm_num) hx12
  have hc12r : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2458690813/2500000000) := cos_encl2 _ (3399/1024) (isub (-9850049993/10000000000) (-2458690813/2500000000) (imul_py (-4921226031/5000000000) (-9842361183/10000000000) pt330.1 hd12.1 (by norm_num)) (imul_nx (-7597931/10000000000) (7597931/10000000000) pt330.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-13482631/78125000) := sin_encl2 _ (3399/1024) (iadd (-1810384177/10000000000) (-13482631/78125000) (imul_py (-442022159/2500000000) (-1768072309/10000000000) pt330.2 hd12.1 (by norm_num)) (imul_nx (-42295541/10000000000) (42295541/10000000000) pt330.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2458690813/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-13482631/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-270875823/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-535685277/2000000000) := imul_px (-270875823/1000000000) (-535685277/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-99570927/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-58750347/1250000000) := imul_px (-99570927/2000000000) (-58750347/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-1534142923/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-2293303/19531250) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (689663427/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (622301119/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (553225/2097152) := rpow_mid 13 (by norm_num) rp372 rp373 h1 h2
  have hx13r : (293684136479881124901/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14687669505637112909/409600000000000000) := imul_nn (293684136479881124901/8192000000000000000) (14687669505637112909/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4649579/1048576) (4658581/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4545/1024) (4501/1048576) (by norm_num) hx13
  have hc13r : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16647819/62500000) := cos_encl2 _ (4545/1024) (isub (-1373162621/5000000000) (-16647819/62500000) (imul_py (-1352500301/5000000000) (-8453049/31250000) pt331.1 hd13.1 (by norm_num)) (imul_nx (-258279/62500000) (258279/62500000) pt331.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9615499703/10000000000) := sin_encl2 _ (4545/1024) (iadd (-9638810763/10000000000) (-9615499703/10000000000) (imul_py (-481359979/500000000) (-4813555443/5000000000) pt331.2 hd13.1 (by norm_num)) (imul_nx (-11611183/10000000000) (11611183/10000000000) pt331.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-16647819/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9615499703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-724475757/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-695660581/10000000000) := imul_px (-724475757/10000000000) (-695660581/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-508540257/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2511261429/10000000000) := imul_px (-508540257/2000000000) (-2511261429/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-56465467/250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1869831717/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (215952423/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (300122083/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4258639/16777216) := rpow_mid 14 (by norm_num) rp374 rp375 h1 h2
  have hx14r : (3777117814793875321/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18890042483226213997/512000000000000000) := imul_nn (3777117814793875321/102400000000000000) (18890042483226213997/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1433809/262144) (1436207/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11211/2048) (1199/262144) (by norm_num) hx14
  have hc14r : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6934857173/10000000000) := cos_encl2 _ (11211/2048) (isub (3434294409/5000000000) (6934857173/10000000000) (imul_nn (6901686899/10000000000) (1725439773/2500000000) pt332.1 hd14.1 (by norm_num)) (imul_nx (-33098081/10000000000) (33098081/10000000000) pt332.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1801193307/2500000000) := sin_encl2 _ (11211/2048) (iadd (-3633991879/5000000000) (-1801193307/2500000000) (imul_py (-361820817/500000000) (-3618170323/5000000000) pt332.2 hd14.1 (by norm_num)) (imul_px (-15783709/5000000000) (15783709/5000000000) pt332.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6934857173/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1801193307/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1725602947/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1760307147/10000000000) := imul_nn (1725602947/10000000000) (1760307147/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-922433111/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-905031459/5000000000) := imul_px (-922433111/5000000000) (-905031459/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-533015733/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-10952457/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1628913799/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-9451709/78125000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (513587/2097152) := rpow_mid 15 (by norm_num) rp376 rp377 h1 h2
  have hx15r : (310069039975894428229/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605746401038152517/16000000000000000) := imul_nn (310069039975894428229/8192000000000000000) (605746401038152517/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (9903/65536) (10513/65536) hx15r (by norm_num)
  have hd15 := dtrig _ (319/2048) (305/65536) (by norm_num) hx15
  have hc15r : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4943078133/5000000000) := cos_encl2 _ (319/2048) (isub (2467902437/2500000000) (4943078133/5000000000) (imul_nn (4939414757/5000000000) (19757873/20000000) pt333.1 hd15.1 (by norm_num)) (imul_px (-3609883/5000000000) (3609883/5000000000) pt333.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (15973023/100000000) := sin_encl2 _ (319/2048) (iadd (752666863/5000000000) (15973023/100000000) (imul_nn (387827403/2500000000) (775663207/5000000000) pt333.2 hd15.1 (by norm_num)) (imul_px (-22987943/5000000000) (22987943/5000000000) pt333.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4943078133/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (15973023/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1196044831/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1210546813/5000000000) := imul_nn (1196044831/5000000000) (1210546813/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (364772649/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (195587563/5000000000) := imul_nn (364772649/10000000000) (195587563/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1859073929/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (72236533/312500000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-25282823/200000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-409321813/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (124163/524288) := rpow_mid 16 (by norm_num) rp378 rp379 h1 h2
  have hx16r : (158729318053812585079/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39691687000416957447/1024000000000000000) := imul_nn (158729318053812585079/4096000000000000000) (39691687000416957447/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (138009/131072) (139239/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1083/1024) (615/131072) (by norm_num) hx16
  have hc16r : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950370339/10000000000) := cos_encl2 _ (1083/1024) (isub (4868562649/10000000000) (4950370339/10000000000) (imul_nn (306839967/625000000) (1227373379/2500000000) pt334.1 hd16.1 (by norm_num)) (imul_px (-40876823/10000000000) (40876823/10000000000) pt334.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (873491689/1000000000) := sin_encl2 _ (1083/1024) (iadd (434437477/500000000) (873491689/1000000000) (imul_nn (1742357053/2000000000) (1742376233/2000000000) pt334.2 hd16.1 (by norm_num)) (imul_px (-921429/400000000) (921429/400000000) pt334.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4950370339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (873491689/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (28514053/250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (29308931/250000000) := imul_nn (28514053/250000000) (29308931/250000000) hp16 hc16 (by norm_num)
  have hi16 : (1017760201/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2068621609/10000000000) := imul_nn (1017760201/5000000000) (2068621609/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2999636049/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (435490787/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (192844813/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1249977983/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3850025/16777216) := rpow_mid 17 (by norm_num) rp380 rp381 h1 h2
  have hx17r : (81100023670246261681/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162238295720742347193/4096000000000000000) := imul_nn (81100023670246261681/2048000000000000000) (162238295720742347193/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1992823/1048576) (2002825/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1951/1024) (5001/1048576) (by norm_num) hx17
  have hc17r : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6475331/20000000) := cos_encl2 _ (1951/1024) (isub (-3327803223/10000000000) (-6475331/20000000) (imul_py (-328275303/1000000000) (-3282715693/10000000000) pt335.1 hd17.1 (by norm_num)) (imul_px (-45050193/10000000000) (45050193/10000000000) pt335.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9461477421/10000000000) := sin_encl2 _ (1951/1024) (iadd (2357514239/2500000000) (9461477421/10000000000) (imul_nn (9445713473/10000000000) (1180727613/1250000000) pt335.2 hd17.1 (by norm_num)) (imul_nx (-15656517/10000000000) (15656517/10000000000) pt335.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-6475331/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9461477421/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-190915549/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-734798959/10000000000) := imul_px (-190915549/2500000000) (-734798959/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1070091403/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1085606951/5000000000) := imul_nn (1070091403/5000000000) (1085606951/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2235973853/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2749127337/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1455781029/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (684238377/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3737377/16777216) := rpow_mid 18 (by norm_num) rp382 rp383 h1 h2
  have hx18r : (41368084488405656597/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8275567898622967339/204800000000000000) := imul_nn (41368084488405656597/1024000000000000000) (8275567898622967339/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (707595/262144) (710133/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (2769/1024) (1269/262144) (by norm_num) hx18
  have hc18r : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9037559299/10000000000) := cos_encl2 _ (2769/1024) (isub (-2269670931/2500000000) (-9037559299/10000000000) (imul_py (-9058174579/10000000000) (-2264517111/2500000000) pt336.1 hd18.1 (by norm_num)) (imul_px (-4101829/2000000000) (4101829/2000000000) pt336.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2140265573/5000000000) := sin_encl2 _ (2769/1024) (iadd (52409787/125000000) (2140265573/5000000000) (imul_nn (529579029/1250000000) (2118340937/5000000000) pt336.2 hd18.1 (by norm_num)) (imul_nx (-5481159/1250000000) (5481159/1250000000) pt336.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9037559299/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2140265573/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-2022413239/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-995323213/5000000000) := imul_px (-2022413239/10000000000) (-995323213/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (92351797/1000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (953552643/10000000000) := imul_nn (92351797/1000000000) (953552643/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (106780307/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (758480911/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (958770007/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (273421533/625000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (56779/262144) := rpow_mid 19 (by norm_num) rp384 rp385 h1 h2
  have hx19r : (337135318675470470001/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21075926158007395171/512000000000000000) := imul_nn (337135318675470470001/8192000000000000000) (21075926158007395171/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (905733/262144) (908283/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3543/1024) (1275/262144) (by norm_num) hx19
  have hc19r : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-296316803/312500000) := cos_encl2 _ (3543/1024) (isub (-9512698719/10000000000) (-296316803/312500000) (imul_py (-1187184297/1250000000) (-9497362039/10000000000) pt337.1 hd19.1 (by norm_num)) (imul_nx (-15224343/10000000000) (15224343/10000000000) pt337.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3083942337/10000000000) := sin_encl2 _ (3543/1024) (iadd (-794091459/2500000000) (-3083942337/10000000000) (imul_py (-3130172599/10000000000) (-1565067787/5000000000) pt337.2 hd19.1 (by norm_num)) (imul_nx (-46193237/10000000000) (46193237/10000000000) pt337.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-296316803/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3083942337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-257550011/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2030291309/10000000000) := imul_px (-257550011/1250000000) (-2030291309/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-687983993/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-330162961/5000000000) := imul_px (-687983993/10000000000) (-330162961/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-923419737/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-635905199/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (629419207/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1857209303/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1769149/8388608) := rpow_mid 20 (by norm_num) rp386 rp387 h1 h2
  have hx20r : (343008349589550557451/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171544617180573494281/4096000000000000000) := imul_nn (343008349589550557451/8192000000000000000) (171544617180573494281/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4374249/1048576) (4385047/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4277/1024) (5399/1048576) (by norm_num) hx20
  have hc20r : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2529746887/5000000000) := cos_encl2 _ (4277/1024) (isub (-2574058403/5000000000) (-2529746887/5000000000) (imul_py (-2551919559/5000000000) (-2551885731/5000000000) pt338.1 hd20.1 (by norm_num)) (imul_nx (-5534711/1250000000) (5534711/1250000000) pt338.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-428653677/500000000) := sin_encl2 _ (4277/1024) (iadd (-4312872861/5000000000) (-428653677/500000000) (imul_py (-8599466627/10000000000) (-1719870527/2000000000) pt338.2 hd20.1 (by norm_num)) (imul_nx (-5255819/2000000000) (5255819/2000000000) pt338.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2529746887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-428653677/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1085732663/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-527313423/5000000000) := imul_px (-1085732663/10000000000) (-527313423/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-454790277/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1787015443/10000000000) := imul_px (-454790277/2500000000) (-1787015443/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2932572137/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-581609311/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1327934927/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1927403163/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3449737/16777216) := rpow_mid 21 (by norm_num) rp388 rp389 h1 h2
  have hx21r : (348594774596786352019/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1089615552196298351/25600000000000000) := imul_nn (348594774596786352019/8192000000000000000) (1089615552196298351/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2544773/524288) (2550139/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (9951/2048) (2683/524288) (by norm_num) hx21
  have hc21r : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1510368887/10000000000) := cos_encl2 _ (9951/2048) (isub (8806861/62500000) (1510368887/10000000000) (imul_nn (729861883/5000000000) (1459742881/10000000000) pt339.1 hd21.1 (by norm_num)) (imul_nx (-25313003/5000000000) (25313003/5000000000) pt339.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885284191/10000000000) := sin_encl2 _ (9951/2048) (iadd (-2475088489/2500000000) (-9885284191/10000000000) (imul_py (-9892883843/10000000000) (-77287143/78125000) pt339.2 hd21.1 (by norm_num)) (imul_px (-7470113/10000000000) (7470113/10000000000) pt339.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1510368887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9885284191/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (143156677/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (310562577/10000000000) := imul_nn (143156677/5000000000) (310562577/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2035714231/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-100429117/500000000) := imul_px (-2035714231/10000000000) (-100429117/500000000) hp21 hs21 (by norm_num)
  have hS21 : (-2646258783/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2015874667/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-88472413/1250000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-81179177/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3367361/16777216) := rpow_mid 22 (by norm_num) rp390 rp391 h1 h2
  have hx22r : (353921269866965851127/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177002364006708614019/4096000000000000000) := imul_nn (353921269866965851127/8192000000000000000) (177002364006708614019/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2885767/524288) (2891129/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11283/2048) (2681/524288) (by norm_num) hx22
  have hc22r : (142320259/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1796897003/2500000000) := cos_encl2 _ (11283/2048) (isub (142320259/200000000) (1796897003/2500000000) (imul_nn (7151753727/10000000000) (1430369447/2000000000) pt340.1 hd22.1 (by norm_num)) (imul_nx (-35740777/10000000000) (35740777/10000000000) pt340.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7025926543/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6952691761/10000000000) := sin_encl2 _ (11283/2048) (iadd (-7025926543/10000000000) (-6952691761/10000000000) (imul_py (-1747338711/2500000000) (-349463173/500000000) pt340.2 hd22.1 (by norm_num)) (imul_px (-36571699/10000000000) (36571699/10000000000) pt340.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (142320259/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1796897003/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7025926543/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6952691761/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1411113879/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1442623351/10000000000) := imul_nn (1411113879/10000000000) (1442623351/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-70508811/500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-344681773/2500000000) := imul_px (-70508811/500000000) (-344681773/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-154393113/1250000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-143312829/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-529488881/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1459906269/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1645243/8388608) := rpow_mid 23 (by norm_num) rp392 rp393 h1 h2
  have hx23r : (179505476114781829397/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179547805286802281361/4096000000000000000) := imul_nn (179505476114781829397/4096000000000000000) (179547805286802281361/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6423013/1048576) (6434331/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (3139/512) (5659/1048576) (by norm_num) hx23
  have hc23r : (395035009/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2473099311/2500000000) := cos_encl2 _ (3139/512) (isub (395035009/400000000) (2473099311/2500000000) (imul_nn (4942032131/5000000000) (9884208207/10000000000) pt341.1 hd23.1 (by norm_num)) (imul_nx (-8189037/10000000000) (8189037/10000000000) pt341.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1570718927/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-366002447/2500000000) := sin_encl2 _ (3139/512) (iadd (-1570718927/10000000000) (-366002447/2500000000) (imul_py (-1517375407/10000000000) (-379338327/2500000000) pt341.2 hd23.1 (by norm_num)) (imul_px (-333397/62500000) (333397/62500000) pt341.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (395035009/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2473099311/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1570718927/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-366002447/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1913356287/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (242522319/1250000000) := imul_nn (1913356287/10000000000) (242522319/1250000000) hp23 hc23 (by norm_num)
  have hi23 : (-154031177/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-141818941/5000000000) := imul_px (-154031177/5000000000) (-141818941/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (678211383/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (341731809/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1213008939/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1743544151/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3178815/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3218529/16777216) := rpow_mid 24 (by norm_num) rp394 rp395 h1 h2
  have hx24r : (363883985520901267499/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181984896487265796709/4096000000000000000) := imul_nn (363883985520901267499/8192000000000000000) (181984896487265796709/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (458363/1048576) (469381/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (453/1024) (5509/1048576) (by norm_num) hx24
  have hc24r : (4507362859/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9059832793/10000000000) := cos_encl2 _ (453/1024) (isub (4507362859/5000000000) (9059832793/10000000000) (imul_nn (2259304223/2500000000) (9037341619/10000000000) pt342.1 hd24.1 (by norm_num)) (imul_px (-11245587/5000000000) (11245587/5000000000) pt342.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (52917521/125000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4328421387/10000000000) := sin_encl2 _ (453/1024) (iadd (52917521/125000000) (4328421387/10000000000) (imul_nn (535110249/1250000000) (171237643/400000000) pt342.2 hd24.1 (by norm_num)) (imul_px (-5935039/1250000000) (5935039/1250000000) pt342.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4507362859/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9059832793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (52917521/125000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4328421387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1708039363/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (86901589/500000000) := imul_nn (1708039363/10000000000) (86901589/500000000) hp24 hc24 (by norm_num)
  have hi24 : (802111671/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (830361233/10000000000) := imul_nn (802111671/10000000000) (830361233/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (1193125373/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (388119877/1250000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1623906207/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-456591459/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3111611/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (787747/4194304) := rpow_mid 25 (by norm_num) rp396 rp397 h1 h2
  have hx25r : (46069757883934493093/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (184322486359479216037/4096000000000000000) := imul_nn (46069757883934493093/1024000000000000000) (184322486359479216037/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1056645/1048576) (1068155/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (2075/2048) (5755/1048576) (by norm_num) hx25
  have hc25r : (5244970743/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5338190799/10000000000) := cos_encl2 _ (2075/2048) (isub (5244970743/10000000000) (5338190799/10000000000) (imul_nn (5291540921/10000000000) (5291620621/10000000000) pt343.1 hd25.1 (by norm_num)) (imul_px (-23285089/5000000000) (23285089/5000000000) pt343.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8456037481/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1064281287/1250000000) := sin_encl2 _ (2075/2048) (iadd (8456037481/10000000000) (1064281287/1250000000) (imul_nn (8485079989/10000000000) (2121301947/2500000000) pt343.2 hd25.1 (by norm_num)) (imul_px (-7260627/2500000000) (7260627/2500000000) pt343.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (5244970743/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5338190799/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8456037481/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (1064281287/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (4863831/50000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (1002584407/10000000000) := imul_nn (4863831/50000000) (1002584407/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (1568311407/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (799545661/5000000000) := imul_nn (1568311407/10000000000) (799545661/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (1679508473/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4107543423/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-138987/25000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (171477101/2500000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1524191/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (385929/2097152) := rpow_mid 26 (by norm_num) rp398 rp399 h1 h2
  have hx26r : (373048795506813465963/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (186568382056775603203/4096000000000000000) := imul_nn (373048795506813465963/8192000000000000000) (186568382056775603203/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1630993/1048576) (1642735/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3197/2048) (5871/1048576) (by norm_num) hx26
  have hc26r : (41621073/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (38399427/2500000000) := cos_encl2 _ (3197/2048) (isub (41621073/10000000000) (38399427/2500000000) (imul_nn (780869/80000000) (24402539/2500000000) pt344.1 hd26.1 (by norm_num)) (imul_px (-1749611/312500000) (1749611/312500000) pt344.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9998820341/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500017531/2500000000) := sin_encl2 _ (3197/2048) (iadd (9998820341/10000000000) (2500017531/2500000000) (imul_nn (9999366863/10000000000) (4999761801/5000000000) pt344.2 hd26.1 (by norm_num)) (imul_px (-273261/5000000000) (273261/5000000000) pt344.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (41621073/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (38399427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9998820341/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (2500017531/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (3781227/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (28265863/10000000000) := imul_nn (3781227/5000000000) (28265863/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (1816762921/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1840265781/10000000000) := imul_nn (1816762921/10000000000) (1840265781/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (16832897/50000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (2067904643/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1761168121/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (505234837/2000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2988753/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3027485/16777216) := rpow_mid 27 (by norm_num) rp400 rp401 h1 h2
  have hx27r : (47171253165065183077/1024000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (188729506458057428227/4096000000000000000) := imul_nn (47171253165065183077/1024000000000000000) (188729506458057428227/4096000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (17067/8192) (17157/8192) hx27r (by norm_num)
  have hd27 := dtrig _ (2139/1024) (45/8192) (by norm_num) hx27
  have hc27r : (-4999774001/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-490425269/1000000000) := cos_encl2 _ (2139/1024) (isub (-4999774001/10000000000) (-490425269/1000000000) (imul_py (-4952050703/10000000000) (-1237993997/2500000000) pt345.1 hd27.1 (by norm_num)) (imul_px (-23861649/5000000000) (23861649/5000000000) pt345.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8660427649/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (435748179/500000000) := sin_encl2 _ (2139/1024) (iadd (8660427649/10000000000) (435748179/500000000) (imul_nn (2171907519/2500000000) (8687761153/10000000000) pt345.2 hd27.1 (by norm_num)) (imul_nx (-27202427/10000000000) (27202427/10000000000) pt345.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-4999774001/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-490425269/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8660427649/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (435748179/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-451110029/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-873661037/10000000000) := imul_px (-451110029/5000000000) (-873661037/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (77139971/500000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (196579259/1250000000) := imul_nn (77139971/500000000) (196579259/1250000000) hp27 hs27 (by norm_num)
  have hS27 : (1232179671/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3262148249/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3303967541/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4098808257/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2932397/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2970821/16777216) := rpow_mid 28 (by norm_num) rp402 rp403 h1 h2
  have hx28r : (190767042105221183371/4096000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (23851503358276780419/512000000000000000) := imul_nn (190767042105221183371/4096000000000000000) (23851503358276780419/512000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (679387/262144) (682277/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (5319/2048) (1445/262144) (by norm_num) hx28
  have hc28r : (-1716560669/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2131393689/2500000000) := cos_encl2 _ (5319/2048) (isub (-1716560669/2000000000) (-2131393689/2500000000) (imul_py (-8554254031/10000000000) (-855412407/1000000000) pt346.1 hd28.1 (by norm_num)) (imul_px (-14274657/5000000000) (14274657/5000000000) pt346.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (5132028603/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1306603363/2500000000) := sin_encl2 _ (5319/2048) (iadd (5132028603/10000000000) (1306603363/2500000000) (imul_nn (1294795421/2500000000) (5179260371/10000000000) pt346.2 hd28.1 (by norm_num)) (imul_nx (-47153081/10000000000) (47153081/10000000000) pt346.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-1716560669/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2131393689/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (5132028603/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (1306603363/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-1519797589/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1490138163/10000000000) := imul_px (-1519797589/10000000000) (-1490138163/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (448499479/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (925465753/10000000000) := imul_nn (448499479/5000000000) (925465753/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (944561753/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (886005043/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (4200966499/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (502427401/1000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1439513/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1458575/8388608) := rpow_mid 29 (by norm_num) rp404 rp405 h1 h2
  have hx29r : (48194000654689121309/1024000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (1542571688900536437/32768000000000000) := imul_nn (48194000654689121309/1024000000000000000) (1542571688900536437/32768000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (1615935/524288) (1621953/524288) hx29r (by norm_num)
  have hd29 := dtrig _ (1581/512) (3009/524288) (by norm_num) hx29
  have hc29r : (-9988664519/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2495584719/2500000000) := cos_encl2 _ (1581/512) (isub (-9988664519/10000000000) (-2495584719/2500000000) (imul_py (-4992791963/5000000000) (-9985419469/10000000000) pt347.1 hd29.1 (by norm_num)) (imul_px (-3080593/10000000000) (3080593/10000000000) pt347.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (239721989/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (148517897/2500000000) := sin_encl2 _ (1581/512) (iadd (239721989/5000000000) (148517897/2500000000) (imul_nn (268376681/5000000000) (134190551/2500000000) pt347.2 hd29.1 (by norm_num)) (imul_nx (-7163673/1250000000) (7163673/1250000000) pt347.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-9988664519/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-2495584719/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (239721989/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (148517897/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-1736785931/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-107062657/625000000) := imul_px (-1736785931/10000000000) (-107062657/625000000) hp29 hc29 (by norm_num)
  have hi29 : (82274179/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (103294607/10000000000) := imul_nn (82274179/10000000000) (103294607/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-396112089/5000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (29503787/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (2141620339/5000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (5127568617/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (-442989/156250000) (380638961/10000000000) hM hS29 (by norm_num)
  have e2 := imul_nn (7483318701/1250000000) (35842280483/5000000000) hT hI29 (by norm_num)
  have e3 := icmul (-50366791999/10000000000) (-3104817053/625000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (9471406313/10000000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (22388127079/10000000000) := iadd (9471406313/10000000000) (22388127079/10000000000) (iadd (7479774789/1250000000) (72065199927/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-221509439/200000000) (824939139/10000000000) hT hS29 (by norm_num)
  have f2 := imul_py (-615909121/2500000000) (-408246377/2000000000) hM hI29 (by norm_num)
  have f3 := icmul (2385951191/10000000000) (2995543603/10000000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (-3007445917/2500000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (56414027/625000000) := isub (-3007445917/2500000000) (56414027/625000000) (isub (-1806848013/2000000000) (3288575623/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (133/256) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (5/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (816352759/10000000000) (417235683/5000000000) hM hr29 (by norm_num)
  have u2 := imul_nn (574970167/5000000000) (1444081807/10000000000) hT hi29 (by norm_num)
  have hY := iadd (1966293093/10000000000) (2278553173/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-12140328707/5000000000) (-23942513991/10000000000) hT hr29 (by norm_num)
  have v2 := imul_py (-49629831/10000000000) (-9802197/2500000000) hM hi29 (by norm_num)
  have hYI := isub (-12120724313/5000000000) (-74665263/31250000) v1 v2 (by norm_num)
  have hm := imul_py (-1257476807/5000000000) (-2475891113/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-19569817549/100000000) (-1956021253019/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (5459737777/10000000000) (3276615143/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (167533465997/5000000000) (169942918957/5000000000) hw hr29 (by norm_num)
  have g2 := imul_nn (5614943/1250000000) (13538267/2000000000) hwi hi29 (by norm_num)
  have hZ := iadd (167555925769/5000000000) (339953529249/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1138155817/10000000000) (-233813613/2500000000) hwi hr29 (by norm_num)
  have g4 := imul_py (-1263410383/625000000) (-16093004269/10000000000) hw hi29 (by norm_num)
  have hZI := isub (3738712113/2500000000) (4819827919/2500000000) g3 g4 (by norm_num)
  have hPR2 : (290471713/312500000) ≤ PRe2 29 σ t ∧ PRe2 29 σ t ≤ (22381858491/10000000000) := PRe2_encl 29 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-20183943/5000000000) ≤ PIm2 29 σ t ∧ PIm2 29 σ t ≤ (6539374533/5000000000) := PIm2_encl 29 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (290471713/312500000)^2 ≤ PRe2 29 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 29 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 29 σ t (133/256) (67/128) (57263/4096) (1458575/8388608) (290471713/312500000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (57263/4096) ≤ t) (h4 : t ≤ (114553/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57263/4096) ≤ t ∧ t ≤ (114553/8192) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp240 rp241 h1 h2
  have hx2r : (19845843500175409341/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39701044487392608601/4096000000000000000) := imul_nn (19845843500175409341/2048000000000000000) (39701044487392608601/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (111639/32768) (111721/32768) hx2r (by norm_num)
  have hd2 := dtrig _ (1745/512) (41/32768) (by norm_num) hx2
  have hc2r : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9643390463/10000000000) := cos_encl2 _ (1745/512) (isub (-2412497757/2500000000) (-9643390463/10000000000) (imul_py (-4823347261/5000000000) (-9646686969/10000000000) pt406.1 hd2.1 (by norm_num)) (imul_nx (-1648253/5000000000) (1648253/5000000000) pt406.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-262255961/1000000000) := sin_encl2 _ (1745/512) (iadd (-1323350981/5000000000) (-262255961/1000000000) (imul_py (-1317315909/5000000000) (-1317314877/5000000000) pt406.2 hd2.1 (by norm_num)) (imul_nx (-47149/39062500) (47149/39062500) pt406.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9643390463/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-262255961/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-843759041/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3363606293/5000000000) := imul_px (-843759041/1250000000) (-3363606293/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-115708849/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1829493069/10000000000) := imul_px (-115708849/625000000) (-1829493069/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (406240959/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1636393707/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-115708849/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1829493069/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp243 rp244 h1 h2
  have hx3r : (31454917742974306907/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125849333503899842447/8192000000000000000) := imul_nn (31454917742974306907/2048000000000000000) (125849333503899842447/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2928121/1048576) (2932231/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5723/2048) (2055/1048576) (by norm_num) hx3
  have hc3r : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9396744883/10000000000) := cos_encl2 _ (5723/2048) (isub (-1882019703/2000000000) (-9396744883/10000000000) (imul_py (-9403430729/10000000000) (-9403412669/10000000000) pt407.1 hd3.1 (by norm_num)) (imul_px (-3333893/5000000000) (3333893/5000000000) pt407.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (855176527/2500000000) := sin_encl2 _ (5723/2048) (iadd (3383841871/10000000000) (855176527/2500000000) (imul_nn (1701135361/5000000000) (3402277257/10000000000) pt407.2 hd3.1 (by norm_num)) (imul_nx (-18428851/10000000000) (18428851/10000000000) pt407.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9396744883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (855176527/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-667557463/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5310041297/10000000000) := imul_px (-667557463/1250000000) (-5310041297/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1912187709/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (15166671/78125000) := imul_nn (1912187709/10000000000) (15166671/78125000) hp3 hs3 (by norm_num)
  have hS3 : (-32664563/156250000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-2037253883/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (486769/80000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (111840819/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp246 rp247 h1 h2
  have hx4r : (39691687000377445977/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7940208897473435567/409600000000000000) := imul_nn (39691687000377445977/2048000000000000000) (7940208897473435567/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (556461/1048576) (561747/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (273/512) (2643/1048576) (by norm_num) hx4
  have hc4r : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8624645479/10000000000) := cos_encl2 _ (273/512) (isub (13758391/16000000) (8624645479/10000000000) (imul_nn (1076475781/1250000000) (4305916803/5000000000) pt408.1 hd4.1 (by norm_num)) (imul_px (-12811873/10000000000) (12811873/10000000000) pt408.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2552325437/5000000000) := sin_encl2 _ (273/512) (iadd (2530610709/5000000000) (2552325437/5000000000) (imul_nn (635366009/1250000000) (254147211/500000000) pt408.2 hd4.1 (by norm_num)) (imul_px (-10853327/5000000000) (10853327/5000000000) pt408.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8624645479/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2552325437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4184644147/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2109959939/5000000000) := imul_nn (4184644147/10000000000) (2109959939/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (307876271/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2497635149/10000000000) := imul_nn (307876271/1250000000) (2497635149/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (418822423/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (436533199/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2523856293/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (20386531/78125000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp249 rp250 h1 h2
  have hx5r : (92161243179660441921/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18436594118316540947/819200000000000000) := imul_nn (92161243179660441921/4096000000000000000) (18436594118316540947/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3827915/1048576) (3833653/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3741/1024) (2869/1048576) (by norm_num) hx5
  have hc5r : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8705567169/10000000000) := cos_encl2 _ (3741/1024) (isub (-8732396231/10000000000) (-8705567169/10000000000) (imul_py (-8718998019/10000000000) (-8718965381/10000000000) pt409.1 hd5.1 (by norm_num)) (imul_nx (-3349553/2500000000) (3349553/2500000000) pt409.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1218242229/2500000000) := sin_encl2 _ (3741/1024) (iadd (-4920699203/10000000000) (-1218242229/2500000000) (imul_py (-195873729/400000000) (-2448412447/5000000000) pt409.2 hd5.1 (by norm_num)) (imul_nx (-11927989/5000000000) (11927989/5000000000) pt409.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8705567169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1218242229/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1904132597/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1886384217/5000000000) := imul_px (-1904132597/5000000000) (-1886384217/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-536488697/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-527954783/2500000000) := imul_px (-536488697/2500000000) (-527954783/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-1714153079/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1590102439/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (75580301/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (124414209/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp252 rp253 h1 h2
  have hx6r : (102601522486352629823/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41050284495716667317/1638400000000000000) := imul_nn (102601522486352629823/4096000000000000000) (41050284495716667317/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6500795/1048576) (6507077/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12703/2048) (3141/1048576) (by norm_num) hx6
  have hc6r : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9969987379/10000000000) := cos_encl2 _ (12703/2048) (isub (4982561111/5000000000) (9969987379/10000000000) (imul_nn (249188311/250000000) (9967577161/10000000000) pt410.1 hd6.1 (by norm_num)) (imul_nx (-1205109/5000000000) (1205109/5000000000) pt410.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774753759/10000000000) := sin_encl2 _ (12703/2048) (iadd (-417236473/5000000000) (-774753759/10000000000) (imul_py (-402307579/5000000000) (-804611547/10000000000) pt410.2 hd6.1 (by norm_num)) (imul_px (-7464447/2500000000) (7464447/2500000000) pt410.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9969987379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-774753759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (245520987/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1978930551/5000000000) := imul_nn (245520987/625000000) (1978930551/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-331267021/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-30541451/1000000000) := imul_px (-331267021/10000000000) (-30541451/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (2214182713/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2367758663/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11658621/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (96121163/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp255 rp256 h1 h2
  have hx7r : (111428652865300904677/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55727461326208834203/2048000000000000000) := imul_nn (111428652865300904677/4096000000000000000) (55727461326208834203/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2172099/1048576) (2178877/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4249/2048) (3389/1048576) (by norm_num) hx7
  have hc7r : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4800210403/10000000000) := cos_encl2 _ (4249/2048) (isub (-2428420487/5000000000) (-4800210403/10000000000) (imul_py (-4828538299/10000000000) (-2414256539/5000000000) pt411.1 hd7.1 (by norm_num)) (imul_px (-1132107/400000000) (1132107/400000000) pt411.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8772615491/10000000000) := sin_encl2 _ (4249/2048) (iadd (4370679029/5000000000) (8772615491/10000000000) (imul_nn (1751392781/2000000000) (2189252411/2500000000) pt411.2 hd7.1 (by norm_num)) (imul_nx (-15605847/10000000000) (15605847/10000000000) pt411.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4800210403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8772615491/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1780739539/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1746647527/10000000000) := imul_px (-1780739539/10000000000) (-1746647527/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3180708793/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3216441171/10000000000) := imul_nn (3180708793/10000000000) (3216441171/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (216721587/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (19409723/312500000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3227343277/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3408683497/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp258 rp259 h1 h2
  have hx8r : (119075061001158907963/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238206266924152320031/8192000000000000000) := imul_nn (119075061001158907963/4096000000000000000) (238206266924152320031/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4129623/1048576) (4137129/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8073/2048) (3753/1048576) (by norm_num) hx8
  have hc8r : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3469586961/5000000000) := cos_encl2 _ (8073/2048) (isub (-6990583943/10000000000) (-3469586961/5000000000) (imul_py (-6964901239/10000000000) (-3482428313/5000000000) pt412.1 hd8.1 (by norm_num)) (imul_nx (-1605169/625000000) (1605169/625000000) pt412.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1787672367/2500000000) := sin_encl2 _ (8073/2048) (iadd (-360029607/500000000) (-1787672367/2500000000) (imul_py (-1435132757/2000000000) (-7175617823/10000000000) pt412.2 hd8.1 (by norm_num)) (imul_nx (-4985671/2000000000) (4985671/2000000000) pt412.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3469586961/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1787672367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1196266349/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-94228889/400000000) := imul_px (-1196266349/5000000000) (-94228889/400000000) hp8 hc8 (by norm_num)
  have hi8 : (-616102041/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2427527871/10000000000) := imul_px (-616102041/2500000000) (-2427527871/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-489772381/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1734611089/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (762935113/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (490577813/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp261 rp262 h1 h2
  have hx9r : (31454917742987591923/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251698667007698076383/8192000000000000000) := imul_nn (31454917742987591923/1024000000000000000) (251698667007698076383/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2927917/524288) (2931923/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11445/2048) (2003/524288) (by norm_num) hx9
  have hc9r : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7706236383/10000000000) := cos_encl2 _ (11445/2048) (isub (1531452173/2000000000) (7706236383/10000000000) (imul_nn (7681720593/10000000000) (1536355331/2000000000) pt413.1 hd9.1 (by norm_num)) (imul_nx (-1528733/625000000) (1528733/625000000) pt413.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3186486499/5000000000) := sin_encl2 _ (11445/2048) (iadd (-6431714939/10000000000) (-3186486499/5000000000) (imul_py (-6402367331/10000000000) (-3201160303/5000000000) pt413.2 hd9.1 (by norm_num)) (imul_px (-3668451/1250000000) (3668451/1250000000) pt413.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7706236383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3186486499/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1222600119/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (310256767/1250000000) := imul_nn (1222600119/5000000000) (310256767/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-2071551387/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1017543699/5000000000) := imul_px (-2071551387/10000000000) (-1017543699/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (243055357/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (747443047/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-654308137/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-263482943/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp264 rp265 h1 h2
  have hx10r : (13185293018006445793/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131884015078924566357/4096000000000000000) := imul_nn (13185293018006445793/409600000000000000) (131884015078924566357/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (811927/1048576) (820329/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (797/1024) (4201/1048576) (by norm_num) hx10
  have hc10r : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (142981329/200000000) := cos_encl2 _ (797/1024) (isub (1418550577/2000000000) (142981329/200000000) (imul_nn (1780220273/2500000000) (7120938243/10000000000) pt414.1 hd10.1 (by norm_num)) (imul_px (-28128207/10000000000) (28128207/10000000000) pt414.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7049372377/10000000000) := sin_encl2 _ (797/1024) (iadd (6992257577/10000000000) (7049372377/10000000000) (imul_nn (7020786803/10000000000) (7020843151/10000000000) pt414.2 hd10.1 (by norm_num)) (imul_px (-14264613/5000000000) (14264613/5000000000) pt414.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (142981329/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7049372377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2144289109/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2180843711/10000000000) := imul_nn (2144289109/10000000000) (2180843711/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (2113907253/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1075215871/5000000000) := imul_nn (2113907253/10000000000) (1075215871/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2630399823/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1464143379/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (805290979/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (109649997/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp267 rp268 h1 h2
  have hx11r : (68655338503099731571/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274686097184973974439/8192000000000000000) := imul_nn (68655338503099731571/2048000000000000000) (274686097184973974439/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2209543/1048576) (2218233/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1081/512) (4345/1048576) (by norm_num) hx11
  have hc11r : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5110346621/10000000000) := cos_encl2 _ (1081/512) (isub (-5181450137/10000000000) (-5110346621/10000000000) (imul_py (-5145920469/10000000000) (-5145876289/10000000000) pt415.1 hd11.1 (by norm_num)) (imul_px (-8882417/2500000000) (8882417/2500000000) pt415.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8595674663/10000000000) := sin_encl2 _ (1081/512) (iadd (8552954593/10000000000) (8595674663/10000000000) (imul_nn (8574277821/10000000000) (1714870287/2000000000) pt415.2 hd11.1 (by norm_num)) (imul_nx (-5330807/2500000000) (5330807/2500000000) pt415.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5110346621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8595674663/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-188102023/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-367581857/2500000000) := imul_px (-188102023/1250000000) (-367581857/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (246082011/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2496388077/10000000000) := imul_nn (246082011/1000000000) (2496388077/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1125583639/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (145795933/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3266111089/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3592888047/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp270 rp271 h1 h2
  have hx12r : (142293209486756588569/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284653511453267059829/8192000000000000000) := imul_nn (142293209486756588569/4096000000000000000) (284653511453267059829/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1742445/524288) (1746835/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6815/2048) (2195/524288) (by norm_num) hx12
  have hc12r : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1227450797/1250000000) := cos_encl2 _ (6815/2048) (isub (-9835180751/10000000000) (-1227450797/1250000000) (imul_py (-2456859157/2500000000) (-9827350499/10000000000) pt416.1 hd12.1 (by norm_num)) (imul_nx (-7744123/10000000000) (7744123/10000000000) pt416.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-180856677/1000000000) := sin_encl2 _ (6815/2048) (iadd (-189087067/1000000000) (-180856677/1000000000) (imul_py (-924863413/5000000000) (-924855307/5000000000) pt416.2 hd12.1 (by norm_num)) (imul_nx (-10285961/2500000000) (10285961/2500000000) pt416.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1227450797/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-180856677/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2731050379/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-108015333/400000000) := imul_px (-2731050379/10000000000) (-108015333/400000000) hp12 hc12 (by norm_num)
  have hi12 : (-525060311/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-497354309/10000000000) := imul_px (-525060311/10000000000) (-497354309/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-80273337/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-248484799/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1370525389/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1547766869/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp273 rp274 h1 h2
  have hx13r : (146876695056266280537/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29382264374539374379/819200000000000000) := imul_nn (146876695056266280537/4096000000000000000) (29382264374539374379/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4658249/1048576) (4667319/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9107/2048) (4535/1048576) (by norm_num) hx13
  have hc13r : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2583238023/10000000000) := cos_encl2 _ (9107/2048) (isub (-2666727527/10000000000) (-2583238023/10000000000) (imul_py (-2624995051/10000000000) (-2624970499/10000000000) pt417.1 hd13.1 (by norm_num)) (imul_nx (-10433119/2500000000) (10433119/2500000000) pt417.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9637878149/10000000000) := sin_encl2 _ (9107/2048) (iadd (-9660674147/10000000000) (-9637878149/10000000000) (imul_py (-9649321271/10000000000) (-385969241/400000000) pt417.2 hd13.1 (by norm_num)) (imul_nx (-2838219/2500000000) (2838219/2500000000) pt417.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2583238023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9637878149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-710561757/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-136290573/2000000000) := imul_px (-710561757/10000000000) (-136290573/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-80441589/312500000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-254245239/1000000000) := imul_px (-80441589/312500000) (-254245239/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2316028497/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-96193843/500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (16691993/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (138270337/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp276 rp277 h1 h2
  have hx14r : (1889004248321310077/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37788991784939882507/1024000000000000000) := imul_nn (1889004248321310077/51200000000000000) (37788991784939882507/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1436137/262144) (1438487/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11229/2048) (1175/262144) (by norm_num) hx14
  have hc14r : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3498627721/5000000000) := cos_encl2 _ (11229/2048) (isub (3466430313/5000000000) (3498627721/5000000000) (imul_nn (139300461/200000000) (3482546509/5000000000) pt418.1 hd14.1 (by norm_num)) (imul_nx (-4020303/1250000000) (4020303/1250000000) pt418.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-446511633/625000000) := sin_encl2 _ (11229/2048) (iadd (-225209283/312500000) (-446511633/625000000) (imul_py (-7175477633/10000000000) (-7175405551/10000000000) pt418.2 hd14.1 (by norm_num)) (imul_px (-31219423/10000000000) (31219423/10000000000) pt418.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3498627721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-446511633/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1759798287/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (71782033/400000000) := imul_nn (1759798287/10000000000) (71782033/400000000) hp14 hc14 (by norm_num)
  have hi14 : (-92413263/500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-906719981/5000000000) := imul_px (-92413263/500000000) (-906719981/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-55623021/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-25865207/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-168134533/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-630179307/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp279 rp280 h1 h2
  have hx15r : (155071078665662081273/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211778416745952627/32000000000000000) := imul_nn (155071078665662081273/4096000000000000000) (1211778416745952627/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (167807/1048576) (177281/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (337/2048) (4737/1048576) (by norm_num) hx15
  have hc15r : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4936160291/5000000000) := cos_encl2 _ (337/2048) (isub (394296783/400000000) (4936160291/5000000000) (imul_nn (4932409873/5000000000) (9864920411/10000000000) pt419.1 hd15.1 (by norm_num)) (imul_px (-7400171/10000000000) (7400171/10000000000) pt419.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (420664323/2500000000) := sin_encl2 _ (337/2048) (iadd (1593509929/10000000000) (420664323/2500000000) (imul_nn (409518813/2500000000) (1638091969/10000000000) pt419.2 hd15.1 (by norm_num)) (imul_px (-44565323/10000000000) (44565323/10000000000) pt419.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4936160291/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (420664323/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2414053147/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2443416433/10000000000) := imul_nn (2414053147/10000000000) (2443416433/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (97561477/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (416460593/10000000000) := imul_nn (97561477/2500000000) (416460593/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1857822937/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1157045199/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-645549711/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-843898021/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp282 rp283 h1 h2
  have hx16r : (79383374000781404723/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79402088974709039457/2048000000000000000) := imul_nn (79383374000781404723/2048000000000000000) (79402088974709039457/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1113899/1048576) (1123541/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2185/2048) (4821/1048576) (by norm_num) hx16
  have hc16r : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1217180567/2500000000) := cos_encl2 _ (2185/2048) (isub (4788147263/10000000000) (1217180567/2500000000) (imul_nn (150887789/312500000) (4828460283/10000000000) pt420.1 hd16.1 (by norm_num)) (imul_px (-8052397/2000000000) (8052397/2000000000) pt420.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8779252299/10000000000) := sin_encl2 _ (2185/2048) (iadd (4367380233/5000000000) (8779252299/10000000000) (imul_nn (1094620013/1250000000) (8757052661/10000000000) pt420.2 hd16.1 (by norm_num)) (imul_px (-11099819/5000000000) (11099819/5000000000) pt420.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1217180567/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8779252299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (566968899/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1165576897/10000000000) := imul_nn (566968899/5000000000) (1165576897/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (51714549/250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (210176163/1000000000) := imul_nn (51714549/250000000) (210176163/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (598352147/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (695933459/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (388741269/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1257863609/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp285 rp286 h1 h2
  have hx17r : (40559573930159317397/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324553088201774236383/8192000000000000000) := imul_nn (40559573930159317397/1024000000000000000) (324553088201774236383/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2002615/1048576) (2012489/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3921/2048) (4937/1048576) (by norm_num) hx17
  have hc17r : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-332587691/1000000000) := cos_encl2 _ (3921/2048) (isub (-3414570991/10000000000) (-332587691/1000000000) (imul_py (-3370242629/10000000000) (-421275659/1250000000) pt421.1 hd17.1 (by norm_num)) (imul_px (-22164181/5000000000) (22164181/5000000000) pt421.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (94308277/100000000) := sin_encl2 _ (3921/2048) (iadd (9398987181/10000000000) (94308277/100000000) (imul_nn (4707427631/5000000000) (9414959619/10000000000) pt421.2 hd17.1 (by norm_num)) (imul_nx (-15868081/10000000000) (15868081/10000000000) pt421.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-332587691/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (94308277/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-792293607/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-152643831/2000000000) := imul_px (-792293607/10000000000) (-152643831/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (2156870879/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2188264503/10000000000) := imul_nn (2156870879/10000000000) (2188264503/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (274933391/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (135822407/500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2934353417/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (215383007/625000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp288 rp289 h1 h2
  have hx18r : (20688919746544276489/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16555037799119095709/409600000000000000) := imul_nn (20688919746544276489/512000000000000000) (16555037799119095709/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2840519/1048576) (2850873/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2779/1024) (5177/1048576) (by norm_num) hx18
  have hc18r : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9078525443/10000000000) := cos_encl2 _ (2779/1024) (isub (-1823919069/2000000000) (-9078525443/10000000000) (imul_py (-2274778961/2500000000) (-568687809/625000000) pt422.1 hd18.1 (by norm_num)) (imul_px (-20479501/10000000000) (20479501/10000000000) pt422.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (167717857/400000000) := sin_encl2 _ (2779/1024) (iadd (1025762017/2500000000) (167717857/400000000) (imul_nn (32406031/78125000) (165920901/400000000) pt422.2 hd18.1 (by norm_num)) (imul_nx (-449239/100000000) (449239/100000000) pt422.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9078525443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (167717857/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-256824233/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2022375273/10000000000) := imul_px (-256824233/1250000000) (-2022375273/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (228503599/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (236161849/2500000000) := imul_nn (228503599/2500000000) (236161849/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (9054579/625000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (694072867/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3848367813/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1097693877/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp291 rp292 h1 h2
  have hx19r : (168607409263953969237/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42161789797569480101/1024000000000000000) := imul_nn (168607409263953969237/4096000000000000000) (42161789797569480101/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (908277/262144) (910859/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3553/1024) (1291/262144) (by norm_num) hx19
  have hc19r : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4725233841/5000000000) := cos_encl2 _ (3553/1024) (isub (-2370581329/2500000000) (-4725233841/5000000000) (imul_py (-4733226949/5000000000) (-94663391/100000000) pt423.1 hd19.1 (by norm_num)) (imul_nx (-7935709/5000000000) (7935709/5000000000) pt423.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-317611141/1000000000) := sin_encl2 _ (3553/1024) (iadd (-3269390789/10000000000) (-317611141/1000000000) (imul_py (-3222770641/10000000000) (-1611365779/5000000000) pt423.2 hd19.1 (by norm_num)) (imul_nx (-11655037/2500000000) (11655037/2500000000) pt423.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4725233841/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-317611141/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2077580289/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1023459179/5000000000) := imul_px (-2077580289/10000000000) (-1023459179/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-179081123/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-343963969/5000000000) := imul_px (-179081123/2500000000) (-343963969/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-77308281/400000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1352845491/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3132043321/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (370284757/1000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp294 rp295 h1 h2
  have hx20r : (171544617180468244887/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343170119132532970511/8192000000000000000) := imul_nn (171544617180468244887/4096000000000000000) (343170119132532970511/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4385033/1048576) (4395767/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8575/2048) (5367/1048576) (by norm_num) hx20
  have hc20r : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-310690483/625000000) := cos_encl2 _ (8575/2048) (isub (-5059675027/10000000000) (-310690483/625000000) (imul_py (-2507697113/5000000000) (-5015328529/10000000000) pt424.1 hd20.1 (by norm_num)) (imul_nx (-44280801/10000000000) (44280801/10000000000) pt424.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8625563949/10000000000) := sin_encl2 _ (8575/2048) (iadd (-8677018561/10000000000) (-8625563949/10000000000) (imul_py (-8651347917/10000000000) (-8651234593/10000000000) pt424.2 hd20.1 (by norm_num)) (imul_nx (-6417661/2500000000) (6417661/2500000000) pt424.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-310690483/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8625563949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-269910223/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-104838749/1000000000) := imul_px (-269910223/2500000000) (-104838749/1000000000) hp20 hc20 (by norm_num)
  have hi20 : (-185151497/1000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-9095601/50000000) := imul_px (-185151497/1000000000) (-9095601/50000000) hp20 hs20 (by norm_num)
  have hS20 : (-3012347917/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2401232981/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1280528351/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (188372737/1000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp297 rp298 h1 h2
  have hx21r : (174338488351302429503/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2179744867553962681/51200000000000000) := imul_nn (174338488351302429503/4096000000000000000) (2179744867553962681/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (637533/131072) (638883/131072) hx21r (by norm_num)
  have hd21 := dtrig _ (2493/512) (675/131072) (by norm_num) hx21
  have hc21r : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1611972089/10000000000) := cos_encl2 _ (2493/512) (isub (1510217343/10000000000) (1611972089/10000000000) (imul_nn (312216873/2000000000) (1561105067/10000000000) pt425.1 hd21.1 (by norm_num)) (imul_nx (-25433511/5000000000) (25433511/5000000000) pt425.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4934612769/5000000000) := sin_encl2 _ (2493/512) (iadd (-4942717703/5000000000) (-4934612769/5000000000) (imul_py (-4938697981/5000000000) (-4938632491/5000000000) pt425.2 hd21.1 (by norm_num)) (imul_px (-2009861/2500000000) (2009861/2500000000) pt425.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1611972089/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4934612769/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (155265483/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (335419623/10000000000) := imul_nn (155265483/5000000000) (335419623/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-514241071/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-507327663/2500000000) := imul_px (-514241071/2500000000) (-507327663/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-2701816951/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1032906679/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-776435933/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-72791641/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1704133/8388608) := rpow_mid 22 (by norm_num) rp300 rp301 h1 h2
  have hx22r : (177002364006603250099/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354088186159657926789/8192000000000000000) := imul_nn (177002364006603250099/4096000000000000000) (354088186159657926789/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (722777/131072) (724135/131072) hx22r (by norm_num)
  have hd22 := dtrig _ (1413/256) (679/131072) (by norm_num) hx22
  have hc22r : (449200981/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3629481881/5000000000) := cos_encl2 _ (1413/256) (isub (449200981/625000000) (3629481881/5000000000) (imul_nn (1805760317/2500000000) (722313819/1000000000) pt426.1 hd22.1 (by norm_num)) (imul_nx (-8956393/2500000000) (8956393/2500000000) pt426.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6953072771/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6878143077/10000000000) := sin_encl2 _ (1413/256) (iadd (-6953072771/10000000000) (-6878143077/10000000000) (imul_py (-3457827161/5000000000) (-3457780763/5000000000) pt426.2 hd22.1 (by norm_num)) (imul_px (-37418449/10000000000) (37418449/10000000000) pt426.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (449200981/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (3629481881/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6953072771/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6878143077/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (18031831/125000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (737323743/5000000000) := imul_nn (18031831/125000000) (737323743/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-282501239/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1380512497/10000000000) := imul_px (-282501239/2000000000) (-1380512497/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1259270471/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-36947867/625000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-136808883/625000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1526095779/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (832759/4194304) := rpow_mid 23 (by norm_num) rp303 rp304 h1 h2
  have hx23r : (89773902643348430089/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359180268917434673991/8192000000000000000) := imul_nn (89773902643348430089/2048000000000000000) (359180268917434673991/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6433849/1048576) (6444999/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12577/2048) (5575/1048576) (by norm_num) hx23
  have hc23r : (618223701/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4953387773/5000000000) := cos_encl2 _ (12577/2048) (isub (618223701/625000000) (4953387773/5000000000) (imul_nn (9899107423/10000000000) (9899247339/10000000000) pt427.1 hd23.1 (by norm_num)) (imul_nx (-7528207/10000000000) (7528207/10000000000) pt427.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-734288669/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-681646993/5000000000) := sin_encl2 _ (12577/2048) (iadd (-734288669/5000000000) (-681646993/5000000000) (imul_py (-1415945669/10000000000) (-283185131/2000000000) pt427.2 hd23.1 (by norm_num)) (imul_px (-52631669/10000000000) (52631669/10000000000) pt427.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (618223701/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4953387773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-734288669/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-681646993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (388003033/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (983471453/5000000000) := imul_nn (388003033/2000000000) (983471453/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-2277961/78125000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-33422507/1250000000) := imul_px (-2277961/78125000) (-33422507/1250000000) hp23 hs23 (by norm_num)
  have hS23 : (340372347/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (687888517/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-155032571/625000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-358695167/2000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (804631/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3258733/16777216) := rpow_mid 24 (by norm_num) rp306 rp307 h1 h2
  have hx24r : (181984896487160318263/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (364055600427951012179/8192000000000000000) := imul_nn (181984896487160318263/4096000000000000000) (364055600427951012179/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (234451/524288) (240173/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (927/2048) (2861/524288) (by norm_num) hx24
  have hc24r : (8968971803/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9016836137/10000000000) := cos_encl2 _ (927/2048) (isub (8968971803/10000000000) (9016836137/10000000000) (imul_nn (8992837021/10000000000) (8992970919/10000000000) pt428.1 hd24.1 (by norm_num)) (imul_px (-11932609/5000000000) (11932609/5000000000) pt428.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1081060843/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (884491283/2000000000) := sin_encl2 _ (927/2048) (iadd (1081060843/2500000000) (884491283/2000000000) (imul_nn (874663467/2000000000) (1093345613/2500000000) pt428.2 hd24.1 (by norm_num)) (imul_px (-49073963/10000000000) (49073963/10000000000) pt428.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (8968971803/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9016836137/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1081060843/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (884491283/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1720598399/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (27365481/156250000) := imul_nn (1720598399/10000000000) (27365481/156250000) hp24 hc24 (by norm_num)
  have hi24 : (207389609/2500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (858998577/10000000000) := imul_nn (207389609/2500000000) (858998577/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2401343093/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1563583909/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-16509627/100000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-467238629/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3150983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1595429/8388608) := rpow_mid 25 (by norm_num) rp309 rp310 h1 h2
  have hx25r : (23040310794921710041/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368731882366229897747/8192000000000000000) := imul_nn (23040310794921710041/512000000000000000) (368731882366229897747/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (533697/524288) (539455/524288) hx25r (by norm_num)
  have hd25 := dtrig _ (131/128) (2879/524288) (by norm_num) hx25
  have hc25r : (1031473803/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (525122739/1000000000) := cos_encl2 _ (131/128) (isub (1031473803/2000000000) (525122739/1000000000) (imul_nn (5204258969/10000000000) (1301084359/2500000000) pt429.1 hd25.1 (by norm_num)) (imul_px (-23444977/5000000000) (23444977/5000000000) pt429.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1063789181/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4283799449/5000000000) := sin_encl2 _ (131/128) (iadd (1063789181/1250000000) (4283799449/5000000000) (imul_nn (8538891801/10000000000) (1707804109/2000000000) pt429.2 hd25.1 (by norm_num)) (imul_px (-28578353/10000000000) (28578353/10000000000) pt429.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1031473803/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (525122739/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1063789181/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (4283799449/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (968622093/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (199746143/2000000000) := imul_nn (968622093/10000000000) (199746143/2000000000) hp25 hc25 (by norm_num)
  have hi25 : (99896837/625000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (203683909/1250000000) := imul_nn (99896837/625000000) (203683909/1250000000) hp25 hs25 (by norm_num)
  have hS25 : (1684982593/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4125898533/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-13153327/2500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (347497007/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3087427/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (48859/262144) := rpow_mid 26 (by norm_num) rp312 rp313 h1 h2
  have hx26r : (186568382056670010231/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373224732720077810693/8192000000000000000) := imul_nn (186568382056670010231/4096000000000000000) (373224732720077810693/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1642261/1048576) (1653995/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3219/2048) (5867/1048576) (by norm_num) hx26
  have hc26r : (-32881107/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (46142033/10000000000) := cos_encl2 _ (3219/2048) (isub (-32881107/5000000000) (46142033/10000000000) (imul_py (-1226271/1250000000) (-9810013/10000000000) pt430.1 hd26.1 (by norm_num)) (imul_px (-27976023/5000000000) (27976023/5000000000) pt430.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4999891883/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000050079/10000000000) := sin_encl2 _ (3219/2048) (iadd (4999891883/5000000000) (10000050079/10000000000) (imul_nn (156247479/156250000) (9999995189/10000000000) pt430.2 hd26.1 (by norm_num)) (imul_nx (-5489/1000000000) (5489/1000000000) pt430.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-32881107/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (46142033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4999891883/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (10000050079/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-12256913/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (4300029/5000000000) := imul_px (-12256913/10000000000) (4300029/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (1840210103/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1863832271/10000000000) := imul_nn (1840210103/10000000000) (1863832271/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (3357708273/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4134498591/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (357519359/2000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (511765257/2000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (378435/2097152) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (1533357/8388608) := rpow_mid 27 (by norm_num) rp315 rp316 h1 h2
  have hx27r : (23591188307243972249/512000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (377548000511496997637/8192000000000000000) := imul_nn (23591188307243972249/512000000000000000) (377548000511496997637/8192000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2195827/1048576) (2207373/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (1075/512) (5773/1048576) (by norm_num) hx27
  have hc27r : (-509262413/1000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4997476907/10000000000) := cos_encl2 _ (1075/512) (isub (-509262413/1000000000) (-4997476907/10000000000) (imul_py (-4036071/8000000) (-5045012287/10000000000) pt431.1 hd27.1 (by norm_num)) (imul_px (-2376769/500000000) (2376769/500000000) pt431.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (4303079079/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1082730139/1250000000) := sin_encl2 _ (1075/512) (iadd (4303079079/5000000000) (1082730139/1250000000) (imul_nn (8633934207/10000000000) (8634065063/10000000000) pt431.2 hd27.1 (by norm_num)) (imul_nx (-27776049/10000000000) (27776049/10000000000) pt431.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-509262413/1000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-4997476907/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (4303079079/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (1082730139/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-186176559/2000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-225451013/2500000000) := imul_px (-186176559/2000000000) (-225451013/2500000000) hp27 hc27 (by norm_num)
  have hi27 : (388249333/2500000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (158330139/1000000000) := imul_nn (388249333/2500000000) (158330139/1000000000) hp27 hs27 (by norm_num)
  have hS27 : (1213412739/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3232694539/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3340594127/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (165685107/400000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (46419/262144) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3009743/16777216) := rpow_mid 28 (by norm_num) rp318 rp319 h1 h2
  have hx28r : (95406013433054267927/2048000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (47714252906775405189/1024000000000000000) := imul_nn (95406013433054267927/2048000000000000000) (47714252906775405189/1024000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (682273/262144) (685279/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (2671/1024) (1503/262144) (by norm_num) hx28
  have hc28r : (-432051073/500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-858259477/1000000000) := cos_encl2 _ (2671/1024) (isub (-432051073/500000000) (-858259477/1000000000) (imul_py (-861187889/1000000000) (-430586867/500000000) pt432.1 hd28.1 (by norm_num)) (imul_px (-2914257/1000000000) (2914257/1000000000) pt432.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (503340783/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (256612181/500000000) := sin_encl2 _ (2671/1024) (iadd (503340783/1000000000) (256612181/500000000) (imul_nn (317673997/625000000) (2541433749/5000000000) pt432.2 hd28.1 (by norm_num)) (imul_nx (-24688061/5000000000) (24688061/5000000000) pt432.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-432051073/500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-858259477/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (503340783/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (256612181/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-193769141/1250000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1519758097/10000000000) := imul_px (-193769141/1250000000) (-1519758097/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (445643917/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (115087139/1250000000) := imul_nn (445643917/5000000000) (115087139/1250000000) hp28 hs28 (by norm_num)
  have hS28 : (17533447/200000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (856468221/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (4231881961/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (5062824787/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2917145/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1477887/8388608) := rpow_mid 29 (by norm_num) rp348 rp349 h1 h2
  have hx29r : (24102682639057661233/512000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (3085870713700350147/65536000000000000) := imul_nn (24102682639057661233/512000000000000000) (3085870713700350147/65536000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (405393/131072) (406895/131072) hx29r (by norm_num)
  have hd29 := dtrig _ (3173/1024) (751/131072) (by norm_num) hx29
  have hc29r : (-9993234383/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9988148981/10000000000) := cos_encl2 _ (3173/1024) (isub (-9993234383/10000000000) (-9988148981/10000000000) (imul_py (-124884671/125000000) (-2497652421/2500000000) pt433.1 hd29.1 (by norm_num)) (imul_px (-2460703/10000000000) (2460703/10000000000) pt433.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (186107671/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (486710173/10000000000) := sin_encl2 _ (3173/1024) (iadd (186107671/5000000000) (486710173/10000000000) (imul_nn (13420601/312500000) (429466283/10000000000) pt433.2 hd29.1 (by norm_num)) (imul_nx (-5724389/1000000000) (5724389/1000000000) pt433.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-9993234383/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9988148981/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (186107671/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (486710173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-880293321/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-868346657/5000000000) := imul_px (-880293321/5000000000) (-868346657/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (4044943/625000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (85747557/10000000000) := imul_nn (4044943/625000000) (85747557/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-220978573/2500000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-2969609/1250000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (4296601049/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (643571543/1250000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (358277/2097152) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2904555/16777216) := rpow_mid 30 (by norm_num) rp435 rp436 h1 h2
  have hx30r : (194762765666065810967/4096000000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (389617363661648168521/8192000000000000000) := imul_nn (194762765666065810967/4096000000000000000) (389617363661648168521/8192000000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (3740357/1048576) (3752251/1048576) hx30r (by norm_num)
  have hd30 := dtrig _ (7317/2048) (5947/1048576) (by norm_num) hx30
  have hc30r : (-1138564141/1250000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2265240413/2500000000) := cos_encl2 _ (7317/2048) (isub (-1138564141/1250000000) (-2265240413/2500000000) (imul_py (-4542405223/5000000000) (-4542332167/5000000000) pt434.1 hd30.1 (by norm_num)) (imul_nx (-11851341/5000000000) (11851341/5000000000) pt434.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-2115392557/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-515958609/1250000000) := sin_encl2 _ (7317/2048) (iadd (-2115392557/5000000000) (-515958609/1250000000) (imul_py (-4179260601/10000000000) (-835838677/2000000000) pt434.2 hd30.1 (by norm_num)) (imul_nx (-51524513/10000000000) (51524513/10000000000) pt434.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-1138564141/1250000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-2265240413/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-2115392557/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-515958609/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-1576911053/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-773986377/5000000000) := imul_px (-1576911053/10000000000) (-773986377/5000000000) hp30 hc30 (by norm_num)
  have hi30 : (-366227271/5000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-176292517/2500000000) := imul_px (-366227271/5000000000) (-176292517/2500000000) hp30 hs30 (by norm_num)
  have hS30 : (-492165069/2000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-785864813/5000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (3564146507/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (1110850569/2500000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1408901/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (713965/4194304) := rpow_mid 31 (by norm_num) rp438 rp439 h1 h2
  have hx31r : (196640409290378687337/4096000000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (12292923007359070517/256000000000000000) := imul_nn (196640409290378687337/4096000000000000000) (12292923007359070517/256000000000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (2110551/524288) (2116521/524288) hx31r (by norm_num)
  have hd31 := dtrig _ (129/32) (2985/524288) (by norm_num) hx31
  have hc31r : (-158525309/250000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1250490141/2000000000) := cos_encl2 _ (129/32) (isub (-158525309/250000000) (-1250490141/2000000000) (imul_py (-6296782561/10000000000) (-787085063/1250000000) pt437.1 hd31.1 (by norm_num)) (imul_nx (-44229799/10000000000) (44229799/10000000000) pt437.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-1951102661/2500000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7732584079/10000000000) := sin_encl2 _ (129/32) (iadd (-1951102661/2500000000) (-7732584079/10000000000) (imul_py (-7768560317/10000000000) (-3884217203/5000000000) pt437.2 hd31.1 (by norm_num)) (imul_nx (-35850327/10000000000) (35850327/10000000000) pt437.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-158525309/250000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-1250490141/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-1951102661/2500000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-7732584079/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-1079383109/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-1050124651/10000000000) := imul_px (-1079383109/10000000000) (-1050124651/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-664243227/5000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1298719101/10000000000) := imul_px (-664243227/5000000000) (-1298719101/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-1770104227/5000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-2621854277/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (2235660053/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (125787327/400000000) := SI_step 30 hI30 hi31 (by norm_num)
  have e1 := imul_nx (1259719047/10000000000) (171478847/1000000000) hM hS31 (by norm_num)
  have e2 := imul_nn (31255029691/10000000000) (43973741669/10000000000) hT hI31 (by norm_num)
  have e3 := icmul (-33460876379/10000000000) (-32553864181/10000000000) (((31:ℕ)):ℝ) (by positivity) hr31 (by norm_num)
  have hPR : (-946127641/10000000000) ≤ PRe 31 σ t ∧ PRe 31 σ t ≤ (6567332979/5000000000) := iadd (-946127641/10000000000) (6567332979/5000000000) (iadd (16257374369/5000000000) (45688530139/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-49504577519/10000000000) (-7330822337/2000000000) hT hS31 (by norm_num)
  have f2 := imul_py (-1523205913/10000000000) (-1074164791/10000000000) hM hI31 (by norm_num)
  have f3 := icmul (-20591540037/5000000000) (-40260292131/10000000000) (((31:ℕ)):ℝ) (by positivity) hi31 (by norm_num)
  have hPI : (-8170120597/10000000000) ≤ PIm 31 σ t ∧ PIm 31 σ t ≤ (3026087151/5000000000) := isub (-8170120597/10000000000) (3026087151/5000000000) (isub (-6053801591/1250000000) (-8782726443/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (133/256) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (252276039/5000000000) (261413097/5000000000) hM hr31 (by norm_num)
  have u2 := imul_px (-9288458787/5000000000) (-567387023/312500000) hT hi31 (by norm_num)
  have hY := iadd (-2259045687/1250000000) (-8816779271/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-15093575841/10000000000) (-1835122311/1250000000) hT hr31 (by norm_num)
  have v2 := imul_nx (623993943/10000000000) (643485627/10000000000) hM hi31 (by norm_num)
  have hYI := isub (-3934265367/2500000000) (-15304972431/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2516479493/10000000000) (-77419281/312500000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-978952468709/5000000000) (-1956944218277/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (436882019/1000000000) (5462312699/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (25687942053/1250000000) (26416618981/1250000000) hw hr31 (by norm_num)
  have g2 := imul_px (-725660843/10000000000) (-283693511/5000000000) hwi hi31 (by norm_num)
  have hZ := iadd (204777875581/10000000000) (105382782413/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-589592807/10000000000) (-458780577/10000000000) hwi hr31 (by norm_num)
  have g4 := imul_nx (127076041793/5000000000) (130052509379/5000000000) hw hi31 (by norm_num)
  have hZI := isub (-52138922313/2000000000) (-254610864163/10000000000) g3 g4 (by norm_num)
  have hPR2 : (842112979/1000000000) ≤ PRe2 31 σ t ∧ PRe2 31 σ t ≤ (4547484561/2000000000) := PRe2_encl 31 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-1218426349/10000000000) ≤ PIm2 31 σ t ∧ PIm2 31 σ t ≤ (1323626723/1000000000) := PIm2_encl 31 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (842112979/1000000000)^2 ≤ PRe2 31 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 31 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 31 σ t (33/64) (133/256) (114553/8192) (713965/4194304) (842112979/1000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp31.2 hdR hdI (by norm_num)

end RB2_H_c55
end EM

#print axioms EM.RB2_H_c55.tile0
#print axioms EM.RB2_H_c55.tile1
#print axioms EM.RB2_H_c55.tile2
#print axioms EM.RB2_H_c55.tile3
#print axioms EM.RB2_H_c55.tile4
#print axioms EM.RB2_H_c55.tile5
#print axioms EM.RB2_H_c55.tile6
#print axioms EM.RB2_H_c55.tile7
#print axioms EM.RB2_H_c55.tile8
#print axioms EM.RB2_H_c55.tile9
