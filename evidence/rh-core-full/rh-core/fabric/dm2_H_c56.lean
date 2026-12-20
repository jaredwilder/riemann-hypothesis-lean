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
namespace RB2_H_c56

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

theorem pt0 : ((-2410058393/2500000000) ≤ Real.cos (6985/2048) ∧ Real.cos (6985/2048) ≤ (-9640233571/10000000000)) ∧ ((-2658175443/10000000000) ≤ Real.sin (6985/2048) ∧ Real.sin (6985/2048) ≤ (-1329087721/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (133/256) 133 256 (11703757/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 132 256 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-588437791/625000000) ≤ Real.cos (2865/1024) ∧ Real.cos (2865/1024) ≤ (-1883000931/2000000000)) ∧ ((842529203/2500000000) ≤ Real.sin (2865/1024) ∧ Real.sin (2865/1024) ≤ (3370116813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (133/256) 133 256 (9480699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 132 256 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((429345599/500000000) ≤ Real.cos (551/1024) ∧ Real.cos (551/1024) ≤ (8586911981/10000000000)) ∧ ((1281233357/2500000000) ≤ Real.sin (551/1024) ∧ Real.sin (551/1024) ≤ (5124933429/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (133/256) 133 256 (4082261/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 132 256 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-271642843/312500000) ≤ Real.cos (7493/2048) ∧ Real.cos (7493/2048) ≤ (-347702839/400000000)) ∧ ((-2471801461/5000000000) ≤ Real.sin (7493/2048) ∧ Real.sin (7493/2048) ≤ (-4943602921/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (133/256) 133 256 (7270813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 132 256 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9972120571/10000000000) ≤ Real.cos (12715/2048) ∧ Real.cos (12715/2048) ≤ (2493030143/2500000000)) ∧ ((-186549477/2500000000) ≤ Real.sin (12715/2048) ∧ Real.sin (12715/2048) ≤ (-746197907/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (133/256) 133 256 (6613721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 132 256 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-976805427/2000000000) ≤ Real.cos (2131/1024) ∧ Real.cos (2131/1024) ≤ (-2442013567/5000000000)) ∧ ((8726183527/10000000000) ≤ Real.sin (2131/1024) ∧ Real.sin (2131/1024) ≤ (1090772941/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (133/256) 133 256 (1526177/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 132 256 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-6915686497/10000000000) ≤ Real.cos (8087/2048) ∧ Real.cos (8087/2048) ≤ (-216115203/312500000)) ∧ ((-902888423/1250000000) ≤ Real.sin (8087/2048) ∧ Real.sin (8087/2048) ≤ (-7223107383/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (133/256) 133 256 (5695557/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 132 256 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((7728462533/10000000000) ≤ Real.cos (2865/512) ∧ Real.cos (2865/512) ≤ (3864231267/5000000000)) ∧ ((-6345933097/10000000000) ≤ Real.sin (2865/512) ∧ Real.sin (2865/512) ≤ (-793241637/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (133/256) 133 256 (1339371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 132 256 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((141317423/200000000) ≤ Real.cos (805/1024) ∧ Real.cos (805/1024) ≤ (7065871151/10000000000)) ∧ ((442266291/625000000) ≤ Real.sin (805/1024) ∧ Real.sin (805/1024) ≤ (7076260657/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (133/256) 133 256 (5072107/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 132 256 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1303187467/2500000000) ≤ Real.cos (1085/512) ∧ Real.cos (1085/512) ≤ (-5212749867/10000000000)) ∧ ((8533887673/10000000000) ≤ Real.sin (1085/512) ∧ Real.sin (1085/512) ≤ (4266943837/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (133/256) 133 256 (2413535/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 132 256 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9811744059/10000000000) ≤ Real.cos (427/128) ∧ Real.cos (427/128) ≤ (-4905872029/5000000000)) ∧ ((-965618783/5000000000) ≤ Real.sin (427/128) ∧ Real.sin (427/128) ≤ (-386247513/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (133/256) 133 256 (576715/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 132 256 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-2540086269/10000000000) ≤ Real.cos (9125/2048) ∧ Real.cos (9125/2048) ≤ (-635021567/2500000000)) ∧ ((-9672019529/10000000000) ≤ Real.sin (9125/2048) ∧ Real.sin (9125/2048) ≤ (-1209002441/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (133/256) 133 256 (4425795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 132 256 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((702788891/1000000000) ≤ Real.cos (11247/2048) ∧ Real.cos (11247/2048) ≤ (7027888911/10000000000)) ∧ ((-7113984641/10000000000) ≤ Real.sin (11247/2048) ∧ Real.sin (11247/2048) ≤ (-11115601/15625000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (133/256) 133 256 (2129317/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 132 256 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((2462535571/2500000000) ≤ Real.cos (355/2048) ∧ Real.cos (355/2048) ≤ (1970028457/2000000000)) ∧ ((215591373/1250000000) ≤ Real.sin (355/2048) ∧ Real.sin (355/2048) ≤ (344946197/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (133/256) 133 256 (4108691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 132 256 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((4747011471/10000000000) ≤ Real.cos (551/512) ∧ Real.cos (551/512) ≤ (296688217/625000000)) ∧ ((176029409/200000000) ≤ Real.sin (551/512) ∧ Real.sin (551/512) ≤ (8801470451/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (133/256) 133 256 (3973211/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 132 256 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-3457442157/10000000000) ≤ Real.cos (985/512) ∧ Real.cos (985/512) ≤ (-864360539/2500000000)) ∧ ((4691644001/5000000000) ≤ Real.sin (985/512) ∧ Real.sin (985/512) ≤ (9383288003/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (133/256) 133 256 (962505/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1946435/8388608) :=
  rpow_hi 17 (by norm_num) (33/64) 132 256 (1946435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9137206349/10000000000) ≤ Real.cos (5577/2048) ∧ Real.cos (5577/2048) ≤ (-2284301587/2500000000)) ∧ ((2031714801/5000000000) ≤ Real.sin (5577/2048) ∧ Real.sin (5577/2048) ≤ (4063429603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (133/256) 133 256 (934343/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3779813/16777216) :=
  rpow_hi 18 (by norm_num) (33/64) 132 256 (3779813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9434530637/10000000000) ≤ Real.cos (3563/1024) ∧ Real.cos (3563/1024) ≤ (-2358632659/2500000000)) ∧ ((-1657530669/5000000000) ≤ Real.sin (3563/1024) ∧ Real.sin (3563/1024) ≤ (-3315061337/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (133/256) 133 256 (3633851/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3675893/16777216) :=
  rpow_hi 19 (by norm_num) (33/64) 132 256 (3675893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-2465335299/5000000000) ≤ Real.cos (8595/2048) ∧ Real.cos (8595/2048) ≤ (-4930670597/10000000000)) ∧ ((-543744567/625000000) ≤ Real.sin (8595/2048) ∧ Real.sin (8595/2048) ≤ (-8699913071/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (133/256) 133 256 (3538293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3579947/16777216) :=
  rpow_hi 20 (by norm_num) (33/64) 132 256 (3579947/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((1657488039/10000000000) ≤ Real.cos (1249/256) ∧ Real.cos (1249/256) ≤ (41437201/250000000)) ∧ ((-197233601/200000000) ≤ Real.sin (1249/256) ∧ Real.sin (1249/256) ≤ (-9861680049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (133/256) 133 256 (862433/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (54547/262144) :=
  rpow_hi 21 (by norm_num) (33/64) 132 256 (54547/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((7293669691/10000000000) ≤ Real.cos (11325/2048) ∧ Real.cos (11325/2048) ≤ (1823417423/2500000000)) ∧ ((-1710306669/2500000000) ≤ Real.sin (11325/2048) ∧ Real.sin (11325/2048) ≤ (-273649067/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (133/256) 133 256 (841839/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1704133/8388608) :=
  rpow_hi 22 (by norm_num) (33/64) 132 256 (1704133/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((4956622823/5000000000) ≤ Real.cos (6299/1024) ∧ Real.cos (6299/1024) ≤ (9913245647/10000000000)) ∧ ((-82147941/625000000) ≤ Real.sin (6299/1024) ∧ Real.sin (6299/1024) ≤ (-262873411/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (133/256) 133 256 (3290481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (832759/4194304) :=
  rpow_hi 23 (by norm_num) (33/64) 132 256 (832759/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((4472736631/5000000000) ≤ Real.cos (949/2048) ∧ Real.cos (949/2048) ≤ (8945473263/10000000000)) ∧ ((4469732443/10000000000) ≤ Real.sin (949/2048) ∧ Real.sin (949/2048) ≤ (1117433111/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (804631/4194304) ≤ (((24:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (133/256) 133 256 (804631/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3258733/16777216) :=
  rpow_hi 24 (by norm_num) (33/64) 132 256 (3258733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((2556155583/5000000000) ≤ Real.cos (1059/1024) ∧ Real.cos (1059/1024) ≤ (5112311167/10000000000)) ∧ ((2148608191/2500000000) ≤ Real.sin (1059/1024) ∧ Real.sin (1059/1024) ≤ (1718886553/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (3150983/16777216) ≤ (((25:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (133/256) 133 256 (3150983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1595429/8388608) :=
  rpow_hi 25 (by norm_num) (33/64) 132 256 (1595429/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-1465367/125000000) ≤ Real.cos (3241/2048) ∧ Real.cos (3241/2048) ≤ (-117229359/10000000000)) ∧ ((249982821/250000000) ≤ Real.sin (3241/2048) ∧ Real.sin (3241/2048) ≤ (9999312841/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (3087427/16777216) ≤ (((26:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (133/256) 133 256 (3087427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (48859/262144) :=
  rpow_hi 26 (by norm_num) (33/64) 132 256 (48859/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-5137544627/10000000000) ≤ Real.cos (2161/1024) ∧ Real.cos (2161/1024) ≤ (-2568772313/5000000000)) ∧ ((4289686329/5000000000) ≤ Real.sin (2161/1024) ∧ Real.sin (2161/1024) ≤ (8579372659/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (378435/2097152) ≤ (((27:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (133/256) 133 256 (378435/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((27:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1533357/8388608) :=
  rpow_hi 27 (by norm_num) (33/64) 132 256 (1533357/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-4332991039/5000000000) ≤ Real.cos (1341/512) ∧ Real.cos (1341/512) ≤ (-8665982077/10000000000)) ∧ ((2495032797/5000000000) ≤ Real.sin (1341/512) ∧ Real.sin (1341/512) ≤ (998013119/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (46419/262144) ≤ (((28:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (133/256) 133 256 (46419/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((28:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3009743/16777216) :=
  rpow_hi 28 (by norm_num) (33/64) 132 256 (3009743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-9994966657/10000000000) ≤ Real.cos (6369/2048) ∧ Real.cos (6369/2048) ≤ (-78085677/78125000)) ∧ ((158620243/5000000000) ≤ Real.sin (6369/2048) ∧ Real.sin (6369/2048) ≤ (317240487/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (2917145/16777216) ≤ (((29:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (133/256) 133 256 (2917145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((29:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1477887/8388608) :=
  rpow_hi 29 (by norm_num) (33/64) 132 256 (1477887/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-225932587/250000000) ≤ Real.cos (1835/512) ∧ Real.cos (1835/512) ≤ (-9037303479/10000000000)) ∧ ((-4281021587/10000000000) ≤ Real.sin (1835/512) ∧ Real.sin (1835/512) ≤ (-2140510793/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (358277/2097152) ≤ (((30:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (133/256) 133 256 (358277/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((30:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2904555/16777216) :=
  rpow_hi 30 (by norm_num) (33/64) 132 256 (2904555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-6209142739/10000000000) ≤ Real.cos (8279/2048) ∧ Real.cos (8279/2048) ≤ (-3104571369/5000000000)) ∧ ((-1959696189/2500000000) ≤ Real.sin (8279/2048) ∧ Real.sin (8279/2048) ≤ (-1567756951/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (1408901/8388608) ≤ (((31:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (133/256) 133 256 (1408901/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((31:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (713965/4194304) :=
  rpow_hi 31 (by norm_num) (33/64) 132 256 (713965/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-89465787/400000000) ≤ Real.cos (9189/2048) ∧ Real.cos (9189/2048) ≤ (-1118322337/5000000000)) ∧ ((-1218332753/1250000000) ≤ Real.sin (9189/2048) ∧ Real.sin (9189/2048) ≤ (-9746662023/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (2771705/16777216) ≤ (((32:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 32 (by norm_num) (133/256) 133 256 (2771705/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((32:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2809489/16777216) :=
  rpow_hi 32 (by norm_num) (33/64) 132 256 (2809489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-4823347261/5000000000) ≤ Real.cos (1745/512) ∧ Real.cos (1745/512) ≤ (-9646694521/10000000000)) ∧ ((-1317315909/5000000000) ≤ Real.sin (1745/512) ∧ Real.sin (1745/512) ≤ (-2634631817/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 134 256 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((2:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5851881/8388608) :=
  rpow_hi 2 (by norm_num) (133/256) 133 256 (5851881/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-9403430729/10000000000) ≤ Real.cos (5723/2048) ∧ Real.cos (5723/2048) ≤ (-1175428841/1250000000)) ∧ ((425284657/1250000000) ≤ Real.sin (5723/2048) ∧ Real.sin (5723/2048) ≤ (3402277257/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 134 256 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((3:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (18517/32768) :=
  rpow_hi 3 (by norm_num) (133/256) 133 256 (18517/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((1722366721/2000000000) ≤ Real.cos (273/512) ∧ Real.cos (273/512) ≤ (4305916803/5000000000)) ∧ ((5082944219/10000000000) ≤ Real.sin (273/512) ∧ Real.sin (273/512) ≤ (254147211/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 134 256 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((4:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (8164527/16777216) :=
  rpow_hi 4 (by norm_num) (133/256) 133 256 (8164527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-8718998019/10000000000) ≤ Real.cos (3741/1024) ∧ Real.cos (3741/1024) ≤ (-4359499009/5000000000)) ∧ ((-195873729/400000000) ≤ Real.sin (3741/1024) ∧ Real.sin (3741/1024) ≤ (-612105403/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 134 256 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((5:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3635409/8388608) :=
  rpow_hi 5 (by norm_num) (133/256) 133 256 (3635409/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((249189429/250000000) ≤ Real.cos (12703/2048) ∧ Real.cos (12703/2048) ≤ (9967577161/10000000000)) ∧ ((-402307579/5000000000) ≤ Real.sin (12703/2048) ∧ Real.sin (12703/2048) ≤ (-804615157/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 134 256 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((6:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3306863/8388608) :=
  rpow_hi 6 (by norm_num) (133/256) 133 256 (3306863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-4828538299/10000000000) ≤ Real.cos (4249/2048) ∧ Real.cos (4249/2048) ≤ (-2414269149/5000000000)) ∧ ((8757009643/10000000000) ≤ Real.sin (4249/2048) ∧ Real.sin (4249/2048) ≤ (2189252411/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 134 256 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((7:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (6104713/16777216) :=
  rpow_hi 7 (by norm_num) (133/256) 133 256 (6104713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-6964901239/10000000000) ≤ Real.cos (8073/2048) ∧ Real.cos (8073/2048) ≤ (-3482450619/5000000000)) ∧ ((-1435132757/2000000000) ≤ Real.sin (8073/2048) ∧ Real.sin (8073/2048) ≤ (-896957973/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 134 256 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((8:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (2847781/8388608) :=
  rpow_hi 8 (by norm_num) (133/256) 133 256 (2847781/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((3840888327/5000000000) ≤ Real.cos (11445/2048) ∧ Real.cos (11445/2048) ≤ (1536355331/2000000000)) ∧ ((-6402367331/10000000000) ≤ Real.sin (11445/2048) ∧ Real.sin (11445/2048) ≤ (-640236733/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 134 256 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((9:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5357489/16777216) :=
  rpow_hi 9 (by norm_num) (133/256) 133 256 (5357489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((3560469121/5000000000) ≤ Real.cos (797/1024) ∧ Real.cos (797/1024) ≤ (7120938243/10000000000)) ∧ ((140416863/200000000) ≤ Real.sin (797/1024) ∧ Real.sin (797/1024) ≤ (7020843151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 134 256 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((10:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (317007/1048576) :=
  rpow_hi 10 (by norm_num) (133/256) 133 256 (317007/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-5145920469/10000000000) ≤ Real.cos (1081/512) ∧ Real.cos (1081/512) ≤ (-1286480117/2500000000)) ∧ ((4287175717/5000000000) ≤ Real.sin (1081/512) ∧ Real.sin (1081/512) ≤ (1714870287/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 134 256 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((11:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4827075/16777216) :=
  rpow_hi 11 (by norm_num) (133/256) 133 256 (4827075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-2456859157/2500000000) ≤ Real.cos (6815/2048) ∧ Real.cos (6815/2048) ≤ (-9827436627/10000000000)) ∧ ((-924863413/5000000000) ≤ Real.sin (6815/2048) ∧ Real.sin (6815/2048) ≤ (-73989073/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 134 256 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((12:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4613725/16777216) :=
  rpow_hi 12 (by norm_num) (133/256) 133 256 (4613725/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((-2624995051/10000000000) ≤ Real.cos (9107/2048) ∧ Real.cos (9107/2048) ≤ (-52499901/200000000)) ∧ ((-9649321271/10000000000) ≤ Real.sin (9107/2048) ∧ Real.sin (9107/2048) ≤ (-964932127/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 134 256 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((13:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (553225/2097152) :=
  rpow_hi 13 (by norm_num) (133/256) 133 256 (553225/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((6965093017/10000000000) ≤ Real.cos (11229/2048) ∧ Real.cos (11229/2048) ≤ (3482546509/5000000000)) ∧ ((-7175477633/10000000000) ≤ Real.sin (11229/2048) ∧ Real.sin (11229/2048) ≤ (-56058419/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 134 256 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((14:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4258639/16777216) :=
  rpow_hi 14 (by norm_num) (133/256) 133 256 (4258639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((986492041/1000000000) ≤ Real.cos (337/2048) ∧ Real.cos (337/2048) ≤ (9864920411/10000000000)) ∧ ((25595187/156250000) ≤ Real.sin (337/2048) ∧ Real.sin (337/2048) ≤ (1638091969/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (67/128) 134 256 (4065457/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((15:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (513587/2097152) :=
  rpow_hi 15 (by norm_num) (133/256) 133 256 (513587/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((2414230141/5000000000) ≤ Real.cos (2185/2048) ∧ Real.cos (2185/2048) ≤ (4828460283/10000000000)) ∧ ((437852633/500000000) ≤ Real.sin (2185/2048) ∧ Real.sin (2185/2048) ≤ (8757052661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (67/128) 134 256 (982603/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((16:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (124163/524288) :=
  rpow_hi 16 (by norm_num) (133/256) 133 256 (124163/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((-3370242629/10000000000) ≤ Real.cos (3921/2048) ∧ Real.cos (3921/2048) ≤ (-842560657/2500000000)) ∧ ((4707479809/5000000000) ≤ Real.sin (3921/2048) ∧ Real.sin (3921/2048) ≤ (9414959619/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (67/128) 134 256 (3807645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((17:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3850025/16777216) :=
  rpow_hi 17 (by norm_num) (133/256) 133 256 (3850025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((-2274778961/2500000000) ≤ Real.cos (2779/1024) ∧ Real.cos (2779/1024) ≤ (-9099115843/10000000000)) ∧ ((1037005631/2500000000) ≤ Real.sin (2779/1024) ∧ Real.sin (2779/1024) ≤ (165920901/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (67/128) 134 256 (923853/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((18:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3737377/16777216) :=
  rpow_hi 18 (by norm_num) (133/256) 133 256 (3737377/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((-4733226949/5000000000) ≤ Real.cos (3553/1024) ∧ Real.cos (3553/1024) ≤ (-9466453897/10000000000)) ∧ ((-3222770641/10000000000) ≤ Real.sin (3553/1024) ∧ Real.sin (3553/1024) ≤ (-40284633/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (67/128) 134 256 (3592295/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((19:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (56779/262144) :=
  rpow_hi 19 (by norm_num) (133/256) 133 256 (56779/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((-2507697113/5000000000) ≤ Real.cos (8575/2048) ∧ Real.cos (8575/2048) ≤ (-200615769/400000000)) ∧ ((-8651347917/10000000000) ≤ Real.sin (8575/2048) ∧ Real.sin (8575/2048) ≤ (-2162836979/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (67/128) 134 256 (3497129/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((20:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (1769149/8388608) :=
  rpow_hi 20 (by norm_num) (133/256) 133 256 (1769149/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((780552533/5000000000) ≤ Real.cos (2493/512) ∧ Real.cos (2493/512) ≤ (1561105067/10000000000)) ∧ ((-4938697981/5000000000) ≤ Real.sin (2493/512) ∧ Real.sin (2493/512) ≤ (-9877395961/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp151 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (67/128) 134 256 (852237/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((21:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3449737/16777216) :=
  rpow_hi 21 (by norm_num) (133/256) 133 256 (3449737/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt153 : ((7223138189/10000000000) ≤ Real.cos (1413/256) ∧ Real.cos (1413/256) ≤ (722313819/1000000000)) ∧ ((-3457827161/5000000000) ≤ Real.sin (1413/256) ∧ Real.sin (1413/256) ≤ (-6915654321/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp154 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (67/128) 134 256 (1663471/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((22:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3367361/16777216) :=
  rpow_hi 22 (by norm_num) (133/256) 133 256 (3367361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt156 : ((4949623669/5000000000) ≤ Real.cos (12577/2048) ∧ Real.cos (12577/2048) ≤ (9899247339/10000000000)) ∧ ((-1415945669/10000000000) ≤ Real.sin (12577/2048) ∧ Real.sin (12577/2048) ≤ (-353986417/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp157 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (67/128) 134 256 (3250425/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((23:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (1645243/8388608) :=
  rpow_hi 23 (by norm_num) (133/256) 133 256 (1645243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt159 : ((4496485459/5000000000) ≤ Real.cos (927/2048) ∧ Real.cos (927/2048) ≤ (8992970919/10000000000)) ∧ ((4373382451/10000000000) ≤ Real.sin (927/2048) ∧ Real.sin (927/2048) ≤ (1093345613/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp160 : (3178815/16777216) ≤ (((24:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (67/128) 134 256 (3178815/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((24:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3218529/16777216) :=
  rpow_hi 24 (by norm_num) (133/256) 133 256 (3218529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt162 : ((1040867487/2000000000) ≤ Real.cos (131/128) ∧ Real.cos (131/128) ≤ (1301084359/2500000000)) ∧ ((33355549/39062500) ≤ Real.sin (131/128) ∧ Real.sin (131/128) ≤ (1707804109/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp163 : (3111611/16777216) ≤ (((25:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (67/128) 134 256 (3111611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((25:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (787747/4194304) :=
  rpow_hi 25 (by norm_num) (133/256) 133 256 (787747/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt165 : ((-1226271/1250000000) ≤ Real.cos (3219/2048) ∧ Real.cos (3219/2048) ≤ (-9810167/10000000000)) ∧ ((2499998797/2500000000) ≤ Real.sin (3219/2048) ∧ Real.sin (3219/2048) ≤ (9999995189/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp166 : (1524191/8388608) ≤ (((26:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (67/128) 134 256 (1524191/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((26:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (385929/2097152) :=
  rpow_hi 26 (by norm_num) (133/256) 133 256 (385929/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt168 : ((-4036071/8000000) ≤ Real.cos (1075/512) ∧ Real.cos (1075/512) ≤ (-5045088749/10000000000)) ∧ ((4317032531/5000000000) ≤ Real.sin (1075/512) ∧ Real.sin (1075/512) ≤ (8634065063/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp169 : (2988753/16777216) ≤ (((27:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 27 (by norm_num) (67/128) 134 256 (2988753/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((27:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3027485/16777216) :=
  rpow_hi 27 (by norm_num) (133/256) 133 256 (3027485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt171 : ((-861187889/1000000000) ≤ Real.cos (2671/1024) ∧ Real.cos (2671/1024) ≤ (-8611878889/10000000000)) ∧ ((5082867497/10000000000) ≤ Real.sin (2671/1024) ∧ Real.sin (2671/1024) ≤ (2541433749/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp172 : (2932397/16777216) ≤ (((28:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 28 (by norm_num) (67/128) 134 256 (2932397/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((28:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (2970821/16777216) :=
  rpow_hi 28 (by norm_num) (133/256) 133 256 (2970821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt174 : ((-124884671/125000000) ≤ Real.cos (3173/1024) ∧ Real.cos (3173/1024) ≤ (-9990773679/10000000000)) ∧ ((214733141/5000000000) ≤ Real.sin (3173/1024) ∧ Real.sin (3173/1024) ≤ (429466283/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp175 : (1439513/8388608) ≤ (((29:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 29 (by norm_num) (67/128) 134 256 (1439513/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((29:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (1458575/8388608) :=
  rpow_hi 29 (by norm_num) (133/256) 133 256 (1458575/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt177 : ((-4542405223/5000000000) ≤ Real.cos (7317/2048) ∧ Real.cos (7317/2048) ≤ (-1816962089/2000000000)) ∧ ((-4179260601/10000000000) ≤ Real.sin (7317/2048) ∧ Real.sin (7317/2048) ≤ (-20896303/50000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp178 : (2828387/16777216) ≤ (((30:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 30 (by norm_num) (67/128) 134 256 (2828387/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((30:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (2866221/16777216) :=
  rpow_hi 30 (by norm_num) (133/256) 133 256 (2866221/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (2780257/16777216) ≤ (((31:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 31 (by norm_num) (67/128) 134 256 (2780257/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((31:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (2817807/16777216) :=
  rpow_hi 31 (by norm_num) (133/256) 133 256 (2817807/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (2734435/16777216) ≤ (((32:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 32 (by norm_num) (67/128) 134 256 (2734435/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (((32:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (1385855/8388608) :=
  rpow_hi 32 (by norm_num) (133/256) 133 256 (1385855/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt184 : ((-9658179309/10000000000) ≤ Real.cos (6971/2048) ∧ Real.cos (6971/2048) ≤ (-2414544827/2500000000)) ∧ ((-1296106907/5000000000) ≤ Real.sin (6971/2048) ∧ Real.sin (6971/2048) ≤ (-2592213813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp185 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (135/256) 135 256 (5820275/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 134 256 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt187 : ((-9378259711/10000000000) ≤ Real.cos (1427/512) ∧ Real.cos (1427/512) ≤ (-937825971/1000000000)) ∧ ((433882271/1250000000) ≤ Real.sin (1427/512) ∧ Real.sin (1427/512) ≤ (3471058169/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp188 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (135/256) 135 256 (2349919/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 134 256 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt190 : ((346246989/400000000) ≤ Real.cos (537/1024) ∧ Real.cos (537/1024) ≤ (4328087363/5000000000)) ∧ ((5007058929/10000000000) ≤ Real.sin (537/1024) ∧ Real.sin (537/1024) ≤ (500705893/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp191 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (135/256) 135 256 (4038287/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 134 256 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt193 : ((-8771096757/10000000000) ≤ Real.cos (1865/512) ∧ Real.cos (1865/512) ≤ (-2192774189/2500000000)) ∧ ((-2401450691/5000000000) ≤ Real.sin (1865/512) ∧ Real.sin (1865/512) ≤ (-4802901381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp194 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (135/256) 135 256 (1794991/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 134 256 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt196 : ((248936597/250000000) ≤ Real.cos (12679/2048) ∧ Real.cos (12679/2048) ≤ (9957463881/10000000000)) ∧ ((-460682391/5000000000) ≤ Real.sin (12679/2048) ∧ Real.sin (12679/2048) ≤ (-921364781/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp197 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (135/256) 135 256 (3260893/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 134 256 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt199 : ((-2358489603/5000000000) ≤ Real.cos (4223/2048) ∧ Real.cos (4223/2048) ≤ (-943395841/2000000000)) ∧ ((8817602121/10000000000) ≤ Real.sin (4223/2048) ∧ Real.sin (4223/2048) ≤ (4408801061/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp200 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (135/256) 135 256 (6012603/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 134 256 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt202 : ((-7062352031/10000000000) ≤ Real.cos (8045/2048) ∧ Real.cos (8045/2048) ≤ (-706235203/1000000000)) ∧ ((-110621451/156250000) ≤ Real.sin (8045/2048) ∧ Real.sin (8045/2048) ≤ (-7079772863/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp203 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (135/256) 135 256 (5603777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 134 256 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt205 : ((3795175519/5000000000) ≤ Real.cos (1427/256) ∧ Real.cos (1427/256) ≤ (7590351039/10000000000)) ∧ ((-1302099399/2000000000) ≤ Real.sin (1427/256) ∧ Real.sin (1427/256) ≤ (-3255248497/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp206 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (135/256) 135 256 (5266303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (((9:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (5311703/16777216) :=
  rpow_hi 9 (by norm_num) (67/128) 134 256 (5311703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt208 : ((903298869/1250000000) ≤ Real.cos (1563/2048) ∧ Real.cos (1563/2048) ≤ (7226390953/10000000000)) ∧ ((3456127667/5000000000) ≤ Real.sin (1563/2048) ∧ Real.sin (1563/2048) ≤ (1382451067/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp209 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (135/256) 135 256 (4981681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (((10:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (628337/2097152) :=
  rpow_hi 10 (by norm_num) (67/128) 134 256 (628337/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt211 : ((-312943593/625000000) ≤ Real.cos (4291/2048) ∧ Real.cos (4291/2048) ≤ (-5007097487/10000000000)) ∧ ((8656152421/10000000000) ≤ Real.sin (4291/2048) ∧ Real.sin (4291/2048) ≤ (4328076211/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp212 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (135/256) 135 256 (1184371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (((11:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (597759/2097152) :=
  rpow_hi 11 (by norm_num) (67/128) 134 256 (597759/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt214 : ((-9855964747/10000000000) ≤ Real.cos (3391/1024) ∧ Real.cos (3391/1024) ≤ (-4927982373/5000000000)) ∧ ((-211392663/1250000000) ≤ Real.sin (3391/1024) ∧ Real.sin (3391/1024) ≤ (-1691141303/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp215 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (135/256) 135 256 (4525017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (((12:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2284579/8388608) :=
  rpow_hi 12 (by norm_num) (67/128) 134 256 (2284579/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt217 : ((-2784819771/10000000000) ≤ Real.cos (9073/2048) ∧ Real.cos (9073/2048) ≤ (-278481977/1000000000)) ∧ ((-192088291/200000000) ≤ Real.sin (9073/2048) ∧ Real.sin (9073/2048) ≤ (-9604414549/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp218 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (135/256) 135 256 (2168995/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (((13:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2190839/8388608) :=
  rpow_hi 13 (by norm_num) (67/128) 134 256 (2190839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt220 : ((6841454097/10000000000) ≤ Real.cos (5597/1024) ∧ Real.cos (5597/1024) ≤ (3420727049/5000000000)) ∧ ((-7293456371/10000000000) ≤ Real.sin (5597/1024) ∧ Real.sin (5597/1024) ≤ (-729345637/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp221 : (2085865/8388608) ≤ (((14:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (135/256) 135 256 (2085865/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (((14:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4214963/16777216) :=
  rpow_hi 14 (by norm_num) (67/128) 134 256 (4214963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt223 : ((2473225837/2500000000) ≤ Real.cos (75/512) ∧ Real.cos (75/512) ≤ (9892903349/10000000000)) ∧ ((729805339/5000000000) ≤ Real.sin (75/512) ∧ Real.sin (75/512) ≤ (1459610679/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp224 : (2011339/8388608) ≤ (((15:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (135/256) 135 256 (2011339/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (((15:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2032731/8388608) :=
  rpow_hi 15 (by norm_num) (67/128) 134 256 (2032731/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt226 : ((199434887/400000000) ≤ Real.cos (537/512) ∧ Real.cos (537/512) ≤ (311617011/625000000)) ∧ ((866839539/1000000000) ≤ Real.sin (537/512) ∧ Real.sin (537/512) ≤ (8668395391/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp227 : (1944037/8388608) ≤ (((16:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (135/256) 135 256 (1944037/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (((16:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3930417/16777216) :=
  rpow_hi 16 (by norm_num) (67/128) 134 256 (3930417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt229 : ((-399372611/1250000000) ≤ Real.cos (3883/2048) ∧ Real.cos (3883/2048) ≤ (-3194980887/10000000000)) ∧ ((9475869201/10000000000) ≤ Real.sin (3883/2048) ∧ Real.sin (3883/2048) ≤ (4737934601/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp230 : (1882869/8388608) ≤ (((17:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (135/256) 135 256 (1882869/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (((17:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1903825/8388608) :=
  rpow_hi 17 (by norm_num) (67/128) 134 256 (1903825/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt232 : ((-9018480177/10000000000) ≤ Real.cos (5519/2048) ∧ Real.cos (5519/2048) ≤ (-563655011/625000000)) ∧ ((864106829/2000000000) ≤ Real.sin (5519/2048) ∧ Real.sin (5519/2048) ≤ (2160267073/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp233 : (913481/4194304) ≤ (((18:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (135/256) 135 256 (913481/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp234 : (((18:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3695417/16777216) :=
  rpow_hi 18 (by norm_num) (67/128) 134 256 (3695417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt235 : ((-952758911/1000000000) ≤ Real.cos (3533/1024) ∧ Real.cos (3533/1024) ≤ (-9527589109/10000000000)) ∧ ((-3037276043/10000000000) ≤ Real.sin (3533/1024) ∧ Real.sin (3533/1024) ≤ (-1518638021/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp236 : (1775607/8388608) ≤ (((19:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (135/256) 135 256 (1775607/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp237 : (((19:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (898075/4194304) :=
  rpow_hi 19 (by norm_num) (67/128) 134 256 (898075/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt238 : ((-2593786791/5000000000) ≤ Real.cos (4267/1024) ∧ Real.cos (4267/1024) ≤ (-5187573581/10000000000)) ∧ ((-8549215189/10000000000) ≤ Real.sin (4267/1024) ∧ Real.sin (4267/1024) ≤ (-2137303797/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp239 : (864111/4194304) ≤ (((20:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (135/256) 135 256 (864111/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp240 : (((20:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1748567/8388608) :=
  rpow_hi 20 (by norm_num) (67/128) 134 256 (1748567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt241 : ((170383077/1250000000) ≤ Real.cos (9931/2048) ∧ Real.cos (9931/2048) ≤ (1363064617/10000000000)) ∧ ((-1238333399/1250000000) ≤ Real.sin (9931/2048) ∧ Real.sin (9931/2048) ≤ (-9906667191/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp242 : (3368647/16777216) ≤ (((21:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (135/256) 135 256 (3368647/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp243 : (((21:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3408953/16777216) :=
  rpow_hi 21 (by norm_num) (67/128) 134 256 (3408953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt244 : ((3539902161/5000000000) ≤ Real.cos (5631/1024) ∧ Real.cos (5631/1024) ≤ (7079804323/10000000000)) ∧ ((-3531160247/5000000000) ≤ Real.sin (5631/1024) ∧ Real.sin (5631/1024) ≤ (-7062320493/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp245 : (821753/4194304) ≤ (((22:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (135/256) 135 256 (821753/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp246 : (((22:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3326947/16777216) :=
  rpow_hi 22 (by norm_num) (67/128) 134 256 (3326947/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt247 : ((4933669151/5000000000) ≤ Real.cos (6267/1024) ∧ Real.cos (6267/1024) ≤ (9867338303/10000000000)) ∧ ((-324692767/2000000000) ≤ Real.sin (6267/1024) ∧ Real.sin (6267/1024) ≤ (-811731917/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp248 : (401357/2097152) ≤ (((23:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (135/256) 135 256 (401357/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp249 : (((23:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1625215/8388608) :=
  rpow_hi 23 (by norm_num) (67/128) 134 256 (1625215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt250 : ((2270190529/2500000000) ≤ Real.cos (885/2048) ∧ Real.cos (885/2048) ≤ (9080762117/10000000000)) ∧ ((4188049591/10000000000) ≤ Real.sin (885/2048) ∧ Real.sin (885/2048) ≤ (523506199/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp251 : (784899/4194304) ≤ (((24:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (135/256) 135 256 (784899/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp252 : (((24:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (794705/4194304) :=
  rpow_hi 24 (by norm_num) (67/128) 134 256 (794705/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt253 : ((5382463251/10000000000) ≤ Real.cos (2053/2048) ∧ Real.cos (2053/2048) ≤ (1345615813/2500000000)) ∧ ((8427875731/10000000000) ≤ Real.sin (2053/2048) ∧ Real.sin (2053/2048) ≤ (2106968933/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp254 : (768183/4194304) ≤ (((25:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (135/256) 135 256 (768183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp255 : (((25:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (48619/262144) :=
  rpow_hi 25 (by norm_num) (67/128) 134 256 (48619/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt256 : ((41003843/2000000000) ≤ Real.cos (3175/2048) ∧ Real.cos (3175/2048) ≤ (12813701/625000000)) ∧ ((1999579627/2000000000) ≤ Real.sin (3175/2048) ∧ Real.sin (3175/2048) ≤ (1249737267/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp257 : (376229/2097152) ≤ (((26:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (135/256) 135 256 (376229/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp258 : (((26:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3048387/16777216) :=
  rpow_hi 26 (by norm_num) (67/128) 134 256 (3048387/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt259 : ((-4858441221/10000000000) ≤ Real.cos (133/64) ∧ Real.cos (133/64) ≤ (-242922061/500000000)) ∧ ((8740454731/10000000000) ≤ Real.sin (133/64) ∧ Real.sin (133/64) ≤ (2185113683/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp260 : (1475261/8388608) ≤ (((27:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (135/256) 135 256 (1475261/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp261 : (((27:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1494379/8388608) :=
  rpow_hi 27 (by norm_num) (67/128) 134 256 (1494379/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt262 : ((-4249062481/5000000000) ≤ Real.cos (5297/2048) ∧ Real.cos (5297/2048) ≤ (-8498124961/10000000000)) ∧ ((5270851177/10000000000) ≤ Real.sin (5297/2048) ∧ Real.sin (5297/2048) ≤ (2635425589/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp263 : (2894475/16777216) ≤ (((28:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (135/256) 135 256 (2894475/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp264 : (((28:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1466201/8388608) :=
  rpow_hi 28 (by norm_num) (67/128) 134 256 (1466201/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt265 : ((-2412955471/2500000000) ≤ Real.cos (109/32) ∧ Real.cos (109/32) ≤ (-9651821883/10000000000)) ∧ ((-653946401/2500000000) ≤ Real.sin (109/32) ∧ Real.sin (109/32) ≤ (-2615785603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt266 : ((-75120551/80000000) ≤ Real.cos (5715/2048) ∧ Real.cos (5715/2048) ≤ (-4695034437/5000000000)) ∧ ((859745839/2500000000) ≤ Real.sin (5715/2048) ∧ Real.sin (5715/2048) ≤ (3438983357/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt267 : ((1726817507/2000000000) ≤ Real.cos (1083/2048) ∧ Real.cos (1083/2048) ≤ (539630471/625000000)) ∧ ((5045050289/10000000000) ≤ Real.sin (1083/2048) ∧ Real.sin (1083/2048) ≤ (504505029/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt268 : ((-8745173531/10000000000) ≤ Real.cos (7471/2048) ∧ Real.cos (7471/2048) ≤ (-874517353/1000000000)) ∧ ((-242497113/500000000) ≤ Real.sin (7471/2048) ∧ Real.sin (7471/2048) ≤ (-4849942259/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt269 : ((9962691541/10000000000) ≤ Real.cos (12691/2048) ∧ Real.cos (12691/2048) ≤ (4981345771/5000000000)) ∧ ((-172600957/2000000000) ≤ Real.sin (12691/2048) ∧ Real.sin (12691/2048) ≤ (-53937799/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt270 : ((-1193213727/2500000000) ≤ Real.cos (1059/512) ∧ Real.cos (1059/512) ≤ (-4772854907/10000000000)) ∧ ((8787482917/10000000000) ≤ Real.sin (1059/512) ∧ Real.sin (1059/512) ≤ (4393741459/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt271 : ((-7013790511/10000000000) ≤ Real.cos (8059/2048) ∧ Real.cos (8059/2048) ≤ (-701379051/1000000000)) ∧ ((-7127884867/10000000000) ≤ Real.sin (8059/2048) ∧ Real.sin (8059/2048) ≤ (-3563942433/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt272 : ((238682229/312500000) ≤ Real.cos (11431/2048) ∧ Real.cos (11431/2048) ≤ (7637831329/10000000000)) ∧ ((-1613682369/2500000000) ≤ Real.sin (11431/2048) ∧ Real.sin (11431/2048) ≤ (-258189179/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt273 : ((448260561/625000000) ≤ Real.cos (1579/2048) ∧ Real.cos (1579/2048) ≤ (7172168977/10000000000)) ∧ ((3484249997/5000000000) ≤ Real.sin (1579/2048) ∧ Real.sin (1579/2048) ≤ (1393699999/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt274 : ((-5074570187/10000000000) ≤ Real.cos (4307/2048) ∧ Real.cos (4307/2048) ≤ (-2537285093/5000000000)) ∧ ((8616770707/10000000000) ≤ Real.sin (4307/2048) ∧ Real.sin (4307/2048) ≤ (2154192677/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt275 : ((-4921226031/5000000000) ≤ Real.cos (3399/1024) ∧ Real.cos (3399/1024) ≤ (-9842452061/10000000000)) ∧ ((-442022159/2500000000) ≤ Real.sin (3399/1024) ∧ Real.sin (3399/1024) ≤ (-353617727/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt276 : ((-1352500301/5000000000) ≤ Real.cos (4545/1024) ∧ Real.cos (4545/1024) ≤ (-2705000601/10000000000)) ∧ ((-481359979/500000000) ≤ Real.sin (4545/1024) ∧ Real.sin (4545/1024) ≤ (-9627199579/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt277 : ((6901759091/10000000000) ≤ Real.cos (11211/2048) ∧ Real.cos (11211/2048) ≤ (1725439773/2500000000)) ∧ ((-361820817/500000000) ≤ Real.sin (11211/2048) ∧ Real.sin (11211/2048) ≤ (-7236416339/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt278 : ((9878936499/10000000000) ≤ Real.cos (319/2048) ∧ Real.cos (319/2048) ≤ (19757873/20000000)) ∧ ((1551326413/10000000000) ≤ Real.sin (319/2048) ∧ Real.sin (319/2048) ≤ (775663207/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt279 : ((981898703/2000000000) ≤ Real.cos (1083/1024) ∧ Real.cos (1083/1024) ≤ (1227373379/2500000000)) ∧ ((2177970291/2500000000) ≤ Real.sin (1083/1024) ∧ Real.sin (1083/1024) ≤ (1742376233/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt280 : ((-328275303/1000000000) ≤ Real.cos (1951/1024) ∧ Real.cos (1951/1024) ≤ (-3282753029/10000000000)) ∧ ((9445820903/10000000000) ≤ Real.sin (1951/1024) ∧ Real.sin (1951/1024) ≤ (1180727613/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt281 : ((-9058174579/10000000000) ≤ Real.cos (2769/1024) ∧ Real.cos (2769/1024) ≤ (-4529087289/5000000000)) ∧ ((4236681873/10000000000) ≤ Real.sin (2769/1024) ∧ Real.sin (2769/1024) ≤ (2118340937/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt282 : ((-1187184297/1250000000) ≤ Real.cos (3543/1024) ∧ Real.cos (3543/1024) ≤ (-15195959/16000000)) ∧ ((-3130172599/10000000000) ≤ Real.sin (3543/1024) ∧ Real.sin (3543/1024) ≤ (-1565086299/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt283 : ((-2551919559/5000000000) ≤ Real.cos (4277/1024) ∧ Real.cos (4277/1024) ≤ (-5103839117/10000000000)) ∧ ((-8599466627/10000000000) ≤ Real.sin (4277/1024) ∧ Real.sin (4277/1024) ≤ (-4299733313/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt284 : ((9123393/62500000) ≤ Real.cos (9951/2048) ∧ Real.cos (9951/2048) ≤ (1459742881/10000000000)) ∧ ((-9892883843/10000000000) ≤ Real.sin (9951/2048) ∧ Real.sin (9951/2048) ≤ (-4946441921/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt285 : ((3575923617/5000000000) ≤ Real.cos (11283/2048) ∧ Real.cos (11283/2048) ≤ (1430369447/2000000000)) ∧ ((-1747338711/2500000000) ≤ Real.sin (11283/2048) ∧ Real.sin (11283/2048) ≤ (-6989354843/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt286 : ((4942104103/5000000000) ≤ Real.cos (3139/512) ∧ Real.cos (3139/512) ≤ (9884208207/10000000000)) ∧ ((-1517375407/10000000000) ≤ Real.sin (3139/512) ∧ Real.sin (3139/512) ≤ (-758687703/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt287 : ((4518670809/5000000000) ≤ Real.cos (453/1024) ∧ Real.cos (453/1024) ≤ (9037341619/10000000000)) ∧ ((2140470537/5000000000) ≤ Real.sin (453/1024) ∧ Real.sin (453/1024) ≤ (171237643/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt288 : ((264581031/500000000) ≤ Real.cos (2075/2048) ∧ Real.cos (2075/2048) ≤ (5291620621/10000000000)) ∧ ((8485207787/10000000000) ≤ Real.sin (2075/2048) ∧ Real.sin (2075/2048) ≤ (2121301947/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt289 : ((19522031/2000000000) ≤ Real.cos (3197/2048) ∧ Real.cos (3197/2048) ≤ (24402539/2500000000)) ∧ ((9999523601/10000000000) ≤ Real.sin (3197/2048) ∧ Real.sin (3197/2048) ≤ (4999761801/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt290 : ((-4952050703/10000000000) ≤ Real.cos (2139/1024) ∧ Real.cos (2139/1024) ≤ (-2476025351/5000000000)) ∧ ((33936567/39062500) ≤ Real.sin (2139/1024) ∧ Real.sin (2139/1024) ≤ (8687761153/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt291 : ((-8554254031/10000000000) ≤ Real.cos (5319/2048) ∧ Real.cos (5319/2048) ≤ (-855425403/1000000000)) ∧ ((517926037/1000000000) ≤ Real.sin (5319/2048) ∧ Real.sin (5319/2048) ≤ (5179260371/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt292 : ((-4992791963/5000000000) ≤ Real.cos (1581/512) ∧ Real.cos (1581/512) ≤ (-399423357/400000000)) ∧ ((536762203/10000000000) ≤ Real.sin (1581/512) ∧ Real.sin (1581/512) ≤ (134190551/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp293 : (2841405/16777216) ≤ (((29:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (135/256) 135 256 (2841405/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp294 : (((29:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2879031/16777216) :=
  rpow_hi 29 (by norm_num) (67/128) 134 256 (2879031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp295 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 136 256 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp296 : (((2:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (11640555/16777216) :=
  rpow_hi 2 (by norm_num) (135/256) 135 256 (11640555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp297 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 136 256 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp298 : (((3:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (9399681/16777216) :=
  rpow_hi 3 (by norm_num) (135/256) 135 256 (9399681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp299 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 136 256 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp300 : (((4:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (8076579/16777216) :=
  rpow_hi 4 (by norm_num) (135/256) 135 256 (8076579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp301 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 136 256 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp302 : (((5:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (7179969/16777216) :=
  rpow_hi 5 (by norm_num) (135/256) 135 256 (7179969/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp303 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 136 256 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp304 : (((6:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (6521791/16777216) :=
  rpow_hi 6 (by norm_num) (135/256) 135 256 (6521791/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp305 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 136 256 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp306 : (((7:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (93947/262144) :=
  rpow_hi 7 (by norm_num) (135/256) 135 256 (93947/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp307 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 136 256 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp308 : (((8:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2801891/8388608) :=
  rpow_hi 8 (by norm_num) (135/256) 135 256 (2801891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp309 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 136 256 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp310 : (((9:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (1316577/4194304) :=
  rpow_hi 9 (by norm_num) (135/256) 135 256 (1316577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp311 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 136 256 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp312 : (((10:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2490843/8388608) :=
  rpow_hi 10 (by norm_num) (135/256) 135 256 (2490843/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp313 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 136 256 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp314 : (((11:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4737489/16777216) :=
  rpow_hi 11 (by norm_num) (135/256) 135 256 (4737489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp315 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 136 256 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp316 : (((12:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2262511/8388608) :=
  rpow_hi 12 (by norm_num) (135/256) 135 256 (2262511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp317 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 136 256 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp318 : (((13:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4337995/16777216) :=
  rpow_hi 13 (by norm_num) (135/256) 135 256 (4337995/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp319 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 136 256 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp320 : (((14:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4171735/16777216) :=
  rpow_hi 14 (by norm_num) (135/256) 135 256 (4171735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp321 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 136 256 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp322 : (((15:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4022683/16777216) :=
  rpow_hi 15 (by norm_num) (135/256) 135 256 (4022683/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp323 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 136 256 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp324 : (((16:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3888079/16777216) :=
  rpow_hi 16 (by norm_num) (135/256) 135 256 (3888079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp325 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (17/32) 136 256 (3724291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp326 : (((17:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3765743/16777216) :=
  rpow_hi 17 (by norm_num) (135/256) 135 256 (3765743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp327 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (17/32) 136 256 (3612901/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp328 : (((18:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3653929/16777216) :=
  rpow_hi 18 (by norm_num) (135/256) 135 256 (3653929/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp329 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 19 (by norm_num) (17/32) 136 256 (3510603/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp330 : (((19:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3551219/16777216) :=
  rpow_hi 19 (by norm_num) (135/256) 135 256 (3551219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp331 : (427029/2097152) ≤ (((20:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 20 (by norm_num) (17/32) 136 256 (427029/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp332 : (((20:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3456449/16777216) :=
  rpow_hi 20 (by norm_num) (135/256) 135 256 (3456449/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp333 : (1664411/8388608) ≤ (((21:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 21 (by norm_num) (17/32) 136 256 (1664411/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp334 : (((21:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (842163/4194304) :=
  rpow_hi 21 (by norm_num) (135/256) 135 256 (842163/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp335 : (1623781/8388608) ≤ (((22:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 22 (by norm_num) (17/32) 136 256 (1623781/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp336 : (((22:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3287017/16777216) :=
  rpow_hi 22 (by norm_num) (135/256) 135 256 (3287017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp337 : (1585885/8388608) ≤ (((23:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 23 (by norm_num) (17/32) 136 256 (1585885/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp338 : (((23:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3210861/16777216) :=
  rpow_hi 23 (by norm_num) (135/256) 135 256 (3210861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp339 : (3100861/16777216) ≤ (((24:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 24 (by norm_num) (17/32) 136 256 (3100861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp340 : (((24:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3139601/16777216) :=
  rpow_hi 24 (by norm_num) (135/256) 135 256 (3139601/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp341 : (1517169/8388608) ≤ (((25:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 25 (by norm_num) (17/32) 136 256 (1517169/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp342 : (((25:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3072737/16777216) :=
  rpow_hi 25 (by norm_num) (135/256) 135 256 (3072737/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp343 : (371471/2097152) ≤ (((26:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 26 (by norm_num) (17/32) 136 256 (371471/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp344 : (((26:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3009837/16777216) :=
  rpow_hi 26 (by norm_num) (135/256) 135 256 (3009837/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp345 : (2912779/16777216) ≤ (((27:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 27 (by norm_num) (17/32) 136 256 (2912779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp346 : (((27:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2950527/16777216) :=
  rpow_hi 27 (by norm_num) (135/256) 135 256 (2950527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp347 : (2857043/16777216) ≤ (((28:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 28 (by norm_num) (17/32) 136 256 (2857043/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp348 : (((28:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (180905/1048576) :=
  rpow_hi 28 (by norm_num) (135/256) 135 256 (180905/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp349 : (1395529/8388608) ≤ (((30:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (135/256) 135 256 (1395529/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp350 : (((30:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (353549/2097152) :=
  rpow_hi 30 (by norm_num) (67/128) 134 256 (353549/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp351 : (2743211/16777216) ≤ (((31:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (135/256) 135 256 (2743211/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp352 : (((31:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1390131/8388608) :=
  rpow_hi 31 (by norm_num) (67/128) 134 256 (1390131/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp353 : (2804275/16777216) ≤ (((29:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 29 (by norm_num) (17/32) 136 256 (2804275/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp354 : (((29:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (1420705/8388608) :=
  rpow_hi 29 (by norm_num) (135/256) 135 256 (1420705/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (114553/8192) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114553/8192) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (39701044487288365371/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (39701044487288365371/4096000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3575069/1048576) (3577571/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6985/2048) (1251/1048576) (by norm_num) hx2
  have hc2r : (-96434049/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4818527691/5000000000) := cos_encl2 _ (6985/2048) (isub (-96434049/100000000) (-4818527691/5000000000) (imul_py (-2410058393/2500000000) (-964022671/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-3097/9765625) (3097/9765625) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2669676691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1323336151/5000000000) := sin_encl2 _ (6985/2048) (iadd (-2669676691/10000000000) (-1323336151/5000000000) (imul_py (-2658175443/10000000000) (-53163471/200000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-179707/156250000) (179707/156250000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-96434049/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4818527691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2669676691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1323336151/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3372732699/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1680698311/2500000000) := imul_px (-3372732699/5000000000) (-1680698311/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-933706089/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1846314041/10000000000) := imul_px (-933706089/5000000000) (-1846314041/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1627267301/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (819301689/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-933706089/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1846314041/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (62924666751845620717/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (62924666751845620717/4096000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (366475/131072) (366965/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2865/1024) (245/131072) (by norm_num) hx3
  have hc3r : (-2355326021/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9408688779/10000000000) := cos_encl2 _ (2865/1024) (isub (-2355326021/2500000000) (-9408688779/10000000000) (imul_py (-588437791/625000000) (-9414988207/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-1574857/2500000000) (1574857/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3352512381/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (846928839/2500000000) := sin_encl2 _ (2865/1024) (iadd (3352512381/10000000000) (846928839/2500000000) (imul_nn (842527731/2500000000) (3370116813/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-17598543/10000000000) (17598543/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2355326021/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9408688779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3352512381/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (846928839/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5346819137/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5316790717/10000000000) := imul_px (-5346819137/10000000000) (-5316790717/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (473620903/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (961305417/5000000000) := imul_nn (473620903/2500000000) (961305417/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-418456907/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-2039583961/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (13535717/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (76296793/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (79402088974629997887/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (79402088974629997887/4096000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (140435/262144) (141677/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (551/1024) (621/262144) (by norm_num) hx4
  have hc4r : (8574747291/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (343962103/400000000) := cos_encl2 _ (551/1024) (isub (8574747291/10000000000) (343962103/400000000) (imul_nn (1717377577/2000000000) (8586911981/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-6070297/5000000000) (6070297/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5104577279/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5145275197/10000000000) := sin_encl2 _ (551/1024) (iadd (5104577279/10000000000) (5145275197/10000000000) (imul_nn (5124919047/10000000000) (5124933429/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2542721/1250000000) (2542721/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8574747291/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (343962103/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5104577279/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5145275197/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4172844463/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (525924703/1250000000) := imul_nn (4172844463/10000000000) (525924703/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (2484109013/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2517512069/10000000000) := imul_nn (2484109013/10000000000) (2517512069/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (260069991/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2167813663/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2511180447/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1296904431/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (184365941182956579351/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (184365941182956579351/8192000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3833617/1048576) (3839215/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7493/2048) (2799/1048576) (by norm_num) hx5
  have hc5r : (-4352883553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2169835969/2500000000) := cos_encl2 _ (7493/2048) (isub (-4352883553/5000000000) (-2169835969/2500000000) (imul_py (-271642843/312500000) (-4346270003/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-1319613/1000000000) (1319613/1000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4966806301/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920381929/10000000000) := sin_encl2 _ (7493/2048) (iadd (-4966806301/10000000000) (-4920381929/10000000000) (imul_py (-2471801461/5000000000) (-1235896327/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-23203379/10000000000) (23203379/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4352883553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2169835969/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4966806301/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4920381929/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3796652027/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-752280787/2000000000) := imul_px (-3796652027/10000000000) (-752280787/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-135378903/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-213236671/1000000000) := imul_px (-135378903/625000000) (-213236671/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1716092099/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-3112481/19531250) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (345117999/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (57680269/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (205251422478374391913/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (205251422478374391913/8192000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6506973/1048576) (6513187/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12715/2048) (3107/1048576) (by norm_num) hx6
  have hc6r : (62311661/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987165803/5000000000) := cos_encl2 _ (12715/2048) (isub (62311661/62500000) (4987165803/5000000000) (imul_nn (4986038397/5000000000) (2493030143/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-1105517/5000000000) (1105517/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-775745961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-358323289/5000000000) := sin_encl2 _ (12715/2048) (iadd (-775745961/10000000000) (-358323289/5000000000) (imul_py (-186549477/2500000000) (-746194631/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-29548053/10000000000) (29548053/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (62311661/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4987165803/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-775745961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-358323289/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (786041147/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3959585663/10000000000) := imul_nn (786041147/2000000000) (3959585663/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-307953727/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-56501633/2000000000) := imul_px (-307953727/10000000000) (-56501633/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (553528409/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2365995391/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2322767/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (178933987/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (222909845304626277587/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (222909845304626277587/8192000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1089343/524288) (1092801/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2131/1024) (1729/524288) (by norm_num) hx7
  have hc7r : (-2456402197/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1213805829/2500000000) := cos_encl2 _ (2131/1024) (isub (-2456402197/5000000000) (-1213805829/2500000000) (imul_py (-976805427/2000000000) (-195360023/400000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-28777259/10000000000) (28777259/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8710029503/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8742290101/10000000000) := sin_encl2 _ (2131/1024) (iadd (8710029503/10000000000) (8742290101/10000000000) (imul_nn (2181534019/2500000000) (1090772941/1250000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-16106573/10000000000) (16106573/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2456402197/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1213805829/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8710029503/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8742290101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1801258283/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-883332509/5000000000) := imul_px (-1801258283/10000000000) (-883332509/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (633861861/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3205322499/10000000000) := imul_nn (633861861/2000000000) (3205322499/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (412855353/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (599330373/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3206473577/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1692128243/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (238206266923943146253/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (238206266923943146253/8192000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4136809/1048576) (4144279/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8087/2048) (3735/1048576) (by norm_num) hx8
  have hc8r : (-1388283003/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3444957053/5000000000) := cos_encl2 _ (8087/2048) (isub (-1388283003/2000000000) (-3444957053/5000000000) (imul_py (-6915686497/10000000000) (-27014229/39062500) pt18.1 hd8.1 (by norm_num)) (imul_nx (-12864259/5000000000) (12864259/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7247740877/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7198428067/10000000000) := sin_encl2 _ (8087/2048) (iadd (-7247740877/10000000000) (-7198428067/10000000000) (imul_py (-902888423/1250000000) (-180576539/250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-24633493/10000000000) (24633493/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1388283003/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3444957053/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7247740877/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7198428067/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-475140919/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2338999421/10000000000) := imul_px (-475140919/2000000000) (-2338999421/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-310068107/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-9774937/40000000) := imul_px (-310068107/1250000000) (-9774937/40000000) hp8 hs8 (by norm_num)
  have hS8 : (-981424621/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-217458631/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (725928721/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (235130559/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (62924666751872197013/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (62924666751872197013/2048000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (366475/65536) (366965/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (2865/512) (245/65536) (by norm_num) hx9
  have hc9r : (7704684869/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (484511637/625000000) := cos_encl2 _ (2865/512) (isub (7704684869/10000000000) (484511637/625000000) (imul_nn (7728408527/10000000000) (3864231267/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-11861829/5000000000) (11861829/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6374825207/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6316996641/10000000000) := sin_encl2 _ (2865/512) (iadd (-6374825207/10000000000) (-6316996641/10000000000) (imul_py (-6345933097/10000000000) (-6345888751/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-2889211/1000000000) (2889211/1000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7704684869/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (484511637/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6374825207/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6316996641/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (246034419/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2496853827/10000000000) := imul_nn (246034419/1000000000) (2496853827/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-513307031/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1969934/9765625) := imul_px (-513307031/2500000000) (-1969934/9765625) hp9 hs9 (by norm_num)
  have hS9 : (124373737/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (757184779/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1327299403/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-53834509/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (26376803015763972983/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (26376803015763972983/819200000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (820317/1048576) (828323/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (805/1024) (4003/1048576) (by norm_num) hx10
  have hc10r : (7038805623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7092885189/10000000000) := cos_encl2 _ (805/1024) (isub (7038805623/10000000000) (7092885189/10000000000) (imul_nn (7065819661/10000000000) (7065871151/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-13507019/5000000000) (13507019/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7049234717/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (887904379/1250000000) := sin_encl2 _ (805/1024) (iadd (7049234717/10000000000) (887904379/1250000000) (imul_nn (1769052273/2500000000) (7076260657/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-43159/16000000) (43159/16000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7038805623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7092885189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7049234717/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (887904379/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (33249683/156250000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2163705453/10000000000) := imul_nn (33249683/156250000) (2163705453/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (2131132647/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2166862703/10000000000) := imul_nn (2131132647/10000000000) (2166862703/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (131273733/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (365111279/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (200958311/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1090172523/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (137343048592382228501/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (137343048592382228501/4096000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1108915/524288) (1113165/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1085/512) (2125/524288) (by norm_num) hx11
  have hc11r : (-327958669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2589059107/5000000000) := cos_encl2 _ (1085/512) (isub (-327958669/625000000) (-2589059107/5000000000) (imul_py (-1303187467/2500000000) (-104254141/200000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-8647209/2500000000) (8647209/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (266021553/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4277507777/5000000000) := sin_encl2 _ (1085/512) (iadd (266021553/312500000) (4277507777/5000000000) (imul_nn (1066727197/1250000000) (4266943837/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-528197/250000000) (528197/250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-327958669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2589059107/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (266021553/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4277507777/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1523951789/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-744913193/5000000000) := imul_px (-1523951789/10000000000) (-744913193/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2449235263/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2484579707/10000000000) := imul_nn (2449235263/10000000000) (2484579707/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1101522871/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (715531923/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3253068507/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (357475223/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (284653511453057427839/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (284653511453057427839/8192000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3493659/1048576) (3502309/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (427/128) (4325/1048576) (by norm_num) hx12
  have hc12r : (-4909854861/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9803694933/10000000000) := cos_encl2 _ (427/128) (isub (-4909854861/5000000000) (-9803694933/10000000000) (imul_py (-9811744059/10000000000) (-2452915149/2500000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-7965663/10000000000) (7965663/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-492926873/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1890751211/10000000000) := sin_encl2 _ (427/128) (iadd (-492926873/2500000000) (-1890751211/10000000000) (imul_py (-965618783/5000000000) (-1931221137/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-20234963/5000000000) (20234963/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4909854861/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9803694933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-492926873/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1890751211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2726754357/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2696007691/10000000000) := imul_px (-2726754357/10000000000) (-2696007691/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-547507223/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-6499437/125000000) := imul_px (-547507223/10000000000) (-6499437/125000000) hp12 hs12 (by norm_num)
  have hS12 : (-812615743/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-252988769/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (676390321/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (305479727/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (293822643745183997247/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (293822643745183997247/8192000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1166827/262144) (1169173/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (9125/2048) (1173/262144) (by norm_num) hx13
  have hc13r : (-1291682537/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496782033/10000000000) := cos_encl2 _ (9125/2048) (isub (-1291682537/5000000000) (-2496782033/10000000000) (imul_py (-2540086269/10000000000) (-1270030419/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-8655761/2000000000) (8655761/2000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9683385501/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9660556727/10000000000) := sin_encl2 _ (9125/2048) (iadd (-9683385501/10000000000) (-9660556727/10000000000) (imul_py (-9672019529/10000000000) (-9671922699/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2841493/2500000000) (2841493/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1291682537/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2496782033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9683385501/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9660556727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-13766989/200000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-658645953/10000000000) := imul_px (-13766989/200000000) (-658645953/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-322522799/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-318554369/1250000000) := imul_px (-322522799/1250000000) (-318554369/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-289197617/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-961794899/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (31344723/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (253181159/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (3778899178491364987/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (3778899178491364987/102400000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5753859/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11247/2048) (4605/1048576) (by norm_num) hx14
  have hc14r : (3498289431/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3529565593/5000000000) := cos_encl2 _ (11247/2048) (isub (3498289431/5000000000) (3529565593/5000000000) (imul_nn (7027821137/10000000000) (7027888911/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-1249691/400000000) (1249691/400000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1786212203/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3541525933/5000000000) := sin_encl2 _ (11247/2048) (iadd (-1786212203/2500000000) (-3541525933/5000000000) (imul_py (-7113984641/10000000000) (-7113916037/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-30864171/10000000000) (30864171/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3498289431/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3529565593/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1786212203/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3541525933/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (355194433/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (362083957/2000000000) := imul_nn (355194433/2000000000) (362083957/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-229050419/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-359584397/2000000000) := imul_px (-229050419/1250000000) (-359584397/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-537608771/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-113170013/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-85351223/500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1291559667/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (310215274686753896863/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (310215274686753896863/8192000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (176981/1048576) (186539/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (355/2048) (4779/1048576) (by norm_num) hx15
  have hc15r : (984217933/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1232250367/1250000000) := cos_encl2 _ (355/2048) (isub (984217933/1000000000) (1232250367/1250000000) (imul_nn (9850039981/10000000000) (1970028457/2000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-7860651/10000000000) (7860651/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (26247187/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (221203011/1250000000) := sin_encl2 _ (355/2048) (iadd (26247187/156250000) (221203011/1250000000) (imul_nn (1724713071/10000000000) (344946197/2000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-44893103/10000000000) (44893103/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (984217933/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1232250367/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (26247187/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (221203011/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (301290107/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2439872791/10000000000) := imul_nn (301290107/1250000000) (2439872791/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (51422873/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (17519401/400000000) := imul_nn (51422873/1250000000) (17519401/400000000) hp15 hs15 (by norm_num)
  have hS15 : (374542417/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1163351389/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-323910369/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-426787321/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (158804177949313033813/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (158804177949313033813/4096000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1123481/1048576) (1133415/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (551/512) (4967/1048576) (by norm_num) hx16
  have hc16r : (1176316631/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4788703161/10000000000) := cos_encl2 _ (551/512) (isub (1176316631/2500000000) (4788703161/10000000000) (imul_nn (4746958213/10000000000) (296688217/625000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-41691689/10000000000) (41691689/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (548680349/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2205989143/2500000000) := sin_encl2 _ (551/512) (iadd (548680349/625000000) (2205989143/2500000000) (imul_nn (1760274341/2000000000) (8801470451/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-22486121/10000000000) (22486121/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1176316631/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4788703161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (548680349/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2205989143/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (111430983/1000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (286605061/2500000000) := imul_nn (111430983/1000000000) (286605061/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (2079031751/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2112463877/10000000000) := imul_nn (2079031751/10000000000) (2112463877/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (597404383/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1736561511/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (31335611/400000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (251777847/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (81138272050391007907/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (81138272050391007907/2048000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (503087/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (985/512) (1233/262144) (by norm_num) hx17
  have hc17r : (-3501576657/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3413269411/10000000000) := cos_encl2 _ (985/512) (isub (-3501576657/10000000000) (-3413269411/10000000000) (imul_py (-3457442157/10000000000) (-3457403911/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-88269/20000000) (88269/20000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9366922053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4699775079/5000000000) := sin_encl2 _ (985/512) (iadd (9366922053/10000000000) (4699775079/5000000000) (imul_nn (586449013/625000000) (9383288003/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-3252431/2000000000) (3252431/2000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3501576657/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3413269411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9366922053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4699775079/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-203120451/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-156654781/2000000000) := imul_px (-203120451/2500000000) (-156654781/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (2149512603/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2181007077/10000000000) := imul_nn (2149512603/10000000000) (2181007077/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2174540111/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2689849117/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1466451439/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (429987039/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (41387594497771449359/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (827946990049612837/20480000000000000) := imul_nn (41387594497771449359/1024000000000000000) (827946990049612837/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2850337/1048576) (2860511/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5577/2048) (5087/1048576) (by norm_num) hx18
  have hc18r : (-9156919433/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9117385739/10000000000) := cos_encl2 _ (5577/2048) (isub (-9156919433/10000000000) (-9117385739/10000000000) (imul_py (-9137206349/10000000000) (-9137098823/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-4928271/2500000000) (4928271/2500000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4019054077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (410775731/1000000000) := sin_encl2 _ (5577/2048) (iadd (4019054077/10000000000) (410775731/1000000000) (imul_nn (507922723/1250000000) (4063429603/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-44327707/10000000000) (44327707/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9156919433/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9117385739/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4019054077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (410775731/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-515750693/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-253878997/1250000000) := imul_px (-515750693/2500000000) (-253878997/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (447651749/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (185090953/2000000000) := imul_nn (447651749/5000000000) (185090953/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (111537339/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (658817141/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (478525797/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4365351077/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (337294318380345406947/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2108586363956208493/51200000000000000) := imul_nn (337294318380345406947/8192000000000000000) (2108586363956208493/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (910821/262144) (913435/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3563/1024) (1307/262144) (by norm_num) hx19
  have hc19r : (-9451058901/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2354471277/2500000000) := cos_encl2 _ (3563/1024) (isub (-9451058901/10000000000) (-2354471277/2500000000) (imul_py (-9434530637/10000000000) (-2358603343/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-2066033/1250000000) (2066033/1250000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3362100109/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1633990681/5000000000) := sin_encl2 _ (3563/1024) (iadd (-3362100109/10000000000) (-1633990681/5000000000) (imul_py (-1657530669/5000000000) (-3315020133/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-47038771/10000000000) (47038771/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9451058901/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2354471277/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3362100109/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1633990681/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-129420613/625000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-407972231/2000000000) := imul_px (-129420613/625000000) (-407972231/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-736637131/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-141565291/2000000000) := imul_px (-736637131/10000000000) (-141565291/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1959192469/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-690522007/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (618313849/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1828762311/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (343170119132322422097/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (17162550195195947623/409600000000000000) := imul_nn (343170119132322422097/8192000000000000000) (17162550195195947623/409600000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2197693/524288) (2202947/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8595/2048) (2627/524288) (by norm_num) hx20
  have hc20r : (-198970497/400000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2443508437/5000000000) := cos_encl2 _ (8595/2048) (isub (-198970497/400000000) (-2443508437/5000000000) (imul_py (-2465335299/5000000000) (-4930608701/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-43591827/10000000000) (43591827/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1744923743/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8675098217/10000000000) := sin_encl2 _ (8595/2048) (iadd (-1744923743/2000000000) (-8675098217/10000000000) (imul_py (-543744567/625000000) (-434990193/500000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-24705643/10000000000) (24705643/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-198970497/400000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2443508437/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1744923743/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8675098217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-42456617/400000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-257666373/2500000000) := imul_px (-42456617/400000000) (-257666373/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-1861671961/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1829566913/10000000000) := imul_px (-1861671961/10000000000) (-1829566913/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1510303947/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1205854753/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (307474321/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1827957709/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (348759178808423365993/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (109012931535766433/2560000000000000) := imul_nn (348759178808423365993/8192000000000000000) (109012931535766433/2560000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2555243/524288) (2560661/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (1249/256) (2709/524288) (by norm_num) hx21
  have hc21r : (803255269/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (341688683/2000000000) := cos_encl2 _ (1249/256) (isub (803255269/5000000000) (341688683/2000000000) (imul_nn (1657465913/10000000000) (41437201/250000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-407643/80000000) (407643/80000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-616890269/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9852984151/10000000000) := sin_encl2 _ (1249/256) (iadd (-616890269/625000000) (-9852984151/10000000000) (imul_py (-197233601/200000000) (-1972309681/2000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-4282127/5000000000) (4282127/5000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (803255269/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (341688683/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-616890269/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9852984151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (330330777/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (71098681/2000000000) := imul_nn (330330777/10000000000) (71098681/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-410760663/2000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1012985549/5000000000) := imul_px (-410760663/2000000000) (-1012985549/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2690277117/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2056216101/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-823906031/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-198013389/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1704133/8388608) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (354088186159447149269/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (17708582215294931277/409600000000000000) := imul_nn (354088186159447149269/8192000000000000000) (17708582215294931277/409600000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5792899/1048576) (5803901/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11325/2048) (5501/1048576) (by norm_num) hx22
  have hc22r : (1451535827/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7329559879/10000000000) := cos_encl2 _ (11325/2048) (isub (1451535827/2000000000) (7329559879/10000000000) (imul_nn (3646784661/5000000000) (1823417423/2500000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-35890187/10000000000) (35890187/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1719872613/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1700717189/2500000000) := sin_encl2 _ (11325/2048) (iadd (-1719872613/2500000000) (-1700717189/2500000000) (imul_py (-1710306669/2500000000) (-1710283133/2500000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-1195743/312500000) (1195743/312500000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1451535827/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7329559879/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1719872613/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1700717189/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1456689201/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (74449449/500000000) := imul_nn (1456689201/10000000000) (74449449/500000000) hp22 hc22 (by norm_num)
  have hi22 : (-698779029/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-170675523/1250000000) := imul_px (-698779029/5000000000) (-170675523/1250000000) hp22 hs22 (by norm_num)
  have hS22 : (-308396979/2500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-567227121/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2221464089/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1563417573/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (832759/4194304) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (179590134458611890959/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (17963246363063239263/409600000000000000) := imul_nn (179590134458611890959/4096000000000000000) (17963246363063239263/409600000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3222343/524288) (3227833/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (6299/1024) (2745/524288) (by norm_num) hx23
  have hc23r : (4953114089/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4960063621/5000000000) := cos_encl2 _ (6299/1024) (isub (4953114089/5000000000) (4960063621/5000000000) (imul_nn (9913109773/10000000000) (9913245647/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-1376319/2000000000) (1376319/2000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1366269559/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1262446537/10000000000) := sin_encl2 _ (6299/1024) (iadd (-1366269559/10000000000) (-1262446537/10000000000) (imul_py (-82147941/625000000) (-16429363/125000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-51902503/10000000000) (51902503/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4953114089/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4960063621/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1366269559/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1262446537/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (485722059/2500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (984796911/5000000000) := imul_nn (485722059/2500000000) (984796911/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-271266287/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-61900263/2500000000) := imul_px (-271266287/10000000000) (-61900263/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (4433127/62500000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1402366701/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-311591297/1250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-14488149/80000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (804631/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3258733/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (364055600427740005553/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (18207070394068521547/409600000000000000) := imul_nn (364055600427740005553/8192000000000000000) (18207070394068521547/409600000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (240165/524288) (245723/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (949/2048) (2779/524288) (by norm_num) hx24
  have hc24r : (8921655683/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4484582589/5000000000) := cos_encl2 _ (949/2048) (isub (8921655683/10000000000) (4484582589/5000000000) (imul_nn (4472673799/5000000000) (8945473263/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-4738383/2000000000) (4738383/2000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (552781747/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4517148121/10000000000) := sin_encl2 _ (949/2048) (iadd (552781747/1250000000) (4517148121/10000000000) (imul_nn (4469669653/10000000000) (1117433111/2500000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-47415677/10000000000) (47415677/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (8921655683/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4484582589/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (552781747/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4517148121/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1711521323/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (871065693/5000000000) := imul_nn (1711521323/10000000000) (871065693/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (84836069/1000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (877391079/10000000000) := imul_nn (84836069/1000000000) (877391079/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2420821643/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3144498087/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-822184843/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-466813773/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3150983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1595429/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (46091485295752347071/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (18440939600675068171/409600000000000000) := imul_nn (46091485295752347071/1024000000000000000) (18440939600675068171/409600000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (539399/524288) (545017/524288) hx25r (by norm_num)
  have hd25 := dtrig _ (1059/1024) (2809/524288) (by norm_num) hx25
  have hc25r : (5066191033/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1289589481/2500000000) := cos_encl2 _ (1059/1024) (isub (5066191033/10000000000) (1289589481/2500000000) (imul_nn (511223779/1000000000) (5112311167/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-46046757/10000000000) (46046757/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (2141729741/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8621823211/10000000000) := sin_encl2 _ (1059/1024) (iadd (2141729741/2500000000) (8621823211/10000000000) (imul_nn (859430941/1000000000) (1718886553/2000000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-13695223/5000000000) (13695223/5000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (5066191033/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (1289589481/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (2141729741/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8621823211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (951497663/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (7848543/80000000) := imul_nn (951497663/10000000000) (7848543/80000000) hp25 hc25 (by norm_num)
  have hi25 : (100561291/625000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (6405407/39062500) := imul_nn (100561291/625000000) (6405407/39062500) hp25 hs25 (by norm_num)
  have hS25 : (1686159653/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (2062782981/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-3538903/1000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (353078323/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3087427/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (48859/262144) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26r : (373224732719866574961/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (18665635066330220749/409600000000000000) := imul_nn (373224732719866574961/8192000000000000000) (18665635066330220749/409600000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1653529/1048576) (1665255/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3241/2048) (5863/1048576) (by norm_num) hx26
  have hc26r : (-173139443/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-61317443/10000000000) := cos_encl2 _ (3241/2048) (isub (-173139443/10000000000) (-61317443/10000000000) (imul_py (-1465367/125000000) (-58613763/5000000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-55910083/10000000000) (55910083/10000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (156226579/156250000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9999968317/10000000000) := sin_encl2 _ (3241/2048) (iadd (156226579/156250000) (9999968317/10000000000) (imul_nn (2499789133/2500000000) (9999312841/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-163869/2500000000) (163869/2500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-173139443/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-61317443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (156226579/156250000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9999968317/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-32270127/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-11283941/10000000000) := imul_px (-32270127/10000000000) (-11283941/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (459993513/2500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (232977129/1250000000) := imul_nn (459993513/2500000000) (232977129/1250000000) hp26 hs26 (by norm_num)
  have hS26 : (3340049179/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4114282021/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (902292511/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1284986839/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (378435/2097152) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (1533357/8388608) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27r : (47193500063910705919/1024000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (18881849405343956941/409600000000000000) := imul_nn (47193500063910705919/1024000000000000000) (18881849405343956941/409600000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2206965/1048576) (2218763/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (2161/1024) (5899/1048576) (by norm_num) hx27
  have hc27r : (-5185809817/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5089198137/10000000000) := cos_encl2 _ (2161/1024) (isub (-5185809817/10000000000) (-5089198137/10000000000) (imul_py (-5137544627/10000000000) (-5137463327/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_px (-4826519/1000000000) (4826519/1000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8550334481/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (67252149/78125000) := sin_encl2 _ (2161/1024) (iadd (8550334481/10000000000) (67252149/78125000) (imul_nn (4289618447/5000000000) (8579372659/10000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-28902413/10000000000) (28902413/10000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-5185809817/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-5089198137/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8550334481/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (67252149/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-236979061/2500000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-22958883/250000000) := imul_px (-236979061/2500000000) (-22958883/250000000) hp27 hc27 (by norm_num)
  have hi27 : (308584769/2000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (98344377/625000000) := imul_nn (308584769/2000000000) (98344377/625000000) hp27 hs27 (by norm_num)
  have hS27 : (478426587/2000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3195926701/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3347508867/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (414348371/1000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (46419/262144) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3009743/16777216) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28r : (190857011626995888337/4096000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2386274954849862477/51200000000000000) := imul_nn (190857011626995888337/4096000000000000000) (2386274954849862477/51200000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (685149/262144) (688035/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (1341/512) (1443/262144) (by norm_num) hx28
  have hc28r : (-4346725217/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2159595607/2500000000) := cos_encl2 _ (1341/512) (isub (-4346725217/5000000000) (-2159595607/2500000000) (imul_py (-4332991039/5000000000) (-270807837/312500000) pt78.1 hd28.1 (by norm_num)) (imul_px (-6867089/2500000000) (6867089/2500000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (1235571789/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5037768431/10000000000) := sin_encl2 _ (1341/512) (iadd (1235571789/2500000000) (5037768431/10000000000) (imul_nn (623748749/1250000000) (998013119/2000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-11925709/2500000000) (11925709/2500000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-4346725217/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2159595607/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (1235571789/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (5037768431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-779779303/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-305927333/2000000000) := imul_px (-779779303/5000000000) (-305927333/2000000000) hp28 hc28 (by norm_num)
  have hi28 : (218788173/2500000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (903748767/10000000000) := imul_nn (218788173/2500000000) (903748767/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (832574329/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (416572509/2500000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (4222661559/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (5047232477/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2917145/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1477887/8388608) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29r : (48216729901541523623/1024000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (154329902479981371/3276800000000000) := imul_nn (48216729901541523623/1024000000000000000) (154329902479981371/3276800000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (1627529/524288) (1633399/524288) hx29r (by norm_num)
  have hd29 := dtrig _ (6369/2048) (2935/524288) (by norm_num) hx29
  have hc29r : (-9996742591/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9993034109/10000000000) := cos_encl2 _ (6369/2048) (isub (-9996742591/10000000000) (-9993034109/10000000000) (imul_py (-9994966657/10000000000) (-9994810043/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_px (-887967/5000000000) (887967/5000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (261283009/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (373192993/10000000000) := sin_encl2 _ (6369/2048) (iadd (261283009/10000000000) (373192993/10000000000) (imul_nn (63447103/2000000000) (317240487/10000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-27976253/5000000000) (27976253/5000000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-9996742591/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9993034109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (261283009/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (373192993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-176120471/1000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1737542717/10000000000) := imul_px (-176120471/1000000000) (-1737542717/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (9086137/2000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (65748343/10000000000) := imul_nn (9086137/2000000000) (65748343/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-928630381/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-71252681/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (1067023061/2500000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (255649041/500000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (358277/2097152) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2904555/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30r : (389617363661436474577/8192000000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (19485459799547653553/409600000000000000) := imul_nn (389617363661436474577/8192000000000000000) (19485459799547653553/409600000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (1876077/524288) (1882003/524288) hx30r (by norm_num)
  have hd30 := dtrig _ (1835/512) (2963/524288) (by norm_num) hx30
  have hc30r : (-9061497563/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4506482537/5000000000) := cos_encl2 _ (1835/512) (isub (-9061497563/10000000000) (-4506482537/5000000000) (imul_py (-225932587/250000000) (-9037159157/10000000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-24194083/10000000000) (24194083/10000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-4332095673/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4229879133/10000000000) := sin_encl2 _ (1835/512) (iadd (-4332095673/10000000000) (-4229879133/10000000000) (imul_py (-4281021587/10000000000) (-4280953219/10000000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-25537043/5000000000) (25537043/5000000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-9061497563/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-4506482537/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-4332095673/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-4229879133/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-313754297/2000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1539773029/10000000000) := imul_px (-313754297/2000000000) (-1539773029/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-74999393/1000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-22582239/312500000) := imul_px (-74999393/1000000000) (-22582239/312500000) hp30 hs30 (by norm_num)
  have hS30 : (-1248700933/5000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-161102571/1000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (1759049157/5000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (1097587293/2500000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1408901/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (713965/4194304) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31r : (393373536235278448047/8192000000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (614791021703142781/12800000000000000) := imul_nn (393373536235278448047/8192000000000000000) (614791021703142781/12800000000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (4232787/1048576) (4244909/1048576) hx31r (by norm_num)
  have hd31 := dtrig _ (8279/2048) (6061/1048576) (by norm_num) hx31
  have hc31r : (-39090329/62500000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-616372911/1000000000) := cos_encl2 _ (8279/2048) (isub (-39090329/62500000) (-616372911/1000000000) (imul_py (-6209142739/10000000000) (-6209039011/10000000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-45309901/10000000000) (45309901/10000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-984334371/1250000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-975345449/1250000000) := sin_encl2 _ (8279/2048) (iadd (-984334371/1250000000) (-975345449/1250000000) (imul_py (-1959696189/2500000000) (-1959663451/2500000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-8972553/2500000000) (8972553/2500000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-39090329/62500000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-616372911/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-984334371/1250000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-975345449/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-212929739/2000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-129402937/1250000000) := imul_px (-212929739/2000000000) (-129402937/1250000000) hp31 hc31 (by norm_num)
  have hi31 : (-83777939/625000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1310506037/10000000000) := imul_px (-83777939/625000000) (-1310506037/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-3562050561/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-1323124603/5000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (217765129/1000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (615968627/2000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2771705/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2809489/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32r : (397010444873308530787/8192000000000000000) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (19855200987144803541/409600000000000000) := imul_nn (397010444873308530787/8192000000000000000) (19855200987144803541/409600000000000000) hT hL32 (by norm_num)
  have hx32 := ared 7 (2349275/524288) (2355493/524288) hx32r (by norm_num)
  have hd32 := dtrig _ (9189/2048) (3109/524288) (by norm_num) hx32
  have hc32r : (-286805233/1250000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-13617551/62500000) := cos_encl2 _ (9189/2048) (isub (-286805233/1250000000) (-13617551/62500000) (imul_py (-89465787/400000000) (-2236605349/10000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-57797189/10000000000) (57797189/10000000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32r : (-9759925209/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-973322747/1000000000) := sin_encl2 _ (9189/2048) (iadd (-9759925209/10000000000) (-973322747/1000000000) (imul_py (-1218332753/1250000000) (-1949298131/2000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-2652637/2000000000) (2652637/2000000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hc32 : (-286805233/1250000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-13617551/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc32r; exact hc32r
  have hs32 : (-9759925209/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-973322747/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs32r; exact hs32r
  have hr32 : (-384224009/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-89988313/2500000000) := imul_px (-384224009/10000000000) (-89988313/2500000000) hp32 hc32 (by norm_num)
  have hi32 : (-204297919/1250000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-321598473/2000000000) := imul_px (-204297919/1250000000) (-321598473/2000000000) hp32 hs32 (by norm_num)
  have hS32 : (-394627457/1000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-1503101229/5000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (271633969/5000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (147185077/1000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have e1 := imul_nx (1444386337/10000000000) (382295349/2000000000) hM hS32 (by norm_num)
  have e2 := imul_nn (474799897/625000000) (10293253249/5000000000) hT hI32 (by norm_num)
  have e3 := icmul (-384224009/312500000) (-89988313/78125000) (((32:ℕ)):ℝ) (by positivity) hr32 (by norm_num)
  have hPR : (-3253983599/10000000000) ≤ PRe 32 σ t ∧ PRe 32 σ t ≤ (10979479179/10000000000) := iadd (-3253983599/10000000000) (10979479179/10000000000) (iadd (9041184689/10000000000) (22497983243/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-551958179/100000000) (-21018646861/5000000000) hT hS32 (by norm_num)
  have f2 := imul_py (-712927717/10000000000) (-261023267/10000000000) hM hI32 (by norm_num)
  have f3 := icmul (-204297919/39062500) (-321598473/62500000) (((32:ℕ)):ℝ) (by positivity) hi32 (by norm_num)
  have hPI : (-3479038953/10000000000) ≤ PIm 32 σ t ∧ PIm 32 σ t ≤ (10975901259/10000000000) := isub (-3479038953/10000000000) (10975901259/10000000000) (isub (-54934794633/10000000000) (-8264873201/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (133/256) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (172946289/10000000000) (37221701/2000000000) hM hr32 (by norm_num)
  have u2 := imul_px (-11429909941/5000000000) (-5621348553/2500000000) hT hi32 (by norm_num)
  have hY := iadd (-22686873593/10000000000) (-22299285707/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5374070673/10000000000) (-5033413681/10000000000) hT hr32 (by norm_num)
  have v2 := imul_nx (772590081/10000000000) (791654437/10000000000) hM hi32 (by norm_num)
  have hYI := isub (-616572511/1000000000) (-2903001881/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2516479493/10000000000) (-77419281/312500000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-391765362263/2000000000) (-489466468729/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (2184925079/5000000000) (5463600159/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (14094803773/2000000000) (75262829039/10000000000) hw hr32 (by norm_num)
  have g2 := imul_px (-178592343/2000000000) (-702668569/10000000000) hwi hi32 (by norm_num)
  have hZ := iadd (1391621143/200000000) (7456016047/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-52481159/2500000000) (-157294177/10000000000) hwi hr32 (by norm_num)
  have g4 := imul_nx (62964667571/2000000000) (320147392987/10000000000) hw hi32 (by norm_num)
  have hZI := isub (-320357317623/10000000000) (-9843144751/312500000) g3 g4 (by norm_num)
  have hPR2 : (8076859923/10000000000) ≤ PRe2 32 σ t ∧ PRe2 32 σ t ≤ (22517083061/10000000000) := PRe2_encl 32 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-35257523/250000000) ≤ PIm2 32 σ t ∧ PIm2 32 σ t ≤ (1654812719/1250000000) := PIm2_encl 32 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8076859923/10000000000)^2 ≤ PRe2 32 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 32 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 32 σ t (33/64) (133/256) (28645/2048) (2809489/16777216) (8076859923/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp32.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (57263/4096) ≤ t) (h4 : t ≤ (114553/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57263/4096) ≤ t ∧ t ≤ (114553/8192) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp94 rp95 h1 h2
  have hx2r : (19845843500175409341/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39701044487392608601/4096000000000000000) := imul_nn (19845843500175409341/2048000000000000000) (39701044487392608601/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (111639/32768) (111721/32768) hx2r (by norm_num)
  have hd2 := dtrig _ (1745/512) (41/32768) (by norm_num) hx2
  have hc2r : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9643390463/10000000000) := cos_encl2 _ (1745/512) (isub (-2412497757/2500000000) (-9643390463/10000000000) (imul_py (-4823347261/5000000000) (-9646686969/10000000000) pt93.1 hd2.1 (by norm_num)) (imul_nx (-1648253/5000000000) (1648253/5000000000) pt93.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-262255961/1000000000) := sin_encl2 _ (1745/512) (iadd (-1323350981/5000000000) (-262255961/1000000000) (imul_py (-1317315909/5000000000) (-1317314877/5000000000) pt93.2 hd2.1 (by norm_num)) (imul_nx (-47149/39062500) (47149/39062500) pt93.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9643390463/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-262255961/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1346364001/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3354511377/5000000000) := imul_px (-1346364001/2000000000) (-3354511377/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-923167761/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1824546269/10000000000) := imul_px (-923167761/5000000000) (-1824546269/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (653635999/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1645488623/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-923167761/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1824546269/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp97 rp98 h1 h2
  have hx3r : (31454917742974306907/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125849333503899842447/8192000000000000000) := imul_nn (31454917742974306907/2048000000000000000) (125849333503899842447/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2928121/1048576) (2932231/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5723/2048) (2055/1048576) (by norm_num) hx3
  have hc3r : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9396744883/10000000000) := cos_encl2 _ (5723/2048) (isub (-1882019703/2000000000) (-9396744883/10000000000) (imul_py (-9403430729/10000000000) (-9403412669/10000000000) pt96.1 hd3.1 (by norm_num)) (imul_px (-3333893/5000000000) (3333893/5000000000) pt96.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (855176527/2500000000) := sin_encl2 _ (5723/2048) (iadd (3383841871/10000000000) (855176527/2500000000) (imul_nn (1701135361/5000000000) (3402277257/10000000000) pt96.2 hd3.1 (by norm_num)) (imul_nx (-18428851/10000000000) (18428851/10000000000) pt96.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9396744883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (855176527/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1329397539/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2643651389/5000000000) := imul_px (-1329397539/2500000000) (-2643651389/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (190399939/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (966510239/5000000000) := imul_nn (190399939/1000000000) (966510239/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2049410161/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-499081383/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (14415967/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (108474209/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp100 rp101 h1 h2
  have hx4r : (39691687000377445977/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7940208897473435567/409600000000000000) := imul_nn (39691687000377445977/2048000000000000000) (7940208897473435567/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (556461/1048576) (561747/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (273/512) (2643/1048576) (by norm_num) hx4
  have hc4r : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8624645479/10000000000) := cos_encl2 _ (273/512) (isub (13758391/16000000) (8624645479/10000000000) (imul_nn (1076475781/1250000000) (4305916803/5000000000) pt99.1 hd4.1 (by norm_num)) (imul_px (-12811873/10000000000) (12811873/10000000000) pt99.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2552325437/5000000000) := sin_encl2 _ (273/512) (iadd (2530610709/5000000000) (2552325437/5000000000) (imul_nn (635366009/1250000000) (254147211/500000000) pt99.2 hd4.1 (by norm_num)) (imul_px (-10853327/5000000000) (10853327/5000000000) pt99.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8624645479/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2552325437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4162044721/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (209856483/500000000) := imul_nn (4162044721/10000000000) (209856483/500000000) hp4 hc4 (by norm_num)
  have hi4 : (2449708531/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (49682927/200000000) := imul_nn (2449708531/10000000000) (49682927/200000000) hp4 hs4 (by norm_num)
  have hS4 : (6601983/31250000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (68775129/312500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2507372399/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2592620559/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp103 rp104 h1 h2
  have hx5r : (92161243179660441921/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18436594118316540947/819200000000000000) := imul_nn (92161243179660441921/4096000000000000000) (18436594118316540947/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3827915/1048576) (3833653/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3741/1024) (2869/1048576) (by norm_num) hx5
  have hc5r : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8705567169/10000000000) := cos_encl2 _ (3741/1024) (isub (-8732396231/10000000000) (-8705567169/10000000000) (imul_py (-8718998019/10000000000) (-8718965381/10000000000) pt102.1 hd5.1 (by norm_num)) (imul_nx (-3349553/2500000000) (3349553/2500000000) pt102.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1218242229/2500000000) := sin_encl2 _ (3741/1024) (iadd (-4920699203/10000000000) (-1218242229/2500000000) (imul_py (-195873729/400000000) (-2448412447/5000000000) pt102.2 hd5.1 (by norm_num)) (imul_nx (-11927989/5000000000) (11927989/5000000000) pt102.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8705567169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1218242229/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1892199031/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3749124071/10000000000) := imul_px (-1892199031/5000000000) (-3749124071/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-533126419/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-16788673/80000000) := imul_px (-533126419/2500000000) (-16788673/80000000) hp5 hs5 (by norm_num)
  have hS5 : (-835881751/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1548319943/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (374866723/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (247018217/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp106 rp107 h1 h2
  have hx6r : (102601522486352629823/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41050284495716667317/1638400000000000000) := imul_nn (102601522486352629823/4096000000000000000) (41050284495716667317/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6500795/1048576) (6507077/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12703/2048) (3141/1048576) (by norm_num) hx6
  have hc6r : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9969987379/10000000000) := cos_encl2 _ (12703/2048) (isub (4982561111/5000000000) (9969987379/10000000000) (imul_nn (249188311/250000000) (9967577161/10000000000) pt105.1 hd6.1 (by norm_num)) (imul_nx (-1205109/5000000000) (1205109/5000000000) pt105.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774753759/10000000000) := sin_encl2 _ (12703/2048) (iadd (-417236473/5000000000) (-774753759/10000000000) (imul_py (-402307579/5000000000) (-804611547/10000000000) pt105.2 hd6.1 (by norm_num)) (imul_px (-7464447/2500000000) (7464447/2500000000) pt105.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9969987379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-774753759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1950468331/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (78605133/200000000) := imul_nn (1950468331/5000000000) (78605133/200000000) hp6 hc6 (by norm_num)
  have hi6 : (-32895657/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-151642161/5000000000) := imul_px (-32895657/1000000000) (-151642161/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (55729329/250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2381936707/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (45910153/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11922007/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp109 rp110 h1 h2
  have hx7r : (111428652865300904677/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55727461326208834203/2048000000000000000) := imul_nn (111428652865300904677/4096000000000000000) (55727461326208834203/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2172099/1048576) (2178877/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4249/2048) (3389/1048576) (by norm_num) hx7
  have hc7r : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4800210403/10000000000) := cos_encl2 _ (4249/2048) (isub (-2428420487/5000000000) (-4800210403/10000000000) (imul_py (-4828538299/10000000000) (-2414256539/5000000000) pt108.1 hd7.1 (by norm_num)) (imul_px (-1132107/400000000) (1132107/400000000) pt108.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8772615491/10000000000) := sin_encl2 _ (4249/2048) (iadd (4370679029/5000000000) (8772615491/10000000000) (imul_nn (1751392781/2000000000) (2189252411/2500000000) pt108.2 hd7.1 (by norm_num)) (imul_nx (-15605847/10000000000) (15605847/10000000000) pt108.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4800210403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8772615491/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-883627541/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1733421011/10000000000) := imul_px (-883627541/5000000000) (-1733421011/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (126264913/400000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1596042509/5000000000) := imul_nn (126264913/400000000) (1596042509/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (230959039/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (40532231/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1601266489/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (338283713/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp112 rp113 h1 h2
  have hx8r : (119075061001158907963/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238206266924152320031/8192000000000000000) := imul_nn (119075061001158907963/4096000000000000000) (238206266924152320031/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4129623/1048576) (4137129/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8073/2048) (3753/1048576) (by norm_num) hx8
  have hc8r : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3469586961/5000000000) := cos_encl2 _ (8073/2048) (isub (-6990583943/10000000000) (-3469586961/5000000000) (imul_py (-6964901239/10000000000) (-3482428313/5000000000) pt111.1 hd8.1 (by norm_num)) (imul_nx (-1605169/625000000) (1605169/625000000) pt111.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1787672367/2500000000) := sin_encl2 _ (8073/2048) (iadd (-360029607/500000000) (-1787672367/2500000000) (imul_py (-1435132757/2000000000) (-7175617823/10000000000) pt111.2 hd8.1 (by norm_num)) (imul_nx (-4985671/2000000000) (4985671/2000000000) pt111.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3469586961/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1787672367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-593294267/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2336664869/10000000000) := imul_px (-593294267/2500000000) (-2336664869/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-122223553/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2407889621/10000000000) := imul_px (-122223553/500000000) (-2407889621/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-191125899/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1688149173/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (379030959/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (974947509/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp115 rp116 h1 h2
  have hx9r : (31454917742987591923/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251698667007698076383/8192000000000000000) := imul_nn (31454917742987591923/1024000000000000000) (251698667007698076383/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2927917/524288) (2931923/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11445/2048) (2003/524288) (by norm_num) hx9
  have hc9r : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7706236383/10000000000) := cos_encl2 _ (11445/2048) (isub (1531452173/2000000000) (7706236383/10000000000) (imul_nn (7681720593/10000000000) (1536355331/2000000000) pt114.1 hd9.1 (by norm_num)) (imul_nx (-1528733/625000000) (1528733/625000000) pt114.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3186486499/5000000000) := sin_encl2 _ (11445/2048) (iadd (-6431714939/10000000000) (-3186486499/5000000000) (imul_py (-6402367331/10000000000) (-3201160303/5000000000) pt114.2 hd9.1 (by norm_num)) (imul_px (-3668451/1250000000) (3668451/1250000000) pt114.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7706236383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3186486499/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2424303127/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1230420967/5000000000) := imul_nn (2424303127/10000000000) (1230420967/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-410769487/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-126105949/625000000) := imul_px (-410769487/2000000000) (-126105949/625000000) hp9 hs9 (by norm_num)
  have hS9 : (513044137/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (772692761/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1295785517/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-41709907/400000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp118 rp119 h1 h2
  have hx10r : (13185293018006445793/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131884015078924566357/4096000000000000000) := imul_nn (13185293018006445793/409600000000000000) (131884015078924566357/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (811927/1048576) (820329/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (797/1024) (4201/1048576) (by norm_num) hx10
  have hc10r : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (142981329/200000000) := cos_encl2 _ (797/1024) (isub (1418550577/2000000000) (142981329/200000000) (imul_nn (1780220273/2500000000) (7120938243/10000000000) pt117.1 hd10.1 (by norm_num)) (imul_px (-28128207/10000000000) (28128207/10000000000) pt117.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7049372377/10000000000) := sin_encl2 _ (797/1024) (iadd (6992257577/10000000000) (7049372377/10000000000) (imul_nn (7020786803/10000000000) (7020843151/10000000000) pt117.2 hd10.1 (by norm_num)) (imul_px (-14264613/5000000000) (14264613/5000000000) pt117.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (142981329/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7049372377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (425017799/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1080658011/5000000000) := imul_nn (425017799/2000000000) (1080658011/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (104748959/500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1065588183/5000000000) := imul_nn (104748959/500000000) (1065588183/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (659533283/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2934008783/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (799193663/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1088428691/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp121 rp122 h1 h2
  have hx11r : (68655338503099731571/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274686097184973974439/8192000000000000000) := imul_nn (68655338503099731571/2048000000000000000) (274686097184973974439/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2209543/1048576) (2218233/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1081/512) (4345/1048576) (by norm_num) hx11
  have hc11r : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5110346621/10000000000) := cos_encl2 _ (1081/512) (isub (-5181450137/10000000000) (-5110346621/10000000000) (imul_py (-5145920469/10000000000) (-5145876289/10000000000) pt120.1 hd11.1 (by norm_num)) (imul_px (-8882417/2500000000) (8882417/2500000000) pt120.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8595674663/10000000000) := sin_encl2 _ (1081/512) (iadd (8552954593/10000000000) (8595674663/10000000000) (imul_nn (8574277821/10000000000) (1714870287/2000000000) pt120.2 hd11.1 (by norm_num)) (imul_nx (-5330807/2500000000) (5330807/2500000000) pt120.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5110346621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8595674663/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-745393289/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1456619497/10000000000) := imul_px (-745393289/5000000000) (-1456619497/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (304734721/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2473113911/10000000000) := imul_nn (304734721/1250000000) (2473113911/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (573673277/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (738694643/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3237071431/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1780771301/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp124 rp125 h1 h2
  have hx12r : (142293209486756588569/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284653511453267059829/8192000000000000000) := imul_nn (142293209486756588569/4096000000000000000) (284653511453267059829/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1742445/524288) (1746835/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6815/2048) (2195/524288) (by norm_num) hx12
  have hc12r : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1227450797/1250000000) := cos_encl2 _ (6815/2048) (isub (-9835180751/10000000000) (-1227450797/1250000000) (imul_py (-2456859157/2500000000) (-9827350499/10000000000) pt123.1 hd12.1 (by norm_num)) (imul_nx (-7744123/10000000000) (7744123/10000000000) pt123.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-180856677/1000000000) := sin_encl2 _ (6815/2048) (iadd (-189087067/1000000000) (-180856677/1000000000) (imul_py (-924863413/5000000000) (-924855307/5000000000) pt123.2 hd12.1 (by norm_num)) (imul_nx (-10285961/2500000000) (10285961/2500000000) pt123.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1227450797/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-180856677/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2704669197/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-66857463/250000000) := imul_px (-2704669197/10000000000) (-66857463/250000000) hp12 hc12 (by norm_num)
  have hi12 : (-4159907/80000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-30784377/625000000) := imul_px (-4159907/80000000) (-30784377/625000000) hp12 hs12 (by norm_num)
  have hS12 : (-1557322643/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-598454617/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (169817691/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (306899257/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (553225/2097152) := rpow_mid 13 (by norm_num) rp127 rp128 h1 h2
  have hx13r : (146876695056266280537/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29382264374539374379/819200000000000000) := imul_nn (146876695056266280537/4096000000000000000) (29382264374539374379/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4658249/1048576) (4667319/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9107/2048) (4535/1048576) (by norm_num) hx13
  have hc13r : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2583238023/10000000000) := cos_encl2 _ (9107/2048) (isub (-2666727527/10000000000) (-2583238023/10000000000) (imul_py (-2624995051/10000000000) (-2624970499/10000000000) pt126.1 hd13.1 (by norm_num)) (imul_nx (-10433119/2500000000) (10433119/2500000000) pt126.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9637878149/10000000000) := sin_encl2 _ (9107/2048) (iadd (-9660674147/10000000000) (-9637878149/10000000000) (imul_py (-9649321271/10000000000) (-385969241/400000000) pt126.2 hd13.1 (by norm_num)) (imul_nx (-2838219/2500000000) (2838219/2500000000) pt126.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2583238023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9637878149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-35173901/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-674659269/10000000000) := imul_px (-35173901/500000000) (-674659269/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2548468807/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-629276491/2500000000) := imul_px (-2548468807/10000000000) (-629276491/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-2260800663/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1871568503/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (168614249/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (275943303/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4258639/16777216) := rpow_mid 14 (by norm_num) rp130 rp131 h1 h2
  have hx14r : (1889004248321310077/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37788991784939882507/1024000000000000000) := imul_nn (1889004248321310077/51200000000000000) (37788991784939882507/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1436137/262144) (1438487/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11229/2048) (1175/262144) (by norm_num) hx14
  have hc14r : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3498627721/5000000000) := cos_encl2 _ (11229/2048) (isub (3466430313/5000000000) (3498627721/5000000000) (imul_nn (139300461/200000000) (3482546509/5000000000) pt129.1 hd14.1 (by norm_num)) (imul_nx (-4020303/1250000000) (4020303/1250000000) pt129.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-446511633/625000000) := sin_encl2 _ (11229/2048) (iadd (-225209283/312500000) (-446511633/625000000) (imul_py (-7175477633/10000000000) (-7175405551/10000000000) pt129.2 hd14.1 (by norm_num)) (imul_px (-31219423/10000000000) (31219423/10000000000) pt129.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3498627721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-446511633/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1741750023/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (177614599/1000000000) := imul_nn (1741750023/10000000000) (177614599/1000000000) hp14 hc14 (by norm_num)
  have hi14 : (-457327383/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-448710389/2500000000) := imul_px (-457327383/2500000000) (-448710389/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-6488133/125000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-95422513/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1660695283/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-24859099/200000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (513587/2097152) := rpow_mid 15 (by norm_num) rp133 rp134 h1 h2
  have hx15r : (155071078665662081273/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211778416745952627/32000000000000000) := imul_nn (155071078665662081273/4096000000000000000) (1211778416745952627/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (167807/1048576) (177281/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (337/2048) (4737/1048576) (by norm_num) hx15
  have hc15r : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4936160291/5000000000) := cos_encl2 _ (337/2048) (isub (394296783/400000000) (4936160291/5000000000) (imul_nn (4932409873/5000000000) (9864920411/10000000000) pt132.1 hd15.1 (by norm_num)) (imul_px (-7400171/10000000000) (7400171/10000000000) pt132.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (420664323/2500000000) := sin_encl2 _ (337/2048) (iadd (1593509929/10000000000) (420664323/2500000000) (imul_nn (409518813/2500000000) (1638091969/10000000000) pt132.2 hd15.1 (by norm_num)) (imul_px (-44565323/10000000000) (44565323/10000000000) pt132.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4936160291/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (420664323/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2388651097/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2417705303/10000000000) := imul_nn (2388651097/10000000000) (2417705303/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (386139517/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (206039169/5000000000) := imul_nn (386139517/10000000000) (206039169/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1869600457/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (232228279/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-637277883/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-207719153/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (124163/524288) := rpow_mid 16 (by norm_num) rp136 rp137 h1 h2
  have hx16r : (79383374000781404723/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79402088974709039457/2048000000000000000) := imul_nn (79383374000781404723/2048000000000000000) (79402088974709039457/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1113899/1048576) (1123541/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2185/2048) (4821/1048576) (by norm_num) hx16
  have hc16r : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1217180567/2500000000) := cos_encl2 _ (2185/2048) (isub (4788147263/10000000000) (1217180567/2500000000) (imul_nn (150887789/312500000) (4828460283/10000000000) pt135.1 hd16.1 (by norm_num)) (imul_px (-8052397/2000000000) (8052397/2000000000) pt135.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8779252299/10000000000) := sin_encl2 _ (2185/2048) (iadd (4367380233/5000000000) (8779252299/10000000000) (imul_nn (1094620013/1250000000) (8757052661/10000000000) pt135.2 hd16.1 (by norm_num)) (imul_px (-11099819/5000000000) (11099819/5000000000) pt135.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1217180567/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8779252299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (560861571/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (115302117/1000000000) := imul_nn (560861571/5000000000) (115302117/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (1023149709/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (415824243/2000000000) := imul_nn (1023149709/5000000000) (415824243/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (2991323599/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (86882599/250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (192935913/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1248244603/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3850025/16777216) := rpow_mid 17 (by norm_num) rp139 rp140 h1 h2
  have hx17r : (40559573930159317397/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324553088201774236383/8192000000000000000) := imul_nn (40559573930159317397/1024000000000000000) (324553088201774236383/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2002615/1048576) (2012489/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3921/2048) (4937/1048576) (by norm_num) hx17
  have hc17r : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-332587691/1000000000) := cos_encl2 _ (3921/2048) (isub (-3414570991/10000000000) (-332587691/1000000000) (imul_py (-3370242629/10000000000) (-421275659/1250000000) pt138.1 hd17.1 (by norm_num)) (imul_px (-22164181/5000000000) (22164181/5000000000) pt138.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (94308277/100000000) := sin_encl2 _ (3921/2048) (iadd (9398987181/10000000000) (94308277/100000000) (imul_nn (4707427631/5000000000) (9414959619/10000000000) pt138.2 hd17.1 (by norm_num)) (imul_nx (-15868081/10000000000) (15868081/10000000000) pt138.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-332587691/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (94308277/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-783573609/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-47176177/625000000) := imul_px (-783573609/10000000000) (-47176177/625000000) hp17 hc17 (by norm_num)
  have hi17 : (2133131417/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2164180423/10000000000) := imul_nn (2133131417/10000000000) (2164180423/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (220774999/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (340060641/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2904875069/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1706212513/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3737377/16777216) := rpow_mid 18 (by norm_num) rp142 rp143 h1 h2
  have hx18r : (20688919746544276489/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16555037799119095709/409600000000000000) := imul_nn (20688919746544276489/512000000000000000) (16555037799119095709/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2840519/1048576) (2850873/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2779/1024) (5177/1048576) (by norm_num) hx18
  have hc18r : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9078525443/10000000000) := cos_encl2 _ (2779/1024) (isub (-1823919069/2000000000) (-9078525443/10000000000) (imul_py (-2274778961/2500000000) (-568687809/625000000) pt141.1 hd18.1 (by norm_num)) (imul_px (-20479501/10000000000) (20479501/10000000000) pt141.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (167717857/400000000) := sin_encl2 _ (2779/1024) (iadd (1025762017/2500000000) (167717857/400000000) (imul_nn (32406031/78125000) (165920901/400000000) pt141.2 hd18.1 (by norm_num)) (imul_nx (-449239/100000000) (449239/100000000) pt141.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9078525443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (167717857/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-2031526917/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-999834891/5000000000) := imul_px (-2031526917/10000000000) (-999834891/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (225938157/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (93404183/1000000000) := imul_nn (225938157/2500000000) (93404183/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (176223073/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (360407673/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3808627697/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (543308357/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (56779/262144) := rpow_mid 19 (by norm_num) rp145 rp146 h1 h2
  have hx19r : (168607409263953969237/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42161789797569480101/1024000000000000000) := imul_nn (168607409263953969237/4096000000000000000) (42161789797569480101/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (908277/262144) (910859/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3553/1024) (1291/262144) (by norm_num) hx19
  have hc19r : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4725233841/5000000000) := cos_encl2 _ (3553/1024) (isub (-2370581329/2500000000) (-4725233841/5000000000) (imul_py (-4733226949/5000000000) (-94663391/100000000) pt144.1 hd19.1 (by norm_num)) (imul_nx (-7935709/5000000000) (7935709/5000000000) pt144.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-317611141/1000000000) := sin_encl2 _ (3553/1024) (iadd (-3269390789/10000000000) (-317611141/1000000000) (imul_py (-3222770641/10000000000) (-1611365779/5000000000) pt144.2 hd19.1 (by norm_num)) (imul_nx (-11655037/2500000000) (11655037/2500000000) pt144.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4725233841/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-317611141/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-205382137/1000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-404702041/2000000000) := imul_px (-205382137/1000000000) (-404702041/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-141626541/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-680060931/10000000000) := imul_px (-141626541/2000000000) (-680060931/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1877598297/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1302694859/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (193780937/625000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (146656237/400000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1769149/8388608) := rpow_mid 20 (by norm_num) rp148 rp149 h1 h2
  have hx20r : (171544617180468244887/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343170119132532970511/8192000000000000000) := imul_nn (171544617180468244887/4096000000000000000) (343170119132532970511/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4385033/1048576) (4395767/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8575/2048) (5367/1048576) (by norm_num) hx20
  have hc20r : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-310690483/625000000) := cos_encl2 _ (8575/2048) (isub (-5059675027/10000000000) (-310690483/625000000) (imul_py (-2507697113/5000000000) (-5015328529/10000000000) pt147.1 hd20.1 (by norm_num)) (imul_nx (-44280801/10000000000) (44280801/10000000000) pt147.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8625563949/10000000000) := sin_encl2 _ (8575/2048) (iadd (-8677018561/10000000000) (-8625563949/10000000000) (imul_py (-8651347917/10000000000) (-8651234593/10000000000) pt147.2 hd20.1 (by norm_num)) (imul_nx (-6417661/2500000000) (6417661/2500000000) pt147.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-310690483/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8625563949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1067080381/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-518095349/5000000000) := imul_px (-1067080381/10000000000) (-518095349/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-914987249/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-898978407/5000000000) := imul_px (-914987249/5000000000) (-898978407/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1472339339/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2338885557/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (635260247/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1868449111/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3449737/16777216) := rpow_mid 21 (by norm_num) rp151 rp152 h1 h2
  have hx21r : (174338488351302429503/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2179744867553962681/51200000000000000) := imul_nn (174338488351302429503/4096000000000000000) (2179744867553962681/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (637533/131072) (638883/131072) hx21r (by norm_num)
  have hd21 := dtrig _ (2493/512) (675/131072) (by norm_num) hx21
  have hc21r : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1611972089/10000000000) := cos_encl2 _ (2493/512) (isub (1510217343/10000000000) (1611972089/10000000000) (imul_nn (312216873/2000000000) (1561105067/10000000000) pt150.1 hd21.1 (by norm_num)) (imul_nx (-25433511/5000000000) (25433511/5000000000) pt150.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4934612769/5000000000) := sin_encl2 _ (2493/512) (iadd (-4942717703/5000000000) (-4934612769/5000000000) (imul_py (-4938697981/5000000000) (-4938632491/5000000000) pt150.2 hd21.1 (by norm_num)) (imul_px (-2009861/2500000000) (2009861/2500000000) pt150.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1611972089/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4934612769/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (153429877/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (331454263/10000000000) := imul_nn (153429877/5000000000) (331454263/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2032646673/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-501329849/2500000000) := imul_px (-2032646673/10000000000) (-501329849/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-659454731/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1003715647/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-762126179/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-27374057/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3367361/16777216) := rpow_mid 22 (by norm_num) rp154 rp155 h1 h2
  have hx22r : (177002364006603250099/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354088186159657926789/8192000000000000000) := imul_nn (177002364006603250099/4096000000000000000) (354088186159657926789/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (722777/131072) (724135/131072) hx22r (by norm_num)
  have hd22 := dtrig _ (1413/256) (679/131072) (by norm_num) hx22
  have hc22r : (449200981/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3629481881/5000000000) := cos_encl2 _ (1413/256) (isub (449200981/625000000) (3629481881/5000000000) (imul_nn (1805760317/2500000000) (722313819/1000000000) pt153.1 hd22.1 (by norm_num)) (imul_nx (-8956393/2500000000) (8956393/2500000000) pt153.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6953072771/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6878143077/10000000000) := sin_encl2 _ (1413/256) (iadd (-6953072771/10000000000) (-6878143077/10000000000) (imul_py (-3457827161/5000000000) (-3457780763/5000000000) pt153.2 hd22.1 (by norm_num)) (imul_px (-37418449/10000000000) (37418449/10000000000) pt153.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (449200981/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (3629481881/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6953072771/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6878143077/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1425233469/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1456949203/10000000000) := imul_nn (1425233469/10000000000) (1456949203/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1395553713/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1363943999/10000000000) := imul_px (-1395553713/10000000000) (-1363943999/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-242517091/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-550482091/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-539419973/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-375203571/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1645243/8388608) := rpow_mid 23 (by norm_num) rp157 rp158 h1 h2
  have hx23r : (89773902643348430089/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359180268917434673991/8192000000000000000) := imul_nn (89773902643348430089/2048000000000000000) (359180268917434673991/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6433849/1048576) (6444999/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12577/2048) (5575/1048576) (by norm_num) hx23
  have hc23r : (618223701/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4953387773/5000000000) := cos_encl2 _ (12577/2048) (isub (618223701/625000000) (4953387773/5000000000) (imul_nn (9899107423/10000000000) (9899247339/10000000000) pt156.1 hd23.1 (by norm_num)) (imul_nx (-7528207/10000000000) (7528207/10000000000) pt156.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-734288669/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-681646993/5000000000) := sin_encl2 _ (12577/2048) (iadd (-734288669/5000000000) (-681646993/5000000000) (imul_py (-1415945669/10000000000) (-283185131/2000000000) pt156.2 hd23.1 (by norm_num)) (imul_px (-52631669/10000000000) (52631669/10000000000) pt156.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (618223701/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4953387773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-734288669/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-681646993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (383279757/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1942998543/10000000000) := imul_nn (383279757/2000000000) (1942998543/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-288029503/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-264125159/10000000000) := imul_px (-288029503/10000000000) (-264125159/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (70381333/1000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (348129113/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-489141879/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1764939443/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3178815/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3218529/16777216) := rpow_mid 24 (by norm_num) rp160 rp161 h1 h2
  have hx24r : (181984896487160318263/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (364055600427951012179/8192000000000000000) := imul_nn (181984896487160318263/4096000000000000000) (364055600427951012179/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (234451/524288) (240173/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (927/2048) (2861/524288) (by norm_num) hx24
  have hc24r : (8968971803/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9016836137/10000000000) := cos_encl2 _ (927/2048) (isub (8968971803/10000000000) (9016836137/10000000000) (imul_nn (8992837021/10000000000) (8992970919/10000000000) pt159.1 hd24.1 (by norm_num)) (imul_px (-11932609/5000000000) (11932609/5000000000) pt159.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1081060843/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (884491283/2000000000) := sin_encl2 _ (927/2048) (iadd (1081060843/2500000000) (884491283/2000000000) (imul_nn (874663467/2000000000) (1093345613/2500000000) pt159.2 hd24.1 (by norm_num)) (imul_px (-49073963/10000000000) (49073963/10000000000) pt159.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (8968971803/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9016836137/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1081060843/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (884491283/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1699370271/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1729783333/10000000000) := imul_nn (1699370271/10000000000) (1729783333/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (20483091/250000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (169680169/2000000000) := imul_nn (20483091/250000000) (169680169/2000000000) hp24 hs24 (by norm_num)
  have hS24 : (2403183601/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (624459957/2000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-325277151/2000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-458269299/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3111611/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (787747/4194304) := rpow_mid 25 (by norm_num) rp163 rp164 h1 h2
  have hx25r : (23040310794921710041/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368731882366229897747/8192000000000000000) := imul_nn (23040310794921710041/512000000000000000) (368731882366229897747/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (533697/524288) (539455/524288) hx25r (by norm_num)
  have hd25 := dtrig _ (131/128) (2879/524288) (by norm_num) hx25
  have hc25r : (1031473803/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (525122739/1000000000) := cos_encl2 _ (131/128) (isub (1031473803/2000000000) (525122739/1000000000) (imul_nn (5204258969/10000000000) (1301084359/2500000000) pt162.1 hd25.1 (by norm_num)) (imul_px (-23444977/5000000000) (23444977/5000000000) pt162.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1063789181/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4283799449/5000000000) := sin_encl2 _ (131/128) (iadd (1063789181/1250000000) (4283799449/5000000000) (imul_nn (8538891801/10000000000) (1707804109/2000000000) pt162.2 hd25.1 (by norm_num)) (imul_px (-28578353/10000000000) (28578353/10000000000) pt162.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1031473803/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (525122739/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1063789181/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (4283799449/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (956519017/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (986251503/10000000000) := imul_nn (956519017/10000000000) (986251503/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (1578377779/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1609110911/10000000000) := imul_nn (1578377779/10000000000) (1609110911/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (1679851309/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (513568911/1250000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-6000997/1250000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (692572313/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1524191/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (385929/2097152) := rpow_mid 26 (by norm_num) rp166 rp167 h1 h2
  have hx26r : (186568382056670010231/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373224732720077810693/8192000000000000000) := imul_nn (186568382056670010231/4096000000000000000) (373224732720077810693/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1642261/1048576) (1653995/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3219/2048) (5867/1048576) (by norm_num) hx26
  have hc26r : (-32881107/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (46142033/10000000000) := cos_encl2 _ (3219/2048) (isub (-32881107/5000000000) (46142033/10000000000) (imul_py (-1226271/1250000000) (-9810013/10000000000) pt165.1 hd26.1 (by norm_num)) (imul_px (-27976023/5000000000) (27976023/5000000000) pt165.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4999891883/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000050079/10000000000) := sin_encl2 _ (3219/2048) (iadd (4999891883/5000000000) (10000050079/10000000000) (imul_nn (156247479/156250000) (9999995189/10000000000) pt165.2 hd26.1 (by norm_num)) (imul_nx (-5489/1000000000) (5489/1000000000) pt165.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-32881107/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (46142033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4999891883/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (10000050079/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-12101911/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (8491301/10000000000) := imul_px (-12101911/10000000000) (8491301/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (1816937973/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1840262093/10000000000) := imul_nn (1816937973/10000000000) (1840262093/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (3347600707/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4117042589/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1768929997/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1266417203/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2988753/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3027485/16777216) := rpow_mid 27 (by norm_num) rp169 rp170 h1 h2
  have hx27r : (23591188307243972249/512000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (377548000511496997637/8192000000000000000) := imul_nn (23591188307243972249/512000000000000000) (377548000511496997637/8192000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2195827/1048576) (2207373/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (1075/512) (5773/1048576) (by norm_num) hx27
  have hc27r : (-509262413/1000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4997476907/10000000000) := cos_encl2 _ (1075/512) (isub (-509262413/1000000000) (-4997476907/10000000000) (imul_py (-4036071/8000000) (-5045012287/10000000000) pt168.1 hd27.1 (by norm_num)) (imul_px (-2376769/500000000) (2376769/500000000) pt168.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (4303079079/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1082730139/1250000000) := sin_encl2 _ (1075/512) (iadd (4303079079/5000000000) (1082730139/1250000000) (imul_nn (8633934207/10000000000) (8634065063/10000000000) pt168.2 hd27.1 (by norm_num)) (imul_nx (-27776049/10000000000) (27776049/10000000000) pt168.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-509262413/1000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-4997476907/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (4303079079/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (1082730139/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-459487533/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-890268331/10000000000) := imul_px (-459487533/5000000000) (-890268331/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (1533131659/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (195381001/1250000000) := imul_nn (1533131659/10000000000) (195381001/1250000000) hp27 hs27 (by norm_num)
  have hS27 : (2428625641/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (1613387129/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (412757707/1250000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (2047941207/5000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2932397/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2970821/16777216) := rpow_mid 28 (by norm_num) rp172 rp173 h1 h2
  have hx28r : (95406013433054267927/2048000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (47714252906775405189/1024000000000000000) := imul_nn (95406013433054267927/2048000000000000000) (47714252906775405189/1024000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (682273/262144) (685279/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (2671/1024) (1503/262144) (by norm_num) hx28
  have hc28r : (-432051073/500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-858259477/1000000000) := cos_encl2 _ (2671/1024) (isub (-432051073/500000000) (-858259477/1000000000) (imul_py (-861187889/1000000000) (-430586867/500000000) pt171.1 hd28.1 (by norm_num)) (imul_px (-2914257/1000000000) (2914257/1000000000) pt171.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (503340783/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (256612181/500000000) := sin_encl2 _ (2671/1024) (iadd (503340783/1000000000) (256612181/500000000) (imul_nn (317673997/625000000) (2541433749/5000000000) pt171.2 hd28.1 (by norm_num)) (imul_nx (-24688061/5000000000) (24688061/5000000000) pt171.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-432051073/500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-858259477/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (503340783/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (256612181/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-765053273/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1500104377/10000000000) := imul_px (-765053273/5000000000) (-1500104377/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (879761577/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (7099927/78125000) := imul_nn (879761577/10000000000) (7099927/78125000) hp28 hs28 (by norm_num)
  have hS28 : (179703819/2000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (1726669881/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (4181823233/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (500467307/1000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1439513/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1458575/8388608) := rpow_mid 29 (by norm_num) rp175 rp176 h1 h2
  have hx29r : (24102682639057661233/512000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (3085870713700350147/65536000000000000) := imul_nn (24102682639057661233/512000000000000000) (3085870713700350147/65536000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (405393/131072) (406895/131072) hx29r (by norm_num)
  have hd29 := dtrig _ (3173/1024) (751/131072) (by norm_num) hx29
  have hc29r : (-9993234383/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9988148981/10000000000) := cos_encl2 _ (3173/1024) (isub (-9993234383/10000000000) (-9988148981/10000000000) (imul_py (-124884671/125000000) (-2497652421/2500000000) pt174.1 hd29.1 (by norm_num)) (imul_px (-2460703/10000000000) (2460703/10000000000) pt174.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (186107671/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (486710173/10000000000) := sin_encl2 _ (3173/1024) (iadd (186107671/5000000000) (486710173/10000000000) (imul_nn (13420601/312500000) (429466283/10000000000) pt174.2 hd29.1 (by norm_num)) (imul_nx (-5724389/1000000000) (5724389/1000000000) pt174.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-9993234383/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9988148981/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (186107671/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (486710173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-1737580519/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-856999773/5000000000) := imul_px (-1737580519/10000000000) (-856999773/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (63873389/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (84627067/10000000000) := imul_nn (63873389/10000000000) (84627067/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-52441339/625000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (2534067/2000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (2122848311/5000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (5089300137/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2828387/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2866221/16777216) := rpow_mid 30 (by norm_num) rp178 rp179 h1 h2
  have hx30r : (194762765666065810967/4096000000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (389617363661648168521/8192000000000000000) := imul_nn (194762765666065810967/4096000000000000000) (389617363661648168521/8192000000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (3740357/1048576) (3752251/1048576) hx30r (by norm_num)
  have hd30 := dtrig _ (7317/2048) (5947/1048576) (by norm_num) hx30
  have hc30r : (-1138564141/1250000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2265240413/2500000000) := cos_encl2 _ (7317/2048) (isub (-1138564141/1250000000) (-2265240413/2500000000) (imul_py (-4542405223/5000000000) (-4542332167/5000000000) pt177.1 hd30.1 (by norm_num)) (imul_nx (-11851341/5000000000) (11851341/5000000000) pt177.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-2115392557/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-515958609/1250000000) := sin_encl2 _ (7317/2048) (iadd (-2115392557/5000000000) (-515958609/1250000000) (imul_py (-4179260601/10000000000) (-835838677/2000000000) pt177.2 hd30.1 (by norm_num)) (imul_nx (-51524513/10000000000) (51524513/10000000000) pt177.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-1138564141/1250000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-2265240413/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-2115392557/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-515958609/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-1556099153/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-763771121/5000000000) := imul_px (-1556099153/10000000000) (-763771121/5000000000) hp30 hc30 (by norm_num)
  have hi30 : (-722787687/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-347931533/5000000000) := imul_px (-722787687/10000000000) (-347931533/5000000000) hp30 hs30 (by norm_num)
  have hS30 : (-2395160577/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-1514871907/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (704581787/2000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (4393437071/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have e1 := imul_nx (721931143/10000000000) (1150799809/10000000000) hM hS30 (by norm_num)
  have e2 := imul_nn (49251058189/10000000000) (61435717383/10000000000) hT hI30 (by norm_num)
  have e3 := icmul (-4668297459/1000000000) (-2291313363/500000000) (((30:ℕ)):ℝ) (by positivity) hr30 (by norm_num)
  have hPR : (1645007371/5000000000) ≤ PRe 30 σ t ∧ PRe 30 σ t ≤ (4190062483/2500000000) := iadd (1645007371/5000000000) (4190062483/2500000000) (iadd (12493247333/2500000000) (7823314649/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4186597131/1250000000) (-10589124757/5000000000) hT hS30 (by norm_num)
  have f2 := imul_py (-1055454609/5000000000) (-1678886289/10000000000) hM hI30 (by norm_num)
  have f3 := icmul (-2168363061/1000000000) (-1043794599/500000000) (((30:ℕ)):ℝ) (by positivity) hi30 (by norm_num)
  have hPI : (-10937998779/10000000000) ≤ PIm 30 σ t ∧ PIm 30 σ t ≤ (1308145157/5000000000) := isub (-10937998779/10000000000) (1308145157/5000000000) (isub (-31813890759/10000000000) (-2383417537/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (133/256) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (5/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (727969349/10000000000) (149531403/2000000000) hM hr30 (by norm_num)
  have u2 := imul_px (-2526779111/2500000000) (-243208049/250000000) hT hi30 (by norm_num)
  have hY := iadd (-1875829419/2000000000) (-1796132989/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-21759744419/10000000000) (-21355383643/10000000000) hT hr30 (by norm_num)
  have v2 := imul_nx (165811121/5000000000) (347276897/10000000000) hM hi30 (by norm_num)
  have hYI := isub (-5526755329/2500000000) (-4337401177/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1257476807/5000000000) (-2475891113/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1957903411539/10000000000) (-978471346199/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2730512619/5000000000) (6554775239/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (298931262781/10000000000) (76167296009/2500000000) hw hr30 (by norm_num)
  have g2 := imul_px (-118442771/2500000000) (-11875393/312500000) hwi hi30 (by norm_num)
  have hZ := iadd (298457491697/10000000000) (15214458573/500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-50999401/500000000) (-834194673/10000000000) hwi hr30 (by norm_num)
  have g4 := imul_nx (136176414191/10000000000) (7075742391/500000000) hw hi30 (by norm_num)
  have hZI := isub (-222710681/15625000) (-4281581527/312500000) g3 g4 (by norm_num)
  have hPR2 : (4304697901/5000000000) ≤ PRe2 30 σ t ∧ PRe2 30 σ t ≤ (22295071179/10000000000) := PRe2_encl 30 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-490425937/10000000000) ≤ PIm2 30 σ t ∧ PIm2 30 σ t ≤ (3322303987/2500000000) := PIm2_encl 30 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4304697901/5000000000)^2 ≤ PRe2 30 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 30 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 30 σ t (133/256) (67/128) (114553/8192) (2866221/16777216) (4304697901/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp30.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (114553/8192) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114553/8192) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp94 rp95 h1 h2
  have hx2r : (39701044487288365371/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (39701044487288365371/4096000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3575069/1048576) (3577571/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6985/2048) (1251/1048576) (by norm_num) hx2
  have hc2r : (-96434049/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4818527691/5000000000) := cos_encl2 _ (6985/2048) (isub (-96434049/100000000) (-4818527691/5000000000) (imul_py (-2410058393/2500000000) (-964022671/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-3097/9765625) (3097/9765625) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2669676691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1323336151/5000000000) := sin_encl2 _ (6985/2048) (iadd (-2669676691/10000000000) (-1323336151/5000000000) (imul_py (-2658175443/10000000000) (-53163471/200000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-179707/156250000) (179707/156250000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-96434049/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4818527691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2669676691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1323336151/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1681806383/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3352307681/5000000000) := imul_px (-1681806383/2500000000) (-3352307681/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-93118133/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1841321759/10000000000) := imul_px (-93118133/500000000) (-1841321759/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (818193617/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1647692319/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-93118133/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1841321759/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp97 rp98 h1 h2
  have hx3r : (62924666751845620717/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (62924666751845620717/4096000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (366475/131072) (366965/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2865/1024) (245/131072) (by norm_num) hx3
  have hc3r : (-2355326021/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9408688779/10000000000) := cos_encl2 _ (2865/1024) (isub (-2355326021/2500000000) (-9408688779/10000000000) (imul_py (-588437791/625000000) (-9414988207/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-1574857/2500000000) (1574857/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3352512381/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (846928839/2500000000) := sin_encl2 _ (2865/1024) (iadd (3352512381/10000000000) (846928839/2500000000) (imul_nn (842527731/2500000000) (3370116813/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-17598543/10000000000) (17598543/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2355326021/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9408688779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3352512381/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (846928839/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1064784471/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-41359557/78125000) := imul_px (-1064784471/2000000000) (-41359557/78125000) hp3 hc3 (by norm_num)
  have hi3 : (58949097/312500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (957188801/5000000000) := imul_nn (58949097/312500000) (957188801/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2051147887/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-999319329/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6002111/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (73055843/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp100 rp101 h1 h2
  have hx4r : (79402088974629997887/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (79402088974629997887/4096000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (140435/262144) (141677/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (551/1024) (621/262144) (by norm_num) hx4
  have hc4r : (8574747291/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (343962103/400000000) := cos_encl2 _ (551/1024) (isub (8574747291/10000000000) (343962103/400000000) (imul_nn (1717377577/2000000000) (8586911981/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-6070297/5000000000) (6070297/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5104577279/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5145275197/10000000000) := sin_encl2 _ (551/1024) (iadd (5104577279/10000000000) (5145275197/10000000000) (imul_nn (5124919047/10000000000) (5124933429/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2542721/1250000000) (2542721/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8574747291/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (343962103/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5104577279/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5145275197/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2075154381/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2092337517/5000000000) := imul_nn (2075154381/5000000000) (2092337517/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2470693431/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1251957961/5000000000) := imul_nn (2470693431/10000000000) (1251957961/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (16793287/80000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (273254547/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3991523/16000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (515394353/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp103 rp104 h1 h2
  have hx5r : (184365941182956579351/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (184365941182956579351/8192000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3833617/1048576) (3839215/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7493/2048) (2799/1048576) (by norm_num) hx5
  have hc5r : (-4352883553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2169835969/2500000000) := cos_encl2 _ (7493/2048) (isub (-4352883553/5000000000) (-2169835969/2500000000) (imul_py (-271642843/312500000) (-4346270003/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-1319613/1000000000) (1319613/1000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4966806301/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920381929/10000000000) := sin_encl2 _ (7493/2048) (iadd (-4966806301/10000000000) (-4920381929/10000000000) (imul_py (-2471801461/5000000000) (-1235896327/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-23203379/10000000000) (23203379/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4352883553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2169835969/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4966806301/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4920381929/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3772857677/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-747566159/2000000000) := imul_px (-3772857677/10000000000) (-747566159/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1076243659/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2119002929/10000000000) := imul_px (-1076243659/5000000000) (-2119002929/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-836848401/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1551794419/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (342214557/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (114492209/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp106 rp107 h1 h2
  have hx6r : (205251422478374391913/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (205251422478374391913/8192000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6506973/1048576) (6513187/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12715/2048) (3107/1048576) (by norm_num) hx6
  have hc6r : (62311661/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987165803/5000000000) := cos_encl2 _ (12715/2048) (isub (62311661/62500000) (4987165803/5000000000) (imul_nn (4986038397/5000000000) (2493030143/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-1105517/5000000000) (1105517/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-775745961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-358323289/5000000000) := sin_encl2 _ (12715/2048) (iadd (-775745961/10000000000) (-358323289/5000000000) (imul_py (-186549477/2500000000) (-746194631/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-29548053/10000000000) (29548053/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (62311661/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4987165803/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-775745961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-358323289/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1951396781/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3931969183/10000000000) := imul_nn (1951396781/5000000000) (3931969183/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-76451469/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-17533609/625000000) := imul_px (-76451469/2500000000) (-17533609/625000000) hp6 hs6 (by norm_num)
  have hS6 : (55727419/250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (595043691/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (36408681/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (44357773/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp109 rp110 h1 h2
  have hx7r : (222909845304626277587/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (222909845304626277587/8192000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1089343/524288) (1092801/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2131/1024) (1729/524288) (by norm_num) hx7
  have hc7r : (-2456402197/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1213805829/2500000000) := cos_encl2 _ (2131/1024) (isub (-2456402197/5000000000) (-1213805829/2500000000) (imul_py (-976805427/2000000000) (-195360023/400000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-28777259/10000000000) (28777259/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8710029503/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8742290101/10000000000) := sin_encl2 _ (2131/1024) (iadd (8710029503/10000000000) (8742290101/10000000000) (imul_nn (2181534019/2500000000) (1090772941/1250000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-16106573/10000000000) (16106573/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2456402197/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1213805829/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8710029503/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8742290101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-35752369/200000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1753286919/10000000000) := imul_px (-35752369/200000000) (-1753286919/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3145309659/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3181050541/10000000000) := imul_nn (3145309659/10000000000) (3181050541/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (44147831/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (125377569/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (159085917/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3358481633/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp112 rp113 h1 h2
  have hx8r : (238206266923943146253/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (238206266923943146253/8192000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4136809/1048576) (4144279/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8087/2048) (3735/1048576) (by norm_num) hx8
  have hc8r : (-1388283003/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3444957053/5000000000) := cos_encl2 _ (8087/2048) (isub (-1388283003/2000000000) (-3444957053/5000000000) (imul_py (-6915686497/10000000000) (-27014229/39062500) pt18.1 hd8.1 (by norm_num)) (imul_nx (-12864259/5000000000) (12864259/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7247740877/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7198428067/10000000000) := sin_encl2 _ (8087/2048) (iadd (-7247740877/10000000000) (-7198428067/10000000000) (imul_py (-902888423/1250000000) (-180576539/250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-24633493/10000000000) (24633493/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1388283003/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3444957053/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7247740877/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7198428067/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-147280319/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2320077349/10000000000) := imul_px (-147280319/625000000) (-2320077349/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-492095441/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2423964893/10000000000) := imul_px (-492095441/2000000000) (-2423964893/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-957503397/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-13228043/78125000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (144248227/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (46725837/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp115 rp116 h1 h2
  have hx9r : (62924666751872197013/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (62924666751872197013/2048000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (366475/65536) (366965/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (2865/512) (245/65536) (by norm_num) hx9
  have hc9r : (7704684869/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (484511637/625000000) := cos_encl2 _ (2865/512) (isub (7704684869/10000000000) (484511637/625000000) (imul_nn (7728408527/10000000000) (3864231267/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-11861829/5000000000) (11861829/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6374825207/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6316996641/10000000000) := sin_encl2 _ (2865/512) (iadd (-6374825207/10000000000) (-6316996641/10000000000) (imul_py (-6345933097/10000000000) (-6345888751/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-2889211/1000000000) (2889211/1000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7704684869/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (484511637/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6374825207/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6316996641/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (304914707/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2475515143/10000000000) := imul_nn (304914707/1250000000) (2475515143/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2035680767/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-499993241/2500000000) := imul_px (-2035680767/10000000000) (-499993241/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (262155431/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (782325639/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-82152477/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-33295507/312500000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp118 rp119 h1 h2
  have hx10r : (26376803015763972983/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (26376803015763972983/819200000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (820317/1048576) (828323/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (805/1024) (4003/1048576) (by norm_num) hx10
  have hc10r : (7038805623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7092885189/10000000000) := cos_encl2 _ (805/1024) (isub (7038805623/10000000000) (7092885189/10000000000) (imul_nn (7065819661/10000000000) (7065871151/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-13507019/5000000000) (13507019/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7049234717/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (887904379/1250000000) := sin_encl2 _ (805/1024) (iadd (7049234717/10000000000) (887904379/1250000000) (imul_nn (1769052273/2500000000) (7076260657/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-43159/16000000) (43159/16000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7038805623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7092885189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7049234717/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (887904379/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2108925633/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1072165611/5000000000) := imul_nn (2108925633/10000000000) (1072165611/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (2112050337/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1073730101/5000000000) := imul_nn (2112050337/10000000000) (1073730101/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (526647299/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2926656861/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (159522141/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (541001989/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp121 rp122 h1 h2
  have hx11r : (137343048592382228501/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (137343048592382228501/4096000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1108915/524288) (1113165/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1085/512) (2125/524288) (by norm_num) hx11
  have hc11r : (-327958669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2589059107/5000000000) := cos_encl2 _ (1085/512) (isub (-327958669/625000000) (-2589059107/5000000000) (imul_py (-1303187467/2500000000) (-104254141/200000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-8647209/2500000000) (8647209/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (266021553/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4277507777/5000000000) := sin_encl2 _ (1085/512) (iadd (266021553/312500000) (4277507777/5000000000) (imul_nn (1066727197/1250000000) (4266943837/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-528197/250000000) (528197/250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-327958669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2589059107/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (266021553/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4277507777/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1509743779/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-295187333/2000000000) := imul_px (-1509743779/10000000000) (-295187333/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (75825029/312500000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2461415631/10000000000) := imul_nn (75825029/312500000) (2461415631/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (280873179/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (362680049/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3224011633/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3543419609/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp124 rp125 h1 h2
  have hx12r : (284653511453057427839/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (284653511453057427839/8192000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3493659/1048576) (3502309/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (427/128) (4325/1048576) (by norm_num) hx12
  have hc12r : (-4909854861/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9803694933/10000000000) := cos_encl2 _ (427/128) (isub (-4909854861/5000000000) (-9803694933/10000000000) (imul_py (-9811744059/10000000000) (-2452915149/2500000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-7965663/10000000000) (7965663/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-492926873/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1890751211/10000000000) := sin_encl2 _ (427/128) (iadd (-492926873/2500000000) (-1890751211/10000000000) (imul_py (-965618783/5000000000) (-1931221137/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-20234963/5000000000) (20234963/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4909854861/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9803694933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-492926873/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1890751211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-168775917/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1334982577/5000000000) := imul_px (-168775917/625000000) (-1334982577/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-67777307/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-32183273/625000000) := imul_px (-67777307/1250000000) (-32183273/625000000) hp12 hs12 (by norm_num)
  have hS12 : (-394230489/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-609622479/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2681793177/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3028487241/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (553225/2097152) := rpow_mid 13 (by norm_num) rp127 rp128 h1 h2
  have hx13r : (293822643745183997247/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (293822643745183997247/8192000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1166827/262144) (1169173/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (9125/2048) (1173/262144) (by norm_num) hx13
  have hc13r : (-1291682537/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496782033/10000000000) := cos_encl2 _ (9125/2048) (isub (-1291682537/5000000000) (-2496782033/10000000000) (imul_py (-2540086269/10000000000) (-1270030419/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-8655761/2000000000) (8655761/2000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9683385501/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9660556727/10000000000) := sin_encl2 _ (9125/2048) (iadd (-9683385501/10000000000) (-9660556727/10000000000) (imul_py (-9672019529/10000000000) (-9671922699/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2841493/2500000000) (2841493/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1291682537/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2496782033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9683385501/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9660556727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-42592947/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-326039863/5000000000) := imul_px (-42592947/625000000) (-326039863/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1277230011/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-630757221/2500000000) := imul_px (-1277230011/5000000000) (-630757221/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-564602277/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-467831171/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (25466631/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (505458357/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4258639/16777216) := rpow_mid 14 (by norm_num) rp130 rp131 h1 h2
  have hx14r : (3778899178491364987/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (3778899178491364987/102400000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5753859/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11247/2048) (4605/1048576) (by norm_num) hx14
  have hc14r : (3498289431/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3529565593/5000000000) := cos_encl2 _ (11247/2048) (isub (3498289431/5000000000) (3529565593/5000000000) (imul_nn (7027821137/10000000000) (7027888911/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-1249691/400000000) (1249691/400000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1786212203/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3541525933/5000000000) := sin_encl2 _ (11247/2048) (iadd (-1786212203/2500000000) (-3541525933/5000000000) (imul_py (-7113984641/10000000000) (-7113916037/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-30864171/10000000000) (30864171/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3498289431/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3529565593/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1786212203/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3541525933/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (219719753/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1791852199/10000000000) := imul_nn (219719753/1250000000) (1791852199/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-28337661/156250000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1779482729/10000000000) := imul_px (-28337661/156250000) (-1779482729/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-125162771/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-15894497/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1686277149/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-318506093/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (513587/2097152) := rpow_mid 15 (by norm_num) rp133 rp134 h1 h2
  have hx15r : (310215274686753896863/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (310215274686753896863/8192000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (176981/1048576) (186539/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (355/2048) (4779/1048576) (by norm_num) hx15
  have hc15r : (984217933/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1232250367/1250000000) := cos_encl2 _ (355/2048) (isub (984217933/1000000000) (1232250367/1250000000) (imul_nn (9850039981/10000000000) (1970028457/2000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-7860651/10000000000) (7860651/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (26247187/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (221203011/1250000000) := sin_encl2 _ (355/2048) (iadd (26247187/156250000) (221203011/1250000000) (imul_nn (1724713071/10000000000) (344946197/2000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-44893103/10000000000) (44893103/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (984217933/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1232250367/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (26247187/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (221203011/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2384958079/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2414198949/10000000000) := imul_nn (2384958079/10000000000) (2414198949/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (12720443/312500000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (216688139/5000000000) := imul_nn (12720443/312500000) (216688139/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (376861399/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (36480101/156250000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1279222973/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-420324047/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (124163/524288) := rpow_mid 16 (by norm_num) rp136 rp137 h1 h2
  have hx16r : (158804177949313033813/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (158804177949313033813/4096000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1123481/1048576) (1133415/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (551/512) (4967/1048576) (by norm_num) hx16
  have hc16r : (1176316631/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4788703161/10000000000) := cos_encl2 _ (551/512) (isub (1176316631/2500000000) (4788703161/10000000000) (imul_nn (4746958213/10000000000) (296688217/625000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-41691689/10000000000) (41691689/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (548680349/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2205989143/2500000000) := sin_encl2 _ (551/512) (iadd (548680349/625000000) (2205989143/2500000000) (imul_nn (1760274341/2000000000) (8801470451/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-22486121/10000000000) (22486121/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1176316631/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4788703161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (548680349/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2205989143/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (275576651/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (9072567/80000000) := imul_nn (275576651/2500000000) (9072567/80000000) hp16 hc16 (by norm_num)
  have hi16 : (1028318323/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (130606761/625000000) := imul_nn (1028318323/5000000000) (130606761/625000000) hp16 hs16 (by norm_num)
  have hS16 : (2986613599/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3468797339/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (777413673/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (624530041/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3850025/16777216) := rpow_mid 17 (by norm_num) rp139 rp140 h1 h2
  have hx17r : (81138272050391007907/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (81138272050391007907/2048000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (503087/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (985/512) (1233/262144) (by norm_num) hx17
  have hc17r : (-3501576657/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3413269411/10000000000) := cos_encl2 _ (985/512) (isub (-3501576657/10000000000) (-3413269411/10000000000) (imul_py (-3457442157/10000000000) (-3457403911/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-88269/20000000) (88269/20000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9366922053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4699775079/5000000000) := sin_encl2 _ (985/512) (iadd (9366922053/10000000000) (4699775079/5000000000) (imul_nn (586449013/625000000) (9383288003/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-3252431/2000000000) (3252431/2000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3501576657/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3413269411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9366922053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4699775079/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-160707923/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-774652851/10000000000) := imul_px (-160707923/2000000000) (-774652851/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2125854129/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2157002873/10000000000) := imul_nn (2125854129/10000000000) (2157002873/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (34110531/156250000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (336768061/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1451633901/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (681212591/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3737377/16777216) := rpow_mid 18 (by norm_num) rp142 rp143 h1 h2
  have hx18r : (41387594497771449359/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (827946990049612837/20480000000000000) := imul_nn (41387594497771449359/1024000000000000000) (827946990049612837/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2850337/1048576) (2860511/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5577/2048) (5087/1048576) (by norm_num) hx18
  have hc18r : (-9156919433/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9117385739/10000000000) := cos_encl2 _ (5577/2048) (isub (-9156919433/10000000000) (-9117385739/10000000000) (imul_py (-9137206349/10000000000) (-9137098823/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-4928271/2500000000) (4928271/2500000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4019054077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (410775731/1000000000) := sin_encl2 _ (5577/2048) (iadd (4019054077/10000000000) (410775731/1000000000) (imul_nn (507922723/1250000000) (4063429603/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-44327707/10000000000) (44327707/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9156919433/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9117385739/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4019054077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (410775731/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-2039841419/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-401645859/2000000000) := imul_px (-2039841419/10000000000) (-401645859/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (4426259/50000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (36602587/400000000) := imul_nn (4426259/50000000) (36602587/400000000) hp18 hs18 (by norm_num)
  have hS18 : (28646513/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (685915193/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1894259801/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (432112763/1000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (56779/262144) := rpow_mid 19 (by norm_num) rp145 rp146 h1 h2
  have hx19r : (337294318380345406947/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2108586363956208493/51200000000000000) := imul_nn (337294318380345406947/8192000000000000000) (2108586363956208493/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (910821/262144) (913435/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3563/1024) (1307/262144) (by norm_num) hx19
  have hc19r : (-9451058901/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2354471277/2500000000) := cos_encl2 _ (3563/1024) (isub (-9451058901/10000000000) (-2354471277/2500000000) (imul_py (-9434530637/10000000000) (-2358603343/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-2066033/1250000000) (2066033/1250000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3362100109/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1633990681/5000000000) := sin_encl2 _ (3563/1024) (iadd (-3362100109/10000000000) (-1633990681/5000000000) (imul_py (-1657530669/5000000000) (-3315020133/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-47038771/10000000000) (47038771/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9451058901/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2354471277/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3362100109/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1633990681/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-204704923/1000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2016533707/10000000000) := imul_px (-204704923/1000000000) (-2016533707/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-182053263/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-174932973/2500000000) := imul_px (-182053263/2500000000) (-174932973/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-380763333/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-665309257/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (61206131/200000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1810697869/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1769149/8388608) := rpow_mid 20 (by norm_num) rp148 rp149 h1 h2
  have hx20r : (343170119132322422097/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (17162550195195947623/409600000000000000) := imul_nn (343170119132322422097/8192000000000000000) (17162550195195947623/409600000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2197693/524288) (2202947/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8595/2048) (2627/524288) (by norm_num) hx20
  have hc20r : (-198970497/400000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2443508437/5000000000) := cos_encl2 _ (8595/2048) (isub (-198970497/400000000) (-2443508437/5000000000) (imul_py (-2465335299/5000000000) (-4930608701/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-43591827/10000000000) (43591827/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1744923743/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8675098217/10000000000) := sin_encl2 _ (8595/2048) (iadd (-1744923743/2000000000) (-8675098217/10000000000) (imul_py (-543744567/625000000) (-434990193/500000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-24705643/10000000000) (24705643/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-198970497/400000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2443508437/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1744923743/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8675098217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1049066949/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-254668719/2500000000) := imul_px (-1049066949/10000000000) (-254668719/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-1840013323/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1808281991/10000000000) := imul_px (-1840013323/10000000000) (-1808281991/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1476441807/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-234929339/1000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1220293227/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1813113747/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3449737/16777216) := rpow_mid 21 (by norm_num) rp151 rp152 h1 h2
  have hx21r : (348759178808423365993/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (109012931535766433/2560000000000000) := imul_nn (348759178808423365993/8192000000000000000) (109012931535766433/2560000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2555243/524288) (2560661/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (1249/256) (2709/524288) (by norm_num) hx21
  have hc21r : (803255269/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (341688683/2000000000) := cos_encl2 _ (1249/256) (isub (803255269/5000000000) (341688683/2000000000) (imul_nn (1657465913/10000000000) (41437201/250000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-407643/80000000) (407643/80000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-616890269/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9852984151/10000000000) := sin_encl2 _ (1249/256) (iadd (-616890269/625000000) (-9852984151/10000000000) (imul_py (-197233601/200000000) (-1972309681/2000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-4282127/5000000000) (4282127/5000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (803255269/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (341688683/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-616890269/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9852984151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (65285097/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (351290731/10000000000) := imul_nn (65285097/2000000000) (351290731/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1014761537/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1001009661/5000000000) := imul_px (-1014761537/5000000000) (-1001009661/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2626458129/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1998002659/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-809229847/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-7556223/400000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3367361/16777216) := rpow_mid 22 (by norm_num) rp154 rp155 h1 h2
  have hx22r : (354088186159447149269/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (17708582215294931277/409600000000000000) := imul_nn (354088186159447149269/8192000000000000000) (17708582215294931277/409600000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5792899/1048576) (5803901/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11325/2048) (5501/1048576) (by norm_num) hx22
  have hc22r : (1451535827/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7329559879/10000000000) := cos_encl2 _ (11325/2048) (isub (1451535827/2000000000) (7329559879/10000000000) (imul_nn (3646784661/5000000000) (1823417423/2500000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-35890187/10000000000) (35890187/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1719872613/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1700717189/2500000000) := sin_encl2 _ (11325/2048) (iadd (-1719872613/2500000000) (-1700717189/2500000000) (imul_py (-1710306669/2500000000) (-1710283133/2500000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-1195743/312500000) (1195743/312500000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1451535827/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7329559879/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1719872613/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1700717189/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1439206453/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (58844743/400000000) := imul_nn (1439206453/10000000000) (58844743/400000000) hp22 hc22 (by norm_num)
  have hi22 : (-69039249/500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1349017011/10000000000) := imul_px (-69039249/500000000) (-1349017011/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-296812919/2500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-131721021/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2190014827/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-768961293/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1645243/8388608) := rpow_mid 23 (by norm_num) rp157 rp158 h1 h2
  have hx23r : (179590134458611890959/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (17963246363063239263/409600000000000000) := imul_nn (179590134458611890959/4096000000000000000) (17963246363063239263/409600000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3222343/524288) (3227833/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (6299/1024) (2745/524288) (by norm_num) hx23
  have hc23r : (4953114089/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4960063621/5000000000) := cos_encl2 _ (6299/1024) (isub (4953114089/5000000000) (4960063621/5000000000) (imul_nn (9913109773/10000000000) (9913245647/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-1376319/2000000000) (1376319/2000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1366269559/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1262446537/10000000000) := sin_encl2 _ (6299/1024) (iadd (-1366269559/10000000000) (-1262446537/10000000000) (imul_py (-82147941/625000000) (-16429363/125000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-51902503/10000000000) (51902503/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4953114089/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4960063621/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1366269559/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1262446537/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (959618441/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (486404297/2500000000) := imul_nn (959618441/5000000000) (486404297/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-267964057/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-244586931/10000000000) := imul_px (-267964057/10000000000) (-244586931/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (365992603/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (88670819/625000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-614494721/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1782509517/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3178815/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3218529/16777216) := rpow_mid 24 (by norm_num) rp160 rp161 h1 h2
  have hx24r : (364055600427740005553/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (18207070394068521547/409600000000000000) := imul_nn (364055600427740005553/8192000000000000000) (18207070394068521547/409600000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (240165/524288) (245723/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (949/2048) (2779/524288) (by norm_num) hx24
  have hc24r : (8921655683/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4484582589/5000000000) := cos_encl2 _ (949/2048) (isub (8921655683/10000000000) (4484582589/5000000000) (imul_nn (4472673799/5000000000) (8945473263/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-4738383/2000000000) (4738383/2000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (552781747/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4517148121/10000000000) := sin_encl2 _ (949/2048) (iadd (552781747/1250000000) (4517148121/10000000000) (imul_nn (4469669653/10000000000) (1117433111/2500000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-47415677/10000000000) (47415677/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (8921655683/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4484582589/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (552781747/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4517148121/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (26412581/156250000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (172063817/1000000000) := imul_nn (26412581/156250000) (172063817/1000000000) hp24 hc24 (by norm_num)
  have hi24 : (837893919/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (866566433/10000000000) := imul_nn (837893919/10000000000) (866566433/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (242239039/1000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1569685637/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-324016993/2000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-228985771/2500000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3111611/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (787747/4194304) := rpow_mid 25 (by norm_num) rp163 rp164 h1 h2
  have hx25r : (46091485295752347071/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (18440939600675068171/409600000000000000) := imul_nn (46091485295752347071/1024000000000000000) (18440939600675068171/409600000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (539399/524288) (545017/524288) hx25r (by norm_num)
  have hd25 := dtrig _ (1059/1024) (2809/524288) (by norm_num) hx25
  have hc25r : (5066191033/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1289589481/2500000000) := cos_encl2 _ (1059/1024) (isub (5066191033/10000000000) (1289589481/2500000000) (imul_nn (511223779/1000000000) (5112311167/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-46046757/10000000000) (46046757/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (2141729741/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8621823211/10000000000) := sin_encl2 _ (1059/1024) (iadd (2141729741/2500000000) (8621823211/10000000000) (imul_nn (859430941/1000000000) (1718886553/2000000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-13695223/5000000000) (13695223/5000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (5066191033/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (1289589481/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (2141729741/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8621823211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (469804279/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (484404681/5000000000) := imul_nn (469804279/5000000000) (484404681/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (397219051/2500000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (161929497/1000000000) := imul_nn (397219051/2500000000) (161929497/1000000000) hp25 hs25 (by norm_num)
  have hS25 : (840499737/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (1027045159/2500000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-31208761/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (351675943/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1524191/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (385929/2097152) := rpow_mid 26 (by norm_num) rp166 rp167 h1 h2
  have hx26r : (373224732719866574961/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (18665635066330220749/409600000000000000) := imul_nn (373224732719866574961/8192000000000000000) (18665635066330220749/409600000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1653529/1048576) (1665255/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3241/2048) (5863/1048576) (by norm_num) hx26
  have hc26r : (-173139443/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-61317443/10000000000) := cos_encl2 _ (3241/2048) (isub (-173139443/10000000000) (-61317443/10000000000) (imul_py (-1465367/125000000) (-58613763/5000000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-55910083/10000000000) (55910083/10000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (156226579/156250000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9999968317/10000000000) := sin_encl2 _ (3241/2048) (iadd (156226579/156250000) (9999968317/10000000000) (imul_nn (2499789133/2500000000) (9999312841/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-163869/2500000000) (163869/2500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-173139443/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-61317443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (156226579/156250000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9999968317/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-7965509/2500000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-11141239/10000000000) := imul_px (-7965509/2500000000) (-11141239/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (1816704907/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (920123523/5000000000) := imul_nn (1816704907/10000000000) (920123523/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (208133557/625000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4097039397/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (892748073/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (635899733/2500000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2988753/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3027485/16777216) := rpow_mid 27 (by norm_num) rp169 rp170 h1 h2
  have hx27r : (47193500063910705919/1024000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (18881849405343956941/409600000000000000) := imul_nn (47193500063910705919/1024000000000000000) (18881849405343956941/409600000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2206965/1048576) (2218763/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (2161/1024) (5899/1048576) (by norm_num) hx27
  have hc27r : (-5185809817/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5089198137/10000000000) := cos_encl2 _ (2161/1024) (isub (-5185809817/10000000000) (-5089198137/10000000000) (imul_py (-5137544627/10000000000) (-5137463327/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_px (-4826519/1000000000) (4826519/1000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8550334481/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (67252149/78125000) := sin_encl2 _ (2161/1024) (iadd (8550334481/10000000000) (67252149/78125000) (imul_nn (4289618447/5000000000) (8579372659/10000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-28902413/10000000000) (28902413/10000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-5185809817/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-5089198137/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8550334481/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (67252149/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-299453/3200000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-453303939/5000000000) := imul_px (-299453/3200000) (-453303939/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (1523187031/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (15533819/100000000) := imul_nn (1523187031/10000000000) (15533819/100000000) hp27 hs27 (by norm_num)
  have hS27 : (2394346287/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3190431519/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3308683177/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (128030651/312500000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2932397/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2970821/16777216) := rpow_mid 28 (by norm_num) rp172 rp173 h1 h2
  have hx28r : (190857011626995888337/4096000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2386274954849862477/51200000000000000) := imul_nn (190857011626995888337/4096000000000000000) (2386274954849862477/51200000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (685149/262144) (688035/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (1341/512) (1443/262144) (by norm_num) hx28
  have hc28r : (-4346725217/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2159595607/2500000000) := cos_encl2 _ (1341/512) (isub (-4346725217/5000000000) (-2159595607/2500000000) (imul_py (-4332991039/5000000000) (-270807837/312500000) pt78.1 hd28.1 (by norm_num)) (imul_px (-6867089/2500000000) (6867089/2500000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (1235571789/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5037768431/10000000000) := sin_encl2 _ (1341/512) (iadd (1235571789/2500000000) (5037768431/10000000000) (imul_nn (623748749/1250000000) (998013119/2000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-11925709/2500000000) (11925709/2500000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-4346725217/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2159595607/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (1235571789/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (5037768431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-192423799/1250000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1509855193/10000000000) := imul_px (-192423799/1250000000) (-1509855193/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (431917549/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (892061487/10000000000) := imul_nn (431917549/5000000000) (892061487/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (170991179/2000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (840288163/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (166900731/400000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4989042319/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1439513/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1458575/8388608) := rpow_mid 29 (by norm_num) rp175 rp176 h1 h2
  have hx29r : (48216729901541523623/1024000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (154329902479981371/3276800000000000) := imul_nn (48216729901541523623/1024000000000000000) (154329902479981371/3276800000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (1627529/524288) (1633399/524288) hx29r (by norm_num)
  have hd29 := dtrig _ (6369/2048) (2935/524288) (by norm_num) hx29
  have hc29r : (-9996742591/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9993034109/10000000000) := cos_encl2 _ (6369/2048) (isub (-9996742591/10000000000) (-9993034109/10000000000) (imul_py (-9994966657/10000000000) (-9994810043/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_px (-887967/5000000000) (887967/5000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (261283009/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (373192993/10000000000) := sin_encl2 _ (6369/2048) (iadd (261283009/10000000000) (373192993/10000000000) (imul_nn (63447103/2000000000) (317240487/10000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-27976253/5000000000) (27976253/5000000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-9996742591/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9993034109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (261283009/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (373192993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-1738190511/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-34296757/200000000) := imul_px (-1738190511/10000000000) (-34296757/200000000) hp29 hc29 (by norm_num)
  have hi29 : (5604629/1250000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (64889189/10000000000) := imul_nn (5604629/1250000000) (64889189/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-110404327/1250000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-8565381/2500000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (4217355307/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (1263482877/2500000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2828387/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2866221/16777216) := rpow_mid 30 (by norm_num) rp178 rp179 h1 h2
  have hx30r : (389617363661436474577/8192000000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (19485459799547653553/409600000000000000) := imul_nn (389617363661436474577/8192000000000000000) (19485459799547653553/409600000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (1876077/524288) (1882003/524288) hx30r (by norm_num)
  have hd30 := dtrig _ (1835/512) (2963/524288) (by norm_num) hx30
  have hc30r : (-9061497563/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4506482537/5000000000) := cos_encl2 _ (1835/512) (isub (-9061497563/10000000000) (-4506482537/5000000000) (imul_py (-225932587/250000000) (-9037159157/10000000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-24194083/10000000000) (24194083/10000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-4332095673/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4229879133/10000000000) := sin_encl2 _ (1835/512) (iadd (-4332095673/10000000000) (-4229879133/10000000000) (imul_py (-4281021587/10000000000) (-4280953219/10000000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-25537043/5000000000) (25537043/5000000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-9061497563/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-4506482537/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-4332095673/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-4229879133/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-154806701/1000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-759725369/5000000000) := imul_px (-154806701/1000000000) (-759725369/5000000000) hp30 hc30 (by norm_num)
  have hi30 : (-92511949/1250000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-713094183/10000000000) := imul_px (-92511949/1250000000) (-713094183/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-1215650813/5000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-776856131/5000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (695451943/2000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (173633493/400000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2780257/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2817807/16777216) := rpow_mid 31 (by norm_num) rp180 rp181 h1 h2
  have hx31r : (393373536235278448047/8192000000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (614791021703142781/12800000000000000) := imul_nn (393373536235278448047/8192000000000000000) (614791021703142781/12800000000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (4232787/1048576) (4244909/1048576) hx31r (by norm_num)
  have hd31 := dtrig _ (8279/2048) (6061/1048576) (by norm_num) hx31
  have hc31r : (-39090329/62500000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-616372911/1000000000) := cos_encl2 _ (8279/2048) (isub (-39090329/62500000) (-616372911/1000000000) (imul_py (-6209142739/10000000000) (-6209039011/10000000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-45309901/10000000000) (45309901/10000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-984334371/1250000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-975345449/1250000000) := sin_encl2 _ (8279/2048) (iadd (-984334371/1250000000) (-975345449/1250000000) (imul_py (-1959696189/2500000000) (-1959663451/2500000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-8972553/2500000000) (8972553/2500000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-39090329/62500000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-616372911/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-984334371/1250000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-975345449/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-1050462749/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-255357489/2500000000) := imul_px (-1050462749/10000000000) (-255357489/2500000000) hp31 hc31 (by norm_num)
  have hi31 : (-661293097/5000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-323261143/2500000000) := imul_px (-661293097/5000000000) (-323261143/2500000000) hp31 hs31 (by norm_num)
  have hS31 : (-5570823/16000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-1287571109/5000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (2154673521/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (3047792753/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2734435/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1385855/8388608) := rpow_mid 32 (by norm_num) rp182 rp183 h1 h2
  have hx32r : (397010444873308530787/8192000000000000000) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (19855200987144803541/409600000000000000) := imul_nn (397010444873308530787/8192000000000000000) (19855200987144803541/409600000000000000) hT hL32 (by norm_num)
  have hx32 := ared 7 (2349275/524288) (2355493/524288) hx32r (by norm_num)
  have hd32 := dtrig _ (9189/2048) (3109/524288) (by norm_num) hx32
  have hc32r : (-286805233/1250000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-13617551/62500000) := cos_encl2 _ (9189/2048) (isub (-286805233/1250000000) (-13617551/62500000) (imul_py (-89465787/400000000) (-2236605349/10000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-57797189/10000000000) (57797189/10000000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32r : (-9759925209/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-973322747/1000000000) := sin_encl2 _ (9189/2048) (iadd (-9759925209/10000000000) (-973322747/1000000000) (imul_py (-1218332753/1250000000) (-1949298131/2000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-2652637/2000000000) (2652637/2000000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hc32 : (-286805233/1250000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-13617551/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc32r; exact hc32r
  have hs32 : (-9759925209/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-973322747/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs32r; exact hs32r
  have hr32 : (-11845543/312500000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-177556553/5000000000) := imul_px (-11845543/312500000) (-177556553/5000000000) hp32 hc32 (by norm_num)
  have hi32 : (-322481183/2000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-79318517/500000000) := imul_px (-322481183/2000000000) (-79318517/500000000) hp32 hs32 (by norm_num)
  have hS32 : (-3860821751/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-732563831/2500000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (271133803/5000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (1461422413/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have e1 := imul_nx (698224901/5000000000) (1855004201/10000000000) hM hS32 (by norm_num)
  have e2 := imul_nn (7582810189/10000000000) (20440646983/10000000000) hT hI32 (by norm_num)
  have e3 := icmul (-11845543/9765625) (-177556553/156250000) (((32:ℕ)):ℝ) (by positivity) hr32 (by norm_num)
  have hPR : (-3150576041/10000000000) ≤ PRe 32 σ t ∧ PRe 32 σ t ≤ (683251987/625000000) := iadd (-3150576041/10000000000) (683251987/625000000) (iadd (8979259991/10000000000) (1393478199/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-54000605009/10000000000) (-5121910677/1250000000) hT hS32 (by norm_num)
  have f2 := imul_py (-3510839/50000000) (-51684881/2000000000) hM hI32 (by norm_num)
  have f3 := icmul (-322481183/62500000) (-79318517/15625000) (((32:ℕ)):ℝ) (by positivity) hi32 (by norm_num)
  have hPI : (-744582431/2500000000) ≤ PIm 32 σ t ∧ PIm 32 σ t ≤ (707741979/625000000) := isub (-744582431/2500000000) (707741979/625000000) (isub (-13435545151/2500000000) (-2517069851/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (133/256) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (5/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (169233589/10000000000) (22765653/1250000000) hM hr32 (by norm_num)
  have u2 := imul_px (-11276212753/5000000000) (-11091521091/5000000000) hT hi32 (by norm_num)
  have hY := iadd (-22383191917/10000000000) (-11000458479/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2650902963/5000000000) (-24828657/50000000) hT hr32 (by norm_num)
  have v2 := imul_nx (151200923/2000000000) (154942131/2000000000) hM hi32 (by norm_num)
  have hYI := isub (-6076516581/10000000000) (-1144347203/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1257476807/5000000000) (-2475891113/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-489706321359/2500000000) (-1957864349037/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2731156349/5000000000) (6556320191/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (69526329011/10000000000) (37125358637/5000000000) hw hr32 (by norm_num)
  have g2 := imul_px (-528572473/5000000000) (-173305017/2000000000) hwi hi32 (by norm_num)
  have hZ := iadd (13693836813/2000000000) (73384192189/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-248522153/10000000000) (-96986941/5000000000) hwi hr32 (by norm_num)
  have g4 := imul_nx (62117958661/2000000000) (315842147669/10000000000) hw hi32 (by norm_num)
  have hZI := isub (-158045334911/5000000000) (-310783767187/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2007046901/2500000000) ≤ PRe2 32 σ t ∧ PRe2 32 σ t ≤ (22314732419/10000000000) := PRe2_encl 32 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-940614503/10000000000) ≤ PIm2 32 σ t ∧ PIm2 32 σ t ≤ (3388199307/2500000000) := PIm2_encl 32 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2007046901/2500000000)^2 ≤ PRe2 32 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 32 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 32 σ t (133/256) (67/128) (28645/2048) (1385855/8388608) (2007046901/2500000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp32.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (135/256)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (114499/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (114499/8192) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-121/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp185 rp186 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39682329513517466083/4096000000000000000) := imul_nn (4959121503309465663/512000000000000000) (39682329513517466083/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1783941/524288) (1785211/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6971/2048) (635/524288) (by norm_num) hx2
  have hc2r : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9655032621/10000000000) := cos_encl2 _ (6971/2048) (isub (-37739527/39062500) (-9655032621/10000000000) (imul_py (-9658179309/10000000000) (-150908941/156250000) pt184.1 hd2.1 (by norm_num)) (imul_nx (-3139603/10000000000) (3139603/10000000000) pt184.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-322564281/1250000000) := sin_encl2 _ (6971/2048) (iadd (-2603911477/10000000000) (-322564281/1250000000) (imul_py (-1296106907/5000000000) (-2592211911/10000000000) pt184.2 hd2.1 (by norm_num)) (imul_nx (-11697663/10000000000) (11697663/10000000000) pt184.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9655032621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-322564281/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-420093667/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1674739867/2500000000) := imul_px (-420093667/625000000) (-1674739867/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-452893329/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-447610097/2500000000) := imul_px (-452893329/2500000000) (-447610097/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (204906333/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (825260133/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-452893329/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-447610097/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp188 rp189 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125790008440311716501/8192000000000000000) := imul_nn (7860021619269325001/512000000000000000) (125790008440311716501/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (182779/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (1427/512) (123/65536) (by norm_num) hx3
  have hc3r : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4685864301/5000000000) := cos_encl2 _ (1427/512) (isub (-9384774301/10000000000) (-4685864301/5000000000) (imul_py (-9378259711/10000000000) (-1172280399/1250000000) pt187.1 hd3.1 (by norm_num)) (imul_px (-651459/1000000000) (651459/1000000000) pt187.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3488659579/10000000000) := sin_encl2 _ (1427/512) (iadd (863362661/2500000000) (3488659579/10000000000) (imul_nn (1735526027/5000000000) (3471058169/10000000000) pt187.2 hd3.1 (by norm_num)) (imul_nx (-1760141/1000000000) (1760141/1000000000) pt187.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4685864301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3488659579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2640285021/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-328165339/625000000) := imul_px (-2640285021/5000000000) (-328165339/625000000) hp3 hc3 (by norm_num)
  have hi3 : (483711319/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (392595723/2000000000) := imul_nn (483711319/2500000000) (392595723/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1001034357/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-487401223/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3081799/250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (172538227/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp191 rp192 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7936465902698409461/409600000000000000) := imul_nn (9918243006625585011/512000000000000000) (7936465902698409461/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (547367/1048576) (552409/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (537/1024) (2521/1048576) (by norm_num) hx4
  have hc4r : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4334106381/5000000000) := cos_encl2 _ (537/1024) (isub (8644111671/10000000000) (4334106381/5000000000) (imul_nn (8656149707/10000000000) (4328087363/5000000000) pt190.1 hd4.1 (by norm_num)) (imul_px (-3009509/2500000000) (3009509/2500000000) pt190.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2513935109/5000000000) := sin_encl2 _ (537/1024) (iadd (4986233169/10000000000) (2513935109/5000000000) (imul_nn (5007044457/10000000000) (500705893/1000000000) pt190.2 hd4.1 (by norm_num)) (imul_px (-2601411/1250000000) (2601411/1250000000) pt190.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4334106381/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2513935109/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (832257361/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4195550063/10000000000) := imul_nn (832257361/2000000000) (4195550063/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (9601517/40000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (121678377/500000000) := imul_nn (9601517/40000000) (121678377/500000000) hp4 hs4 (by norm_num)
  have hS4 : (2159218091/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2245945171/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (252365121/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2606105767/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp194 rp195 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18427903153589392001/819200000000000000) := imul_nn (23029447089006186603/1024000000000000000) (18427903153589392001/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816511/1048576) (3822529/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1865/512) (3009/1048576) (by norm_num) hx5
  have hc5r : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8757278207/10000000000) := cos_encl2 _ (1865/512) (isub (-1098109899/1250000000) (-8757278207/10000000000) (imul_py (-8771096757/10000000000) (-4385530321/5000000000) pt193.1 hd5.1 (by norm_num)) (imul_nx (-2756487/2000000000) (2756487/2000000000) pt193.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1194428003/2500000000) := sin_encl2 _ (1865/512) (iadd (-193122839/400000000) (-1194428003/2500000000) (imul_py (-2401450691/5000000000) (-960576321/2000000000) pt193.2 hd5.1 (by norm_num)) (imul_nx (-25169593/10000000000) (25169593/10000000000) pt193.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8757278207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1194428003/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-756656613/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-234234863/625000000) := imul_px (-756656613/2000000000) (-234234863/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-1039624949/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-511166457/2500000000) := imul_px (-1039624949/5000000000) (-511166457/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-812032487/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1501812637/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (13887541/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (561439939/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp197 rp198 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41030933493448994711/1638400000000000000) := imul_nn (25638286245170874389/1024000000000000000) (41030933493448994711/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3247443/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12679/2048) (1619/524288) (by norm_num) hx6
  have hc6r : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4980154527/5000000000) := cos_encl2 _ (12679/2048) (isub (9954571231/10000000000) (4980154527/5000000000) (imul_nn (2489354101/2500000000) (9957463881/10000000000) pt196.1 hd6.1 (by norm_num)) (imul_nx (-2845173/10000000000) (2845173/10000000000) pt196.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-178122353/2000000000) := sin_encl2 _ (12679/2048) (iadd (-190422681/2000000000) (-178122353/2000000000) (imul_py (-460682391/5000000000) (-230340097/2500000000) pt196.2 hd6.1 (by norm_num)) (imul_px (-30748623/10000000000) (30748623/10000000000) pt196.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4980154527/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-178122353/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (386962791/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3899055473/10000000000) := imul_nn (386962791/1000000000) (3899055473/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-186356817/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-346206387/10000000000) := imul_px (-186356817/5000000000) (-346206387/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (280695367/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (599310709/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (35843839/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (13452097/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp200 rp201 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55701191539196575449/2048000000000000000) := imul_nn (27844028322819109111/1024000000000000000) (55701191539196575449/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (539673/262144) (541415/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4223/2048) (871/262144) (by norm_num) hx7
  have hc7r : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4687655791/10000000000) := cos_encl2 _ (4223/2048) (isub (-4746276583/10000000000) (-4687655791/10000000000) (imul_py (-2358489603/5000000000) (-294809573/625000000) pt199.1 hd7.1 (by norm_num)) (imul_px (-29297377/10000000000) (29297377/10000000000) pt199.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2208318691/2500000000) := sin_encl2 _ (4223/2048) (iadd (8801880807/10000000000) (2208318691/2500000000) (imul_nn (8817553449/10000000000) (4408801061/5000000000) pt199.2 hd7.1 (by norm_num)) (imul_nx (-7836321/5000000000) (7836321/5000000000) pt199.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4687655791/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2208318691/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1713946193/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-209994713/1250000000) := imul_px (-1713946193/10000000000) (-209994713/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (1577204911/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1594908913/5000000000) := imul_nn (1577204911/5000000000) (1594908913/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (531616743/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (179321283/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1290439/4000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1702525689/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp203 rp204 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238093977080901560773/8192000000000000000) := imul_nn (29754729019883394409/1024000000000000000) (238093977080901560773/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2061415/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8045/2048) (1895/524288) (by norm_num) hx8
  have hc8r : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1407343317/2000000000) := cos_encl2 _ (8045/2048) (isub (-221498167/312500000) (-1407343317/2000000000) (imul_py (-7062352031/10000000000) (-3531152949/5000000000) pt202.1 hd8.1 (by norm_num)) (imul_nx (-25589313/10000000000) (25589313/10000000000) pt202.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-705420027/1000000000) := sin_encl2 _ (8045/2048) (iadd (-7105299211/10000000000) (-705420027/1000000000) (imul_py (-110621451/156250000) (-7079726617/10000000000) pt202.2 hd8.1 (by norm_num)) (imul_nx (-25526347/10000000000) (25526347/10000000000) pt202.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1407343317/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-705420027/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1193381113/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-235034171/1000000000) := imul_px (-1193381113/5000000000) (-235034171/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1196303619/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-147261341/625000000) := imul_px (-1196303619/5000000000) (-147261341/625000000) hp8 hs8 (by norm_num)
  have hS8 : (-1855145483/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-816528289/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (416745131/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (524434961/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp206 rp207 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251580016880521872389/8192000000000000000) := imul_nn (7860021619272644689/256000000000000000) (251580016880521872389/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (182533/32768) (182779/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (1427/256) (123/32768) (by norm_num) hx9
  have hc9r : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1522957849/2000000000) := cos_encl2 _ (1427/256) (isub (3782929679/5000000000) (1522957849/2000000000) (imul_nn (1897574391/2500000000) (7590351039/10000000000) pt205.1 hd9.1 (by norm_num)) (imul_nx (-12219103/5000000000) (12219103/5000000000) pt205.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6481959513/10000000000) := sin_encl2 _ (1427/256) (iadd (-6538988609/10000000000) (-6481959513/10000000000) (imul_py (-1302099399/2000000000) (-6510451127/10000000000) pt205.2 hd9.1 (by norm_num)) (imul_px (-14245807/5000000000) (14245807/5000000000) pt205.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1522957849/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6481959513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2374893893/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2410858803/10000000000) := imul_nn (2374893893/10000000000) (2410858803/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2070257987/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1017330969/5000000000) := imul_px (-2070257987/10000000000) (-1017330969/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (51974841/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (31112089/400000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-49470709/400000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-61612001/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp209 rp210 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131821845281413703031/4096000000000000000) := imul_nn (3294769009563841099/102400000000000000) (131821845281413703031/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (796099/1048576) (804413/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1563/2048) (4157/1048576) (by norm_num) hx10
  have hc10r : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1450758813/2000000000) := cos_encl2 _ (1563/2048) (isub (1799732763/2500000000) (1450758813/2000000000) (imul_nn (1806583541/2500000000) (7226390953/10000000000) pt208.1 hd10.1 (by norm_num)) (imul_px (-3425389/1250000000) (3425389/1250000000) pt208.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3470451907/5000000000) := sin_encl2 _ (1563/2048) (iadd (860444067/1250000000) (3470451907/5000000000) (imul_nn (1382440203/2000000000) (1382451067/2000000000) pt208.2 hd10.1 (by norm_num)) (imul_px (-28648479/10000000000) (28648479/10000000000) pt208.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1450758813/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3470451907/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (427517629/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2173341371/10000000000) := imul_nn (427517629/2000000000) (2173341371/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (127746399/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2079594937/10000000000) := imul_nn (127746399/625000000) (2079594937/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (531467311/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (737785899/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (807174659/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1093802921/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp212 rp213 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274556610840242814237/8192000000000000000) := imul_nn (17155741729229241553/512000000000000000) (274556610840242814237/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2192717/1048576) (2201267/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4291/2048) (4275/1048576) (by norm_num) hx11
  have hc11r : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485882553/5000000000) := cos_encl2 _ (4291/2048) (isub (-157574633/312500000) (-2485882553/5000000000) (imul_py (-312943593/625000000) (-2503527937/5000000000) pt211.1 hd11.1 (by norm_num)) (imul_px (-2205673/625000000) (2205673/625000000) pt211.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8676566147/10000000000) := sin_encl2 _ (4291/2048) (iadd (2158916689/2500000000) (8676566147/10000000000) (imul_nn (8656080481/10000000000) (4328076211/5000000000) pt211.2 hd11.1 (by norm_num)) (imul_nx (-816549/400000000) (816549/400000000) pt211.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2485882553/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8676566147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-359312649/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-350976849/2500000000) := imul_px (-359312649/2500000000) (-350976849/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (97540219/400000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2473113777/10000000000) := imul_nn (97540219/400000000) (2473113777/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1220085959/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (7736181/50000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1622840067/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1783458349/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp215 rp216 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284519326494178459607/8192000000000000000) := imul_nn (35556529251803084467/1024000000000000000) (284519326494178459607/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3467895/1048576) (3476873/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3391/1024) (4489/1048576) (by norm_num) hx12
  have hc12r : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4924317289/5000000000) := cos_encl2 _ (3391/1024) (isub (-4931602299/5000000000) (-4924317289/5000000000) (imul_py (-9855964747/10000000000) (-9855874429/10000000000) pt214.1 hd12.1 (by norm_num)) (imul_nx (-7239851/10000000000) (7239851/10000000000) pt214.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-824465993/5000000000) := sin_encl2 _ (3391/1024) (iadd (-1733335123/10000000000) (-824465993/5000000000) (imul_py (-211392663/1250000000) (-338225161/2000000000) pt214.2 hd12.1 (by norm_num)) (imul_nx (-42193819/10000000000) (42193819/10000000000) pt214.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4924317289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-824465993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-33577189/125000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2656295233/10000000000) := imul_px (-33577189/125000000) (-2656295233/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-118015439/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-222368397/5000000000) := imul_px (-118015439/2500000000) (-222368397/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1466089161/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1109059033/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1386809189/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (48784061/156250000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp218 rp219 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29368413648009077257/819200000000000000) := imul_nn (36701860355903711091/1024000000000000000) (29368413648009077257/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2320357/524288) (2325019/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9073/2048) (2331/524288) (by norm_num) hx13
  have hc13r : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2742090733/10000000000) := cos_encl2 _ (9073/2048) (isub (-2827521283/10000000000) (-2742090733/10000000000) (imul_py (-2784819771/10000000000) (-556958449/2000000000) pt217.1 hd13.1 (by norm_num)) (imul_nx (-5337689/1250000000) (5337689/1250000000) pt217.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-959193823/1000000000) := sin_encl2 _ (9073/2048) (iadd (-4808397971/5000000000) (-959193823/1000000000) (imul_py (-192088291/200000000) (-4802159811/5000000000) pt217.2 hd13.1 (by norm_num)) (imul_nx (-773837/625000000) (773837/625000000) pt217.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2742090733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-959193823/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-738459099/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-177251729/2500000000) := imul_px (-738459099/10000000000) (-177251729/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-156975177/625000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1240066651/5000000000) := imul_px (-156975177/625000000) (-1240066651/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-110227413/500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1818065949/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (131007773/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (321023301/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2085865/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp221 rp222 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37771178147964973481/1024000000000000000) := imul_nn (472028391618141311/12800000000000000) (37771178147964973481/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5736081/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5597/1024) (4753/1048576) (by norm_num) hx14
  have hc14r : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (343725699/500000000) := cos_encl2 _ (5597/1024) (isub (6808323931/10000000000) (343725699/500000000) (imul_nn (6841383813/10000000000) (3420727049/5000000000) pt220.1 hd14.1 (by norm_num)) (imul_nx (-16529941/5000000000) (16529941/5000000000) pt220.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3631185201/5000000000) := sin_encl2 _ (5597/1024) (iadd (-7324467411/10000000000) (-3631185201/5000000000) (imul_py (-7293456371/10000000000) (-3646690721/5000000000) pt220.2 hd14.1 (by norm_num)) (imul_px (-193819/62500000) (193819/62500000) pt220.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (343725699/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3631185201/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1692920279/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (863546791/5000000000) := imul_nn (1692920279/10000000000) (863546791/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-230017/1250000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-180582097/1000000000) := imul_px (-230017/1250000) (-180582097/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-511627981/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-90972367/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-789060227/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-36367949/312500000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2011339/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp224 rp225 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211207187406657441/32000000000000000) := imul_nn (38749490327558086739/1024000000000000000) (1211207187406657441/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (74369/524288) (79231/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (75/512) (2431/524288) (by norm_num) hx15
  have hc15r : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9899671221/10000000000) := cos_encl2 _ (75/512) (isub (9886029129/10000000000) (9899671221/10000000000) (imul_nn (9892797001/10000000000) (9892903349/10000000000) pt223.1 hd15.1 (by norm_num)) (imul_px (-26437/39062500) (26437/39062500) pt223.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1505481743/10000000000) := sin_encl2 _ (75/512) (iadd (1413723923/10000000000) (1505481743/10000000000) (imul_nn (1459594987/10000000000) (1459610679/10000000000) pt223.2 hd15.1 (by norm_num)) (imul_px (-5733883/1250000000) (5733883/1250000000) pt223.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9899671221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1505481743/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2370376103/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (299861559/1250000000) := imul_nn (2370376103/10000000000) (299861559/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (338968999/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (182404483/5000000000) := imul_nn (338968999/10000000000) (182404483/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (929374061/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (461584021/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-247830291/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-399482701/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1944037/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp227 rp228 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79364659026958790331/2048000000000000000) := imul_nn (19836486013257795089/512000000000000000) (79364659026958790331/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1104817/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (537/512) (5041/1048576) (by norm_num) hx16
  have hc16r : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5027545247/10000000000) := cos_encl2 _ (537/512) (isub (4944141487/10000000000) (5027545247/10000000000) (imul_nn (2492907279/5000000000) (311617011/625000000) pt226.1 hd16.1 (by norm_num)) (imul_px (-41673071/10000000000) (41673071/10000000000) pt226.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4346182417/5000000000) := sin_encl2 _ (537/512) (iadd (345773031/400000000) (4346182417/5000000000) (imul_nn (4334147609/5000000000) (8668395391/10000000000) pt226.2 hd16.1 (by norm_num)) (imul_px (-23969443/10000000000) (23969443/10000000000) pt226.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5027545247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4346182417/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (114579129/1000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (588904301/5000000000) := imul_nn (114579129/1000000000) (588904301/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (125206181/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2036369951/10000000000) := imul_nn (125206181/625000000) (2036369951/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (751134853/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3485728707/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (764147441/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1237404549/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1882869/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp230 rp231 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324400094681195152389/8192000000000000000) := imul_nn (10135112435021736071/256000000000000000) (324400094681195152389/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (247879/131072) (249145/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3883/2048) (633/131072) (by norm_num) hx17
  have hc17r : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3149180801/10000000000) := cos_encl2 _ (3883/2048) (isub (-648148743/2000000000) (-3149180801/10000000000) (imul_py (-399372611/1250000000) (-798735907/2500000000) pt229.1 hd17.1 (by norm_num)) (imul_px (-45762827/10000000000) (45762827/10000000000) pt229.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1898259813/2000000000) := sin_encl2 _ (3883/2048) (iadd (4730164417/5000000000) (1898259813/2000000000) (imul_nn (9475758697/10000000000) (4737934601/5000000000) pt229.2 hd17.1 (by norm_num)) (imul_nx (-15429863/10000000000) (15429863/10000000000) pt229.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3149180801/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1898259813/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-735498537/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-5654807/80000000) := imul_px (-735498537/10000000000) (-5654807/80000000) hp17 hc17 (by norm_num)
  have hi17 : (2123422609/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (16828787/78125000) := imul_nn (2123422609/10000000000) (16828787/78125000) hp17 hs17 (by norm_num)
  have hS17 : (18152327/80000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (347359729/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (57751401/200000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (678297857/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (913481/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp233 rp234 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16547233795372773647/409600000000000000) := imul_nn (5169791185465345027/128000000000000000) (16547233795372773647/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2820541/1048576) (2830915/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5519/2048) (5187/1048576) (by norm_num) hx18
  have hc18r : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8996997411/10000000000) := cos_encl2 _ (5519/2048) (isub (-9039852601/10000000000) (-8996997411/10000000000) (imul_py (-9018480177/10000000000) (-1803673967/2000000000) pt232.1 hd18.1 (by norm_num)) (imul_px (-2671553/1250000000) (2671553/1250000000) pt232.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4365145941/10000000000) := sin_encl2 _ (5519/2048) (iadd (267241843/625000000) (4365145941/10000000000) (imul_nn (4320481283/10000000000) (2160267073/5000000000) pt232.2 hd18.1 (by norm_num)) (imul_nx (-8922359/2000000000) (8922359/2000000000) pt232.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8996997411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4365145941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1991154253/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-979731821/5000000000) := imul_px (-1991154253/10000000000) (-979731821/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (29101413/312500000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (961484583/10000000000) := imul_nn (29101413/312500000) (961484583/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (138943311/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (81941419/1000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1909407633/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1088243467/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1775607/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (898075/4194304) := rpow_mid 19 (by norm_num) rp236 rp237 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42141914834460100583/1024000000000000000) := imul_nn (42131977352879125191/1024000000000000000) (42141914834460100583/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1806319/524288) (1811473/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3533/1024) (2577/524288) (by norm_num) hx19
  have hc19r : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2378136271/2500000000) := cos_encl2 _ (3533/1024) (isub (-9542518043/10000000000) (-2378136271/2500000000) (imul_py (-952758911/1000000000) (-9527474017/10000000000) pt235.1 hd19.1 (by norm_num)) (imul_nx (-14928933/10000000000) (14928933/10000000000) pt235.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990408989/10000000000) := sin_encl2 _ (3533/1024) (iadd (-1542053203/5000000000) (-2990408989/10000000000) (imul_py (-3037276043/10000000000) (-379654919/1250000000) pt235.2 hd19.1 (by norm_num)) (imul_nx (-46830363/10000000000) (46830363/10000000000) pt235.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2378136271/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2990408989/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-25540283/125000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-503377367/2500000000) := imul_px (-25540283/125000000) (-503377367/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-165090493/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-158244107/2500000000) := imul_px (-165090493/2500000000) (-158244107/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-882668009/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-597047639/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1579226647/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (726562/1953125) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (864111/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1748567/8388608) := rpow_mid 20 (by norm_num) rp239 rp240 h1 h2
  have hx20r : (42865933102270578141/1024000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343008349589761006613/8192000000000000000) := imul_nn (42865933102270578141/1024000000000000000) (343008349589761006613/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2182061/524288) (2187347/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4267/1024) (2643/524288) (by norm_num) hx20
  have hc20r : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-643051253/1250000000) := cos_encl2 _ (4267/1024) (isub (-5230671223/10000000000) (-643051253/1250000000) (imul_py (-2593786791/5000000000) (-1037501533/2000000000) pt238.1 hd20.1 (by norm_num)) (imul_nx (-43097641/10000000000) (43097641/10000000000) pt238.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8522955363/10000000000) := sin_encl2 _ (4267/1024) (iadd (-8575366383/10000000000) (-8522955363/10000000000) (imul_py (-8549215189/10000000000) (-8549106557/10000000000) pt238.2 hd20.1 (by norm_num)) (imul_nx (-13075597/5000000000) (13075597/5000000000) pt238.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-643051253/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8522955363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-136288689/1250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-529925977/5000000000) := imul_px (-136288689/1250000000) (-529925977/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-446873983/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1755900259/10000000000) := imul_px (-446873983/2500000000) (-1755900259/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-285564553/1000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-70435851/312500000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (685478681/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1964097181/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3368647/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3408953/16777216) := rpow_mid 21 (by norm_num) rp242 rp243 h1 h2
  have hx21r : (43564071561370980629/1024000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2178717341231230723/51200000000000000) := imul_nn (43564071561370980629/1024000000000000000) (2178717341231230723/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5079221/1048576) (5090123/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9931/2048) (5451/1048576) (by norm_num) hx21
  have hc21r : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (176820527/1250000000) := cos_encl2 _ (9931/2048) (isub (1311546599/10000000000) (176820527/1250000000) (imul_nn (681523099/5000000000) (1363064617/10000000000) pt241.1 hd21.1 (by norm_num)) (imul_nx (-51499599/10000000000) (51499599/10000000000) pt241.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2474861867/2500000000) := sin_encl2 _ (9931/2048) (iadd (-1982750611/2000000000) (-2474861867/2500000000) (imul_py (-1238333399/1250000000) (-9906533331/10000000000) pt241.2 hd21.1 (by norm_num)) (imul_px (-7085863/10000000000) (7085863/10000000000) pt241.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (176820527/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2474861867/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (263341517/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (287424501/10000000000) := imul_nn (263341517/10000000000) (287424501/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2014369859/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-496920109/2500000000) := imul_px (-2014369859/10000000000) (-496920109/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-2592304013/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1966522731/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-643412497/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-4716651/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (821753/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3326947/16777216) := rpow_mid 22 (by norm_num) rp245 rp246 h1 h2
  have hx22r : (44229726465090650257/1024000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353921269867176529287/8192000000000000000) := imul_nn (44229726465090650257/1024000000000000000) (353921269867176529287/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5760741/1048576) (5771547/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5631/1024) (5403/1048576) (by norm_num) hx22
  have hc22r : (70433203/100000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7116194359/10000000000) := cos_encl2 _ (5631/1024) (isub (70433203/100000000) (7116194359/10000000000) (imul_nn (55310237/78125000) (7079804323/10000000000) pt244.1 hd22.1 (by norm_num)) (imul_nx (-9097509/2500000000) (9097509/2500000000) pt244.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7098800619/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3512873307/5000000000) := sin_encl2 _ (5631/1024) (iadd (-7098800619/10000000000) (-3512873307/5000000000) (imul_py (-3531160247/5000000000) (-7062226739/10000000000) pt244.2 hd22.1 (by norm_num)) (imul_px (-291841/80000000) (291841/80000000) pt244.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (70433203/100000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7116194359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7098800619/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3512873307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (689967821/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (705575987/5000000000) := imul_nn (689967821/5000000000) (705575987/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-140770277/1000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-275298517/2000000000) := imul_px (-140770277/1000000000) (-275298517/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1212368371/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-555370757/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2051115267/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-4375237/31250000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (401357/2097152) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1625215/8388608) := rpow_mid 23 (by norm_num) rp248 rp249 h1 h2
  have hx23r : (22432893367858349827/512000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359010952229774451453/8192000000000000000) := imul_nn (22432893367858349827/512000000000000000) (359010952229774451453/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6411789/1048576) (6423027/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (6267/1024) (5619/1048576) (by norm_num) hx23
  have hc23r : (4929248489/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9876037953/10000000000) := cos_encl2 _ (6267/1024) (isub (4929248489/5000000000) (9876037953/10000000000) (imul_nn (2466799157/2500000000) (9867338303/10000000000) pt247.1 hd23.1 (by norm_num)) (imul_nx (-173993/200000000) (173993/200000000) pt247.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-838169951/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1570564457/10000000000) := sin_encl2 _ (6267/1024) (iadd (-838169951/5000000000) (-1570564457/10000000000) (imul_py (-324692767/2000000000) (-405860131/2500000000) pt247.2 hd23.1 (by norm_num)) (imul_px (-52876067/10000000000) (52876067/10000000000) pt247.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4929248489/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9876037953/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-838169951/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1570564457/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1886738191/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1913390759/10000000000) := imul_nn (1886738191/10000000000) (1913390759/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-324775309/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-300577659/10000000000) := imul_px (-324775309/10000000000) (-300577659/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (33718491/500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (679010001/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-148493161/625000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1700653499/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (784899/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (794705/4194304) := rpow_mid 24 (by norm_num) rp251 rp252 h1 h2
  have hx24r : (45474772258435237309/1024000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (363883985521112174657/8192000000000000000) := imul_nn (45474772258435237309/1024000000000000000) (363883985521112174657/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (111845/262144) (114715/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (885/2048) (1435/262144) (by norm_num) hx24
  have hc24r : (9057700297/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (227592197/250000000) := cos_encl2 _ (885/2048) (isub (9057700297/10000000000) (227592197/250000000) (imul_nn (454031303/500000000) (9080762117/10000000000) pt250.1 hd24.1 (by norm_num)) (imul_px (-22925763/10000000000) (22925763/10000000000) pt250.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4138277927/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4237758507/10000000000) := sin_encl2 _ (885/2048) (iadd (4138277927/10000000000) (4237758507/10000000000) (imul_nn (2093993421/5000000000) (523506199/1250000000) pt250.2 hd24.1 (by norm_num)) (imul_px (-9941783/2000000000) (9941783/2000000000) pt250.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9057700297/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (227592197/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4138277927/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4237758507/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (339001651/2000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (215612241/1250000000) := imul_nn (339001651/2000000000) (215612241/1250000000) hp24 hc24 (by norm_num)
  have hi24 : (193603647/2500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (12545913/156250000) := imul_nn (193603647/2500000000) (12545913/156250000) hp24 hs24 (by norm_num)
  have hS24 : (94775123/400000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (308291793/1000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-400368997/2500000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-897715067/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (768183/4194304) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (48619/262144) := rpow_mid 25 (by norm_num) rp254 rp255 h1 h2
  have hx25r : (5757361772253195763/128000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368558063071686966401/8192000000000000000) := imul_nn (5757361772253195763/128000000000000000) (368558063071686966401/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1045521/1048576) (1056751/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (2053/2048) (5615/1048576) (by norm_num) hx25
  have hc25r : (1067451161/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5427593527/10000000000) := cos_encl2 _ (2053/2048) (isub (1067451161/2000000000) (5427593527/10000000000) (imul_nn (33639913/62500000) (1345615813/2500000000) pt253.1 hd25.1 (by norm_num)) (imul_px (-1805211/400000000) (1805211/400000000) pt253.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1679786489/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1057087273/1250000000) := sin_encl2 _ (2053/2048) (iadd (1679786489/2000000000) (1057087273/1250000000) (imul_nn (8427754897/10000000000) (2106968933/2500000000) pt253.2 hd25.1 (by norm_num)) (imul_px (-7205613/2500000000) (7205613/2500000000) pt253.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1067451161/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5427593527/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1679786489/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (1057087273/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (977513593/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (1006638221/10000000000) := imul_nn (977513593/10000000000) (1006638221/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (96141057/625000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1568436467/10000000000) := imul_nn (96141057/625000000) (1568436467/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (836722917/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4089556151/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-15804769/2500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (3353607/50000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (376229/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3048387/16777216) := rpow_mid 26 (by norm_num) rp257 rp258 h1 h2
  have hx26r : (46620103362535863933/1024000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373048795507024602119/8192000000000000000) := imul_nn (46620103362535863933/1024000000000000000) (373048795507024602119/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1619725/1048576) (1631475/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3175/2048) (5875/1048576) (by norm_num) hx26
  have hc26r : (148999407/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (130517903/5000000000) := cos_encl2 _ (3175/2048) (isub (148999407/10000000000) (130517903/5000000000) (imul_nn (205015997/10000000000) (12813701/625000000) pt256.1 hd26.1 (by norm_num)) (imul_px (-5601659/1000000000) (5601659/1000000000) pt256.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9996592519/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4999523413/5000000000) := sin_encl2 _ (3175/2048) (iadd (9996592519/10000000000) (4999523413/5000000000) (imul_nn (9997741209/10000000000) (1249737267/1250000000) pt256.2 hd26.1 (by norm_num)) (imul_px (-114869/1000000000) (114869/1000000000) pt256.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (148999407/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (130517903/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9996592519/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (4999523413/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (3341311/1250000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (47429691/10000000000) := imul_nn (3341311/1250000000) (47429691/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (1793388369/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1816807053/10000000000) := imul_nn (1793388369/10000000000) (1816807053/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (843405539/2500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (2068492921/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1730169293/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2487528453/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1475261/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (1494379/8388608) := rpow_mid 27 (by norm_num) rp260 rp261 h1 h2
  have hx27r : (5895016214455302707/128000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (377370025320732715271/8192000000000000000) := imul_nn (5895016214455302707/128000000000000000) (377370025320732715271/8192000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (1086593/524288) (1092479/524288) hx27r (by norm_num)
  have hd27 := dtrig _ (133/64) (2943/524288) (by norm_num) hx27
  have hc27r : (-1226876063/2500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-961860329/2000000000) := cos_encl2 _ (133/64) (isub (-1226876063/2500000000) (-961860329/2000000000) (imul_py (-4858441221/10000000000) (-1214591169/2500000000) pt259.1 hd27.1 (by norm_num)) (imul_px (-49063031/10000000000) (49063031/10000000000) pt259.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8713045007/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (273991461/312500000) := sin_encl2 _ (133/64) (iadd (8713045007/10000000000) (273991461/312500000) (imul_nn (8740317027/10000000000) (2185113683/2500000000) pt259.2 hd27.1 (by norm_num)) (imul_nx (-1363601/500000000) (1363601/500000000) pt259.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-1226876063/2500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-961860329/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8713045007/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (273991461/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-437120873/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-845786947/10000000000) := imul_px (-437120873/5000000000) (-845786947/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (766159027/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (780958339/5000000000) := imul_nn (766159027/5000000000) (780958339/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (249938041/1000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (658239779/2000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3262487347/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4049445131/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2894475/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1466201/8388608) := rpow_mid 28 (by norm_num) rp263 rp264 h1 h2
  have hx28r : (23840257168041728861/512000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (47691760526331716487/1024000000000000000) := imul_nn (23840257168041728861/512000000000000000) (47691760526331716487/1024000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (676515/262144) (679517/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (5297/2048) (1501/262144) (by norm_num) hx28
  have hc28r : (-4264152561/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8467805493/10000000000) := cos_encl2 _ (5297/2048) (isub (-4264152561/5000000000) (-8467805493/10000000000) (imul_py (-4249062481/5000000000) (-8497985653/10000000000) pt262.1 hd28.1 (by norm_num)) (imul_px (-94313/31250000) (94313/31250000) pt262.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (2611052847/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5319510257/10000000000) := sin_encl2 _ (5297/2048) (iadd (2611052847/5000000000) (5319510257/10000000000) (imul_nn (5270764773/10000000000) (2635425589/5000000000) pt262.2 hd28.1 (by norm_num)) (imul_nx (-48659079/10000000000) (48659079/10000000000) pt262.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-4264152561/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-8467805493/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (2611052847/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (5319510257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-1490617931/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-73045049/500000000) := imul_px (-1490617931/10000000000) (-73045049/500000000) hp28 hc28 (by norm_num)
  have hi28 : (900939367/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (232442357/2500000000) := imul_nn (900939367/10000000000) (232442357/2500000000) hp28 hs28 (by norm_num)
  have hS28 : (1008762479/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (366059583/2000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (2081713357/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4979214559/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have e1 := imul_py (-872251351/10000000000) (-47679789/1000000000) hM hS28 (by norm_num)
  have e2 := imul_nn (58178196143/10000000000) (4349632933/625000000) hT hI28 (by norm_num)
  have e3 := icmul (-10434325517/2500000000) (-511315343/125000000) (((28:ℕ)):ℝ) (by positivity) hr28 (by norm_num)
  have hPR : (3892160681/2500000000) ≤ PRe 28 σ t ∧ PRe 28 σ t ≤ (14106050799/5000000000) := iadd (3892160681/2500000000) (14106050799/5000000000) (iadd (7163243099/1250000000) (34558664519/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3524019119/2500000000) (12790971739/5000000000) hT hS28 (by norm_num)
  have f2 := imul_py (-2372906939/10000000000) (-1967869657/10000000000) hM hI28 (by norm_num)
  have f3 := icmul (6306575569/2500000000) (1627096499/625000000) (((28:ℕ)):ℝ) (by positivity) hi28 (by norm_num)
  have hPI : (-9969597851/10000000000) ≤ PIm 28 σ t ∧ PIm 28 σ t ≤ (2728548141/10000000000) := isub (-9969597851/10000000000) (2728548141/10000000000) (isub (16063946133/10000000000) (27954850417/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (67/128) ≤ σ ∧ σ ≤ (135/256) := ⟨h1, h2⟩
  have h2s : (3/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (345251989/5000000000) (2774893/39062500) hM hr28 (by norm_num)
  have u2 := imul_nn (125893959/100000000) (12995321013/10000000000) hT hi28 (by norm_num)
  have hY := iadd (6639949939/5000000000) (13705693621/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-20834260557/10000000000) (-20414093869/10000000000) hT hr28 (by norm_num)
  have v2 := imul_py (-110773311/2500000000) (-212917311/5000000000) hM hi28 (by norm_num)
  have hYI := isub (-4081685187/2000000000) (-31953601/16000000) v1 v2 (by norm_num)
  have hm := imul_py (-2513122559/10000000000) (-1237030029/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-978029242233/5000000000) (-1955098199843/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (327507019/500000000) (7643632889/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (142810243807/5000000000) (291573585103/10000000000) hw hr28 (by norm_num)
  have g2 := imul_nn (147531983/2500000000) (355340809/5000000000) hwi hi28 (by norm_num)
  have hZ := iadd (143105307773/5000000000) (292284266721/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-9114989/80000000) (-19138213/200000000) hwi hr28 (by norm_num)
  have g4 := imul_py (-5683385557/312500000) (-88071246729/5000000000) hw hi28 (by norm_num)
  have hZI := isub (175003119833/10000000000) (90455713587/5000000000) g3 g4 (by norm_num)
  have hPR2 : (9567613221/10000000000) ≤ PRe2 28 σ t ∧ PRe2 28 σ t ≤ (2244204531/1000000000) := PRe2_encl 28 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (536745079/10000000000) ≤ PIm2 28 σ t ∧ PIm2 28 σ t ≤ (1683898497/1250000000) := PIm2_encl 28 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9567613221/10000000000)^2 ≤ PRe2 28 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (536745079/10000000000)^2 ≤ PIm2 28 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 28 σ t (67/128) (135/256) (114499/8192) (1466201/8388608) (9567613221/10000000000) (536745079/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp28.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (135/256)) (h3 : (114499/8192) ≤ t) (h4 : t ≤ (57263/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114499/8192) ≤ t ∧ t ≤ (57263/4096) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-121/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp185 rp186 h1 h2
  have hx2r : (39682329513413271993/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19845843500227518671/2048000000000000000) := imul_nn (39682329513413271993/4096000000000000000) (19845843500227518671/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1785139/524288) (1786573/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (109/32) (717/524288) (by norm_num) hx2
  have hc2r : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9648235589/10000000000) := cos_encl2 _ (109/32) (isub (-603462447/625000000) (-9648235589/10000000000) (imul_py (-2412955471/2500000000) (-9651812857/10000000000) pt265.1 hd2.1 (by norm_num)) (imul_nx (-894317/2500000000) (894317/2500000000) pt265.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2602583623/10000000000) := sin_encl2 _ (109/32) (iadd (-2628985137/10000000000) (-2602583623/10000000000) (imul_py (-653946401/2500000000) (-653945789/2500000000) pt265.2 hd2.1 (by norm_num)) (imul_nx (-13199533/10000000000) (13199533/10000000000) pt265.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9648235589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2602583623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3358690111/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6694243477/10000000000) := imul_px (-3358690111/5000000000) (-6694243477/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-182901737/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1805752801/10000000000) := imul_px (-182901737/1000000000) (-1805752801/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1641309889/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3305756523/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-182901737/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1805752801/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp188 rp189 h1 h2
  have hx3r : (62895004220051606911/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62909835486052889737/4096000000000000000) := imul_nn (62895004220051606911/4096000000000000000) (62909835486052889737/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1462017/524288) (1464063/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5715/2048) (1023/524288) (by norm_num) hx3
  have hc3r : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1172917599/1250000000) := cos_encl2 _ (5715/2048) (isub (-9396779081/10000000000) (-1172917599/1250000000) (imul_py (-75120551/80000000) (-4695025499/5000000000) pt266.1 hd3.1 (by norm_num)) (imul_px (-3355103/5000000000) (3355103/5000000000) pt266.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1728652713/5000000000) := sin_encl2 _ (5715/2048) (iadd (171032737/500000000) (1728652713/5000000000) (imul_nn (3438976809/10000000000) (3438983357/10000000000) pt266.2 hd3.1 (by norm_num)) (imul_nx (-18322069/10000000000) (18322069/10000000000) pt266.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1172917599/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1728652713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5287324821/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-131428783/250000000) := imul_px (-5287324821/10000000000) (-131428783/250000000) hp3 hc3 (by norm_num)
  have hi3 : (1916470901/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1945336443/10000000000) := imul_nn (1916470901/10000000000) (1945336443/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2004705043/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1951394797/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (87453531/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (69791821/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp191 rp192 h1 h2
  have hx4r : (79364659026879786021/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3969168700042961257/204800000000000000) := imul_nn (79364659026879786021/4096000000000000000) (3969168700042961257/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (138009/262144) (139239/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (1083/2048) (615/262144) (by norm_num) hx4
  have hc4r : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (432296171/500000000) := cos_encl2 _ (1083/2048) (isub (862222789/1000000000) (432296171/500000000) (imul_nn (4317031887/5000000000) (539630471/625000000) pt267.1 hd4.1 (by norm_num)) (imul_px (-2958971/2500000000) (2958971/2500000000) pt267.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1013061239/2000000000) := sin_encl2 _ (1083/2048) (iadd (10049561/20000000) (1013061239/2000000000) (imul_nn (1009007281/2000000000) (504505029/1000000000) pt267.2 hd4.1 (by norm_num)) (imul_px (-4051181/2000000000) (4051181/2000000000) pt267.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (432296171/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1013061239/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1037687981/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2092380837/5000000000) := imul_nn (1037687981/2500000000) (2092380837/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1209467993/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2451687137/10000000000) := imul_nn (1209467993/5000000000) (2451687137/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2146046881/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2233366877/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2506389517/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2591270779/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp194 rp195 h1 h2
  have hx5r : (184279031535685188333/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9216124317976483237/409600000000000000) := imul_nn (184279031535685188333/8192000000000000000) (9216124317976483237/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3822213/1048576) (3828091/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7471/2048) (2939/1048576) (by norm_num) hx5
  have hc5r : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2182886381/2500000000) := cos_encl2 _ (7471/2048) (isub (-4379383593/5000000000) (-2182886381/2500000000) (imul_py (-8745173531/10000000000) (-8745139179/10000000000) pt268.1 hd5.1 (by norm_num)) (imul_nx (-2718731/2000000000) (2718731/2000000000) pt268.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-150794119/312500000) := sin_encl2 _ (7471/2048) (iadd (-243722683/500000000) (-150794119/312500000) (imul_py (-242497113/500000000) (-606240401/1250000000) pt268.2 hd5.1 (by norm_num)) (imul_nx (-122557/50000000) (122557/50000000) pt268.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2182886381/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-150794119/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3772037707/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3736745269/10000000000) := imul_px (-3772037707/10000000000) (-3736745269/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-524806249/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1032539697/5000000000) := imul_px (-524806249/2500000000) (-1032539697/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-812995413/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-187922299/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (407164521/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (105238277/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp197 rp198 h1 h2
  have hx6r : (205154667467036127379/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20520304497291415507/819200000000000000) := imul_nn (205154667467036127379/8192000000000000000) (20520304497291415507/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6494603/1048576) (6500981/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12691/2048) (3189/1048576) (by norm_num) hx6
  have hc6r : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9965316171/10000000000) := cos_encl2 _ (12691/2048) (isub (4980010419/5000000000) (9965316171/10000000000) (imul_nn (9962645467/10000000000) (4981345771/5000000000) pt269.1 hd6.1 (by norm_num)) (imul_nx (-2624629/10000000000) (2624629/10000000000) pt269.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832701583/10000000000) := sin_encl2 _ (12691/2048) (iadd (-446651997/5000000000) (-832701583/10000000000) (imul_py (-172600957/2000000000) (-107875099/1250000000) pt269.2 hd6.1 (by norm_num)) (imul_px (-30299209/10000000000) (30299209/10000000000) pt269.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9965316171/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-832701583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3871746329/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (975253889/2500000000) := imul_nn (3871746329/10000000000) (975253889/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-21855759/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-64739007/2000000000) := imul_px (-21855759/625000000) (-64739007/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2245755503/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (599409291/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (57472377/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4049927/200000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp200 rp201 h1 h2
  have hx7r : (222804766156577341121/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27857163216351352413/1024000000000000000) := imul_nn (222804766156577341121/8192000000000000000) (27857163216351352413/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2165417/1048576) (2172247/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1059/512) (3415/1048576) (by norm_num) hx7
  have hc7r : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4744210539/10000000000) := cos_encl2 _ (1059/512) (isub (-4801473963/10000000000) (-4744210539/10000000000) (imul_py (-1193213727/2500000000) (-2386414797/5000000000) pt270.1 hd7.1 (by norm_num)) (imul_px (-5723811/2000000000) (5723811/2000000000) pt270.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4401513571/5000000000) := sin_encl2 _ (1059/512) (iadd (8771892089/10000000000) (4401513571/5000000000) (imul_nn (8787436313/10000000000) (4393741459/5000000000) pt270.2 hd7.1 (by norm_num)) (imul_nx (-485757/312500000) (485757/312500000) pt270.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4744210539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4401513571/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1733878731/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1700225741/10000000000) := imul_px (-1733878731/10000000000) (-1700225741/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3143662493/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3178894991/10000000000) := imul_nn (3143662493/10000000000) (3178894991/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (127969193/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (697411423/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (320113487/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3381391341/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp203 rp204 h1 h2
  have hx8r : (238093977080692485599/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119075061001263470201/4096000000000000000) := imul_nn (238093977080692485599/8192000000000000000) (119075061001263470201/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1030609/262144) (1032495/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8059/2048) (943/262144) (by norm_num) hx8
  have hc8r : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6988104277/10000000000) := cos_encl2 _ (8059/2048) (isub (-7039431363/10000000000) (-6988104277/10000000000) (imul_py (-7013790511/10000000000) (-7013745129/10000000000) pt271.1 hd8.1 (by norm_num)) (imul_nx (-6410213/2500000000) (6410213/2500000000) pt271.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3551304161/5000000000) := sin_encl2 _ (8059/2048) (iadd (-1788278823/2500000000) (-3551304161/5000000000) (imul_py (-7127884867/10000000000) (-7127838747/10000000000) pt271.2 hd8.1 (by norm_num)) (imul_nx (-1009217/400000000) (1009217/400000000) pt271.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6988104277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3551304161/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-592606797/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1167052329/5000000000) := imul_px (-592606797/2500000000) (-1167052329/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-481741723/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-593087571/2500000000) := imul_px (-481741723/2000000000) (-593087571/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-116159401/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-327338647/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (158485251/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1009041057/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp206 rp207 h1 h2
  have hx9r : (62895004220078170679/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125819670972054987193/4096000000000000000) := imul_nn (62895004220078170679/2048000000000000000) (125819670972054987193/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5848649/1048576) (5856695/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11431/2048) (4023/1048576) (by norm_num) hx9
  have hc9r : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (30650383/40000000) := cos_encl2 _ (11431/2048) (isub (7613010693/10000000000) (30650383/40000000) (imul_nn (3818887557/5000000000) (7637831329/10000000000) pt272.1 hd9.1 (by norm_num)) (imul_nx (-24764421/10000000000) (24764421/10000000000) pt272.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3212689211/5000000000) := sin_encl2 _ (11431/2048) (iadd (-6484033023/10000000000) (-3212689211/5000000000) (imul_py (-1613682369/2500000000) (-6454681969/10000000000) pt272.2 hd9.1 (by norm_num)) (imul_px (-29303547/10000000000) (29303547/10000000000) pt272.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (30650383/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3212689211/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1194847257/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1212997223/5000000000) := imul_nn (1194847257/5000000000) (1212997223/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2052858929/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2016901353/10000000000) := imul_px (-2052858929/10000000000) (-2016901353/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (265572049/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (789301211/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-630216337/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-125982537/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp209 rp210 h1 h2
  have hx10r : (26364369056261810189/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65926465090084567347/2048000000000000000) := imul_nn (26364369056261810189/819200000000000000) (65926465090084567347/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (402201/524288) (406247/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1579/2048) (2023/524288) (by norm_num) hx10
  have hc10r : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7199057397/10000000000) := cos_encl2 _ (1579/2048) (isub (1786306791/2500000000) (7199057397/10000000000) (imul_nn (56032153/78125000) (7172168977/10000000000) pt273.1 hd10.1 (by norm_num)) (imul_px (-1344421/500000000) (1344421/500000000) pt273.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1399234857/2000000000) := sin_encl2 _ (1579/2048) (iadd (1735193457/2500000000) (1399234857/2000000000) (imul_nn (3484224059/5000000000) (1393699999/2000000000) pt273.2 hd10.1 (by norm_num)) (imul_px (-2767429/1000000000) (2767429/1000000000) pt273.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7199057397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1399234857/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2121641779/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (86277659/400000000) := imul_nn (2121641779/10000000000) (86277659/400000000) hp10 hc10 (by norm_num)
  have hi10 : (1030466589/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2096154767/10000000000) := imul_nn (1030466589/5000000000) (2096154767/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2652785877/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1473121343/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (100062563/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1088294471/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp212 rp213 h1 h2
  have hx11r : (137278305420016697783/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137310677006304197169/4096000000000000000) := imul_nn (137278305420016697783/4096000000000000000) (137310677006304197169/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1100407/524288) (1104777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4307/2048) (2185/524288) (by norm_num) hx11
  have hc11r : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1007723047/2000000000) := cos_encl2 _ (4307/2048) (isub (-5110481069/10000000000) (-1007723047/2000000000) (imul_py (-5074570187/10000000000) (-5074526117/10000000000) pt274.1 hd11.1 (by norm_num)) (imul_px (-17955441/5000000000) (17955441/5000000000) pt274.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2159479817/2500000000) := sin_encl2 _ (4307/2048) (iadd (2148886829/2500000000) (2159479817/2500000000) (imul_nn (2154173969/2500000000) (2154192677/2500000000) pt274.2 hd11.1 (by norm_num)) (imul_nx (-264357/125000000) (264357/125000000) pt274.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1007723047/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2159479817/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1456659343/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-88924017/625000000) := imul_px (-1456659343/10000000000) (-88924017/625000000) hp11 hc11 (by norm_num)
  have hi11 : (1213588353/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1231049057/5000000000) := imul_nn (1213588353/5000000000) (1231049057/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (598063267/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (761729207/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (322767721/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (710078517/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp215 rp216 h1 h2
  have hx12r : (284519326493968926437/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142293209486861379859/4096000000000000000) := imul_nn (284519326493968926437/8192000000000000000) (142293209486861379859/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1738035/524288) (1742541/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3399/1024) (2253/524288) (by norm_num) hx12
  have hc12r : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2458690813/2500000000) := cos_encl2 _ (3399/1024) (isub (-9850049993/10000000000) (-2458690813/2500000000) (imul_py (-4921226031/5000000000) (-9842361183/10000000000) pt275.1 hd12.1 (by norm_num)) (imul_nx (-7597931/10000000000) (7597931/10000000000) pt275.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-13482631/78125000) := sin_encl2 _ (3399/1024) (iadd (-1810384177/10000000000) (-13482631/78125000) (imul_py (-442022159/2500000000) (-1768072309/10000000000) pt275.2 hd12.1 (by norm_num)) (imul_nx (-42295541/10000000000) (42295541/10000000000) pt275.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2458690813/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-13482631/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-536518511/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2652553969/10000000000) := imul_px (-536518511/2000000000) (-2652553969/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-49304553/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-116365689/2500000000) := imul_px (-49304553/1000000000) (-116365689/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-1486466021/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-225819111/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2136431/7812500) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3084929829/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp218 rp219 h1 h2
  have hx13r : (293684136479881124901/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14687669505637112909/409600000000000000) := imul_nn (293684136479881124901/8192000000000000000) (14687669505637112909/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4649579/1048576) (4658581/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4545/1024) (4501/1048576) (by norm_num) hx13
  have hc13r : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16647819/62500000) := cos_encl2 _ (4545/1024) (isub (-1373162621/5000000000) (-16647819/62500000) (imul_py (-1352500301/5000000000) (-8453049/31250000) pt276.1 hd13.1 (by norm_num)) (imul_nx (-258279/62500000) (258279/62500000) pt276.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9615499703/10000000000) := sin_encl2 _ (4545/1024) (iadd (-9638810763/10000000000) (-9615499703/10000000000) (imul_py (-481359979/500000000) (-4813555443/5000000000) pt276.2 hd13.1 (by norm_num)) (imul_nx (-11611183/10000000000) (11611183/10000000000) pt276.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-16647819/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9615499703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-358626631/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-688725207/10000000000) := imul_px (-358626631/5000000000) (-688725207/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2517352407/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2486225459/10000000000) := imul_px (-2517352407/10000000000) (-2486225459/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2203719283/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-908910381/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (217279273/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (59870437/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2085865/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp221 rp222 h1 h2
  have hx14r : (3777117814793875321/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18890042483226213997/512000000000000000) := imul_nn (3777117814793875321/102400000000000000) (18890042483226213997/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1433809/262144) (1436207/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11211/2048) (1199/262144) (by norm_num) hx14
  have hc14r : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6934857173/10000000000) := cos_encl2 _ (11211/2048) (isub (3434294409/5000000000) (6934857173/10000000000) (imul_nn (6901686899/10000000000) (1725439773/2500000000) pt277.1 hd14.1 (by norm_num)) (imul_nx (-33098081/10000000000) (33098081/10000000000) pt277.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1801193307/2500000000) := sin_encl2 _ (11211/2048) (iadd (-3633991879/5000000000) (-1801193307/2500000000) (imul_py (-361820817/500000000) (-3618170323/5000000000) pt277.2 hd14.1 (by norm_num)) (imul_px (-15783709/5000000000) (15783709/5000000000) pt277.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6934857173/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1801193307/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1707905413/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (348450737/2000000000) := imul_nn (1707905413/10000000000) (348450737/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-912972767/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-895749587/5000000000) := imul_px (-912972767/5000000000) (-895749587/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-49581387/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-75567077/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1608666261/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-298198701/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2011339/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp224 rp225 h1 h2
  have hx15r : (310069039975894428229/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605746401038152517/16000000000000000) := imul_nn (310069039975894428229/8192000000000000000) (605746401038152517/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (9903/65536) (10513/65536) hx15r (by norm_num)
  have hd15 := dtrig _ (319/2048) (305/65536) (by norm_num) hx15
  have hc15r : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4943078133/5000000000) := cos_encl2 _ (319/2048) (isub (2467902437/2500000000) (4943078133/5000000000) (imul_nn (4939414757/5000000000) (19757873/20000000) pt278.1 hd15.1 (by norm_num)) (imul_px (-3609883/5000000000) (3609883/5000000000) pt278.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (15973023/100000000) := sin_encl2 _ (319/2048) (iadd (752666863/5000000000) (15973023/100000000) (imul_nn (387827403/2500000000) (775663207/5000000000) pt278.2 hd15.1 (by norm_num)) (imul_px (-22987943/5000000000) (22987943/5000000000) pt278.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4943078133/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (15973023/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2366918763/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2395617523/10000000000) := imul_nn (2366918763/10000000000) (2395617523/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (90233577/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (193529481/5000000000) := imul_nn (90233577/2500000000) (193529481/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1871104893/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1160025223/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1247731953/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-402867921/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1944037/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp227 rp228 h1 h2
  have hx16r : (158729318053812585079/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39691687000416957447/1024000000000000000) := imul_nn (158729318053812585079/4096000000000000000) (39691687000416957447/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (138009/131072) (139239/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1083/1024) (615/131072) (by norm_num) hx16
  have hc16r : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950370339/10000000000) := cos_encl2 _ (1083/1024) (isub (4868562649/10000000000) (4950370339/10000000000) (imul_nn (306839967/625000000) (1227373379/2500000000) pt279.1 hd16.1 (by norm_num)) (imul_px (-40876823/10000000000) (40876823/10000000000) pt279.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (873491689/1000000000) := sin_encl2 _ (1083/1024) (iadd (434437477/500000000) (873491689/1000000000) (imul_nn (1742357053/2000000000) (1742376233/2000000000) pt279.2 hd16.1 (by norm_num)) (imul_px (-921429/400000000) (921429/400000000) pt279.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4950370339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (873491689/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (11282761/100000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (927783/8000000) := imul_nn (11282761/100000000) (927783/8000000) hp16 hc16 (by norm_num)
  have hi16 : (1006796991/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (511584667/2500000000) := imul_nn (1006796991/5000000000) (511584667/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (2999380993/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (869944799/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (765862029/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (620301413/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1882869/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp230 rp231 h1 h2
  have hx17r : (81100023670246261681/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162238295720742347193/4096000000000000000) := imul_nn (81100023670246261681/2048000000000000000) (162238295720742347193/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1992823/1048576) (2002825/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1951/1024) (5001/1048576) (by norm_num) hx17
  have hc17r : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6475331/20000000) := cos_encl2 _ (1951/1024) (isub (-3327803223/10000000000) (-6475331/20000000) (imul_py (-328275303/1000000000) (-3282715693/10000000000) pt280.1 hd17.1 (by norm_num)) (imul_px (-45050193/10000000000) (45050193/10000000000) pt280.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9461477421/10000000000) := sin_encl2 _ (1951/1024) (iadd (2357514239/2500000000) (9461477421/10000000000) (imul_nn (9445713473/10000000000) (1180727613/1250000000) pt280.2 hd17.1 (by norm_num)) (imul_nx (-15656517/10000000000) (15656517/10000000000) pt280.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-6475331/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9461477421/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-47203563/625000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2906847/40000000) := imul_px (-47203563/625000000) (-2906847/40000000) hp17 hc17 (by norm_num)
  have hi17 : (26457849/125000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (429463321/2000000000) := imul_nn (26457849/125000000) (429463321/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (448824797/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1376533723/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2882489949/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3387919431/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (913481/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp233 rp234 h1 h2
  have hx18r : (41368084488405656597/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8275567898622967339/204800000000000000) := imul_nn (41368084488405656597/1024000000000000000) (8275567898622967339/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (707595/262144) (710133/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (2769/1024) (1269/262144) (by norm_num) hx18
  have hc18r : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9037559299/10000000000) := cos_encl2 _ (2769/1024) (isub (-2269670931/2500000000) (-9037559299/10000000000) (imul_py (-9058174579/10000000000) (-2264517111/2500000000) pt281.1 hd18.1 (by norm_num)) (imul_px (-4101829/2000000000) (4101829/2000000000) pt281.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2140265573/5000000000) := sin_encl2 _ (2769/1024) (iadd (52409787/125000000) (2140265573/5000000000) (imul_nn (529579029/1250000000) (2118340937/5000000000) pt281.2 hd18.1 (by norm_num)) (imul_nx (-5481159/1250000000) (5481159/1250000000) pt281.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9037559299/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2140265573/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-249963419/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1968297649/10000000000) := imul_px (-249963419/1250000000) (-1968297649/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (913149731/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (235711747/2500000000) := imul_nn (913149731/10000000000) (235711747/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (244416633/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (784769797/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (5930687/15625000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4330766419/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1775607/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (898075/4194304) := rpow_mid 19 (by norm_num) rp236 rp237 h1 h2
  have hx19r : (337135318675470470001/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21075926158007395171/512000000000000000) := imul_nn (337135318675470470001/8192000000000000000) (21075926158007395171/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (905733/262144) (908283/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3543/1024) (1275/262144) (by norm_num) hx19
  have hc19r : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-296316803/312500000) := cos_encl2 _ (3543/1024) (isub (-9512698719/10000000000) (-296316803/312500000) (imul_py (-1187184297/1250000000) (-9497362039/10000000000) pt282.1 hd19.1 (by norm_num)) (imul_nx (-15224343/10000000000) (15224343/10000000000) pt282.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3083942337/10000000000) := sin_encl2 _ (3543/1024) (iadd (-794091459/2500000000) (-3083942337/10000000000) (imul_py (-3130172599/10000000000) (-1565067787/5000000000) pt282.2 hd19.1 (by norm_num)) (imul_nx (-46193237/10000000000) (46193237/10000000000) pt282.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-296316803/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3083942337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2036837793/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-501768293/2500000000) := imul_px (-2036837793/10000000000) (-501768293/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-136023271/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-163193631/2500000000) := imul_px (-136023271/2000000000) (-163193631/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-44810529/250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-9778427/80000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (124620933/400000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (735598379/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (864111/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1748567/8388608) := rpow_mid 20 (by norm_num) rp239 rp240 h1 h2
  have hx20r : (343008349589550557451/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171544617180573494281/4096000000000000000) := imul_nn (343008349589550557451/8192000000000000000) (171544617180573494281/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4374249/1048576) (4385047/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4277/1024) (5399/1048576) (by norm_num) hx20
  have hc20r : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2529746887/5000000000) := cos_encl2 _ (4277/1024) (isub (-2574058403/5000000000) (-2529746887/5000000000) (imul_py (-2551919559/5000000000) (-2551885731/5000000000) pt283.1 hd20.1 (by norm_num)) (imul_nx (-5534711/1250000000) (5534711/1250000000) pt283.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-428653677/500000000) := sin_encl2 _ (4277/1024) (iadd (-4312872861/5000000000) (-428653677/500000000) (imul_py (-8599466627/10000000000) (-1719870527/2000000000) pt283.2 hd20.1 (by norm_num)) (imul_nx (-5255819/2000000000) (5255819/2000000000) pt283.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2529746887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-428653677/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1073101421/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-521178749/5000000000) := imul_px (-1073101421/10000000000) (-521178749/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-71919891/400000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-441556403/2500000000) := imul_px (-71919891/400000000) (-441556403/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-2865522581/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2264660873/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (26350521/200000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1911766283/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3368647/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3408953/16777216) := rpow_mid 21 (by norm_num) rp242 rp243 h1 h2
  have hx21r : (348594774596786352019/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1089615552196298351/25600000000000000) := imul_nn (348594774596786352019/8192000000000000000) (1089615552196298351/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2544773/524288) (2550139/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (9951/2048) (2683/524288) (by norm_num) hx21
  have hc21r : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1510368887/10000000000) := cos_encl2 _ (9951/2048) (isub (8806861/62500000) (1510368887/10000000000) (imul_nn (729861883/5000000000) (1459742881/10000000000) pt284.1 hd21.1 (by norm_num)) (imul_nx (-25313003/5000000000) (25313003/5000000000) pt284.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885284191/10000000000) := sin_encl2 _ (9951/2048) (iadd (-2475088489/2500000000) (-9885284191/10000000000) (imul_py (-9892883843/10000000000) (-77287143/78125000) pt284.2 hd21.1 (by norm_num)) (imul_px (-7470113/10000000000) (7470113/10000000000) pt284.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1510368887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9885284191/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (141464261/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (153445499/5000000000) := imul_nn (141464261/5000000000) (153445499/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-251455913/1250000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-992418317/5000000000) := imul_px (-251455913/1250000000) (-992418317/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2582594059/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-15662159/80000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-347060627/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-73070351/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (821753/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3326947/16777216) := rpow_mid 22 (by norm_num) rp245 rp246 h1 h2
  have hx22r : (353921269866965851127/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177002364006708614019/4096000000000000000) := imul_nn (353921269866965851127/8192000000000000000) (177002364006708614019/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2885767/524288) (2891129/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11283/2048) (2681/524288) (by norm_num) hx22
  have hc22r : (142320259/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1796897003/2500000000) := cos_encl2 _ (11283/2048) (isub (142320259/200000000) (1796897003/2500000000) (imul_nn (7151753727/10000000000) (1430369447/2000000000) pt285.1 hd22.1 (by norm_num)) (imul_nx (-35740777/10000000000) (35740777/10000000000) pt285.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7025926543/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6952691761/10000000000) := sin_encl2 _ (11283/2048) (iadd (-7025926543/10000000000) (-6952691761/10000000000) (imul_py (-1747338711/2500000000) (-349463173/500000000) pt285.2 hd22.1 (by norm_num)) (imul_px (-36571699/10000000000) (36571699/10000000000) pt285.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (142320259/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1796897003/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7025926543/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6952691761/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (174272209/1250000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (712654721/5000000000) := imul_nn (174272209/1250000000) (712654721/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-348312933/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-170272449/1250000000) := imul_px (-348312933/2500000000) (-170272449/1250000000) hp22 hs22 (by norm_num)
  have hS22 : (-1188416387/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-532460433/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1043686493/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1435249943/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (401357/2097152) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1625215/8388608) := rpow_mid 23 (by norm_num) rp248 rp249 h1 h2
  have hx23r : (179505476114781829397/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179547805286802281361/4096000000000000000) := imul_nn (179505476114781829397/4096000000000000000) (179547805286802281361/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6423013/1048576) (6434331/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (3139/512) (5659/1048576) (by norm_num) hx23
  have hc23r : (395035009/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2473099311/2500000000) := cos_encl2 _ (3139/512) (isub (395035009/400000000) (2473099311/2500000000) (imul_nn (4942032131/5000000000) (9884208207/10000000000) pt286.1 hd23.1 (by norm_num)) (imul_nx (-8189037/10000000000) (8189037/10000000000) pt286.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1570718927/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-366002447/2500000000) := sin_encl2 _ (3139/512) (iadd (-1570718927/10000000000) (-366002447/2500000000) (imul_py (-1517375407/10000000000) (-379338327/2500000000) pt286.2 hd23.1 (by norm_num)) (imul_px (-333397/62500000) (333397/62500000) pt286.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (395035009/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2473099311/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1570718927/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-366002447/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1890064073/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (95828011/500000000) := imul_nn (1890064073/10000000000) (95828011/500000000) hp23 hc23 (by norm_num)
  have hi23 : (-12172489/400000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-14009251/500000000) := imul_px (-12172489/400000000) (-14009251/500000000) hp23 hs23 (by norm_num)
  have hS23 : (350823843/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1384099787/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2391685211/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1715434963/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (784899/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (794705/4194304) := rpow_mid 24 (by norm_num) rp251 rp252 h1 h2
  have hx24r : (363883985520901267499/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181984896487265796709/4096000000000000000) := imul_nn (363883985520901267499/8192000000000000000) (181984896487265796709/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (458363/1048576) (469381/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (453/1024) (5509/1048576) (by norm_num) hx24
  have hc24r : (4507362859/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9059832793/10000000000) := cos_encl2 _ (453/1024) (isub (4507362859/5000000000) (9059832793/10000000000) (imul_nn (2259304223/2500000000) (9037341619/10000000000) pt287.1 hd24.1 (by norm_num)) (imul_px (-11245587/5000000000) (11245587/5000000000) pt287.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (52917521/125000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4328421387/10000000000) := sin_encl2 _ (453/1024) (iadd (52917521/125000000) (4328421387/10000000000) (imul_nn (535110249/1250000000) (171237643/400000000) pt287.2 hd24.1 (by norm_num)) (imul_px (-5935039/1250000000) (5935039/1250000000) pt287.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4507362859/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9059832793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (52917521/125000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4328421387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (421741557/2500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (858294299/5000000000) := imul_nn (421741557/2500000000) (858294299/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (198053881/2500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (820116549/10000000000) := imul_nn (198053881/2500000000) (820116549/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (1194306957/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (620137677/2000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1599469687/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-447659207/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (768183/4194304) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (48619/262144) := rpow_mid 25 (by norm_num) rp254 rp255 h1 h2
  have hx25r : (46069757883934493093/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (184322486359479216037/4096000000000000000) := imul_nn (46069757883934493093/1024000000000000000) (184322486359479216037/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1056645/1048576) (1068155/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (2075/2048) (5755/1048576) (by norm_num) hx25
  have hc25r : (5244970743/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5338190799/10000000000) := cos_encl2 _ (2075/2048) (isub (5244970743/10000000000) (5338190799/10000000000) (imul_nn (5291540921/10000000000) (5291620621/10000000000) pt288.1 hd25.1 (by norm_num)) (imul_px (-23285089/5000000000) (23285089/5000000000) pt288.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8456037481/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1064281287/1250000000) := sin_encl2 _ (2075/2048) (iadd (8456037481/10000000000) (1064281287/1250000000) (imul_nn (8485079989/10000000000) (2121301947/2500000000) pt288.2 hd25.1 (by norm_num)) (imul_px (-7260627/2500000000) (7260627/2500000000) pt288.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (5244970743/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5338190799/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8456037481/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (1064281287/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (960611667/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (495028493/5000000000) := imul_nn (960611667/10000000000) (495028493/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (12099341/78125000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1579110471/10000000000) := imul_nn (12099341/78125000) (1579110471/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (3349225581/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4090745371/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-50754039/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (683792057/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (376229/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3048387/16777216) := rpow_mid 26 (by norm_num) rp257 rp258 h1 h2
  have hx26r : (373048795506813465963/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (186568382056775603203/4096000000000000000) := imul_nn (373048795506813465963/8192000000000000000) (186568382056775603203/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1630993/1048576) (1642735/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3197/2048) (5871/1048576) (by norm_num) hx26
  have hc26r : (41621073/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (38399427/2500000000) := cos_encl2 _ (3197/2048) (isub (41621073/10000000000) (38399427/2500000000) (imul_nn (780869/80000000) (24402539/2500000000) pt289.1 hd26.1 (by norm_num)) (imul_px (-1749611/312500000) (1749611/312500000) pt289.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9998820341/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500017531/2500000000) := sin_encl2 _ (3197/2048) (iadd (9998820341/10000000000) (2500017531/2500000000) (imul_nn (9999366863/10000000000) (4999761801/5000000000) pt289.2 hd26.1 (by norm_num)) (imul_px (-273261/5000000000) (273261/5000000000) pt289.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (41621073/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (38399427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9998820341/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (2500017531/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (7466819/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (27908401/10000000000) := imul_nn (7466819/10000000000) (27908401/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (1793788041/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (363398597/2000000000) := imul_nn (1793788041/10000000000) (363398597/2000000000) hp26 hs26 (by norm_num)
  have hS26 : (8391731/25000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (1029663443/2500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (871517001/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1250392521/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1475261/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (1494379/8388608) := rpow_mid 27 (by norm_num) rp260 rp261 h1 h2
  have hx27r : (47171253165065183077/1024000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (188729506458057428227/4096000000000000000) := imul_nn (47171253165065183077/1024000000000000000) (188729506458057428227/4096000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (17067/8192) (17157/8192) hx27r (by norm_num)
  have hd27 := dtrig _ (2139/1024) (45/8192) (by norm_num) hx27
  have hc27r : (-4999774001/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-490425269/1000000000) := cos_encl2 _ (2139/1024) (isub (-4999774001/10000000000) (-490425269/1000000000) (imul_py (-4952050703/10000000000) (-1237993997/2500000000) pt290.1 hd27.1 (by norm_num)) (imul_px (-23861649/5000000000) (23861649/5000000000) pt290.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8660427649/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (435748179/500000000) := sin_encl2 _ (2139/1024) (iadd (8660427649/10000000000) (435748179/500000000) (imul_nn (2171907519/2500000000) (8687761153/10000000000) pt290.2 hd27.1 (by norm_num)) (imul_nx (-27202427/10000000000) (27202427/10000000000) pt290.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-4999774001/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-490425269/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8660427649/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (435748179/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-178135807/2000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-172497099/2000000000) := imul_px (-178135807/2000000000) (-172497099/2000000000) hp27 hc27 (by norm_num)
  have hi27 : (23797883/156250000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1552517243/10000000000) := imul_nn (23797883/156250000) (1552517243/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (493202673/2000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3256168277/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (1633049257/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (810660457/2000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2894475/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1466201/8388608) := rpow_mid 28 (by norm_num) rp263 rp264 h1 h2
  have hx28r : (190767042105221183371/4096000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (23851503358276780419/512000000000000000) := imul_nn (190767042105221183371/4096000000000000000) (23851503358276780419/512000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (679387/262144) (682277/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (5319/2048) (1445/262144) (by norm_num) hx28
  have hc28r : (-1716560669/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2131393689/2500000000) := cos_encl2 _ (5319/2048) (isub (-1716560669/2000000000) (-2131393689/2500000000) (imul_py (-8554254031/10000000000) (-855412407/1000000000) pt291.1 hd28.1 (by norm_num)) (imul_px (-14274657/5000000000) (14274657/5000000000) pt291.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (5132028603/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1306603363/2500000000) := sin_encl2 _ (5319/2048) (iadd (5132028603/10000000000) (1306603363/2500000000) (imul_nn (1294795421/2500000000) (5179260371/10000000000) pt291.2 hd28.1 (by norm_num)) (imul_nx (-47153081/10000000000) (47153081/10000000000) pt291.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-1716560669/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2131393689/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (5132028603/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (1306603363/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-1500143391/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1470867573/10000000000) := imul_px (-1500143391/10000000000) (-1470867573/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (885398893/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (228374381/2500000000) := imul_nn (885398893/10000000000) (228374381/2500000000) hp28 hs28 (by norm_num)
  have hS28 : (482934987/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (55790647/312500000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (4151497407/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4966799809/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2841405/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (2879031/16777216) := rpow_mid 29 (by norm_num) rp293 rp294 h1 h2
  have hx29r : (48194000654689121309/1024000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (1542571688900536437/32768000000000000) := imul_nn (48194000654689121309/1024000000000000000) (1542571688900536437/32768000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (1615935/524288) (1621953/524288) hx29r (by norm_num)
  have hd29 := dtrig _ (1581/512) (3009/524288) (by norm_num) hx29
  have hc29r : (-9988664519/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2495584719/2500000000) := cos_encl2 _ (1581/512) (isub (-9988664519/10000000000) (-2495584719/2500000000) (imul_py (-4992791963/5000000000) (-9985419469/10000000000) pt292.1 hd29.1 (by norm_num)) (imul_px (-3080593/10000000000) (3080593/10000000000) pt292.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (239721989/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (148517897/2500000000) := sin_encl2 _ (1581/512) (iadd (239721989/5000000000) (148517897/2500000000) (imul_nn (268376681/5000000000) (134190551/2500000000) pt292.2 hd29.1 (by norm_num)) (imul_nx (-7163673/1250000000) (7163673/1250000000) pt292.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-9988664519/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-2495584719/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (239721989/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (148517897/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-1714090991/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-422654563/2500000000) := imul_px (-1714090991/10000000000) (-422654563/2500000000) hp29 hc29 (by norm_num)
  have hi29 : (2029977/250000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (25486209/2500000000) := imul_nn (2029977/250000000) (25486209/2500000000) hp29 hs29 (by norm_num)
  have hS29 : (-748221017/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (23670613/2500000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (4232696487/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (1013748929/2000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (-45122107/10000000000) (356574079/10000000000) hM hS29 (by norm_num)
  have e2 := imul_nn (59160097053/10000000000) (566897509/80000000) hT hI29 (by norm_num)
  have e3 := icmul (-49708638739/10000000000) (-12256982327/2500000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (9406336207/10000000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (5547708349/2500000000) := iadd (9406336207/10000000000) (5547708349/2500000000) (iadd (29557487473/5000000000) (4451172669/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2615074469/2500000000) (661840973/5000000000) hT hS29 (by norm_num)
  have f2 := imul_py (-120778681/500000000) (-125038153/625000000) hM hI29 (by norm_num)
  have f3 := icmul (58869333/250000000) (739100061/2500000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (-1427010959/1250000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (692241123/5000000000) := isub (-1427010959/1250000000) (692241123/5000000000) (isub (-2114921857/2500000000) (1869627783/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (67/128) ≤ σ ∧ σ ≤ (135/256) := ⟨h1, h2⟩
  have h2s : (3/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (799081283/10000000000) (12763617/156250000) hM hr29 (by norm_num)
  have u2 := imul_nn (141864219/1250000000) (712605853/5000000000) hT hi29 (by norm_num)
  have hY := iadd (386799007/2000000000) (1121041597/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-748855533/312500000) (-4725930157/2000000000) hT hr29 (by norm_num)
  have v2 := imul_py (-24291543/5000000000) (-9594813/2500000000) hM hi29 (by norm_num)
  have hYI := isub (-5981249451/2500000000) (-23581067699/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2513122559/10000000000) (-1237030029/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-391395984769/2000000000) (-489004855491/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (6551685333/10000000000) (3822717667/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (330688213603/10000000000) (41930520713/1250000000) hw hr29 (by norm_num)
  have g2 := imul_nn (26599541/5000000000) (38970633/5000000000) hwi hi29 (by norm_num)
  have hZ := iadd (66148282537/2000000000) (33552210697/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1310497183/10000000000) (-27690997/250000000) hwi hr29 (by norm_num)
  have g4 := imul_py (-997519987/500000000) (-1985337219/1250000000) hw hi29 (by norm_num)
  have hZI := isub (14572200569/10000000000) (942137993/500000000) g3 g4 (by norm_num)
  have hPR2 : (1154462621/1250000000) ≤ PRe2 29 σ t ∧ PRe2 29 σ t ≤ (4437595973/2000000000) := PRe2_encl 29 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (104080079/2500000000) ≤ PIm2 29 σ t ∧ PIm2 29 σ t ≤ (1340112701/1000000000) := PIm2_encl 29 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1154462621/1250000000)^2 ≤ PRe2 29 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (104080079/2500000000)^2 ≤ PIm2 29 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 29 σ t (67/128) (135/256) (57263/4096) (2879031/16777216) (1154462621/1250000000) (104080079/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (135/256) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (114499/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (114499/8192) := ⟨h3, h4⟩
  have hM : (-121/256) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11640555/16777216) := rpow_mid 2 (by norm_num) rp295 rp296 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39682329513517466083/4096000000000000000) := imul_nn (4959121503309465663/512000000000000000) (39682329513517466083/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1783941/524288) (1785211/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6971/2048) (635/524288) (by norm_num) hx2
  have hc2r : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9655032621/10000000000) := cos_encl2 _ (6971/2048) (isub (-37739527/39062500) (-9655032621/10000000000) (imul_py (-9658179309/10000000000) (-150908941/156250000) pt184.1 hd2.1 (by norm_num)) (imul_nx (-3139603/10000000000) (3139603/10000000000) pt184.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-322564281/1250000000) := sin_encl2 _ (6971/2048) (iadd (-2603911477/10000000000) (-322564281/1250000000) (imul_py (-1296106907/5000000000) (-2592211911/10000000000) pt184.2 hd2.1 (by norm_num)) (imul_nx (-11697663/10000000000) (11697663/10000000000) pt184.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9655032621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-322564281/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6703323971/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1670211521/2500000000) := imul_px (-6703323971/10000000000) (-1670211521/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-451668721/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-892799599/5000000000) := imul_px (-451668721/2500000000) (-892799599/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3296676029/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (829788479/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-451668721/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-892799599/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9399681/16777216) := rpow_mid 3 (by norm_num) rp297 rp298 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125790008440311716501/8192000000000000000) := imul_nn (7860021619269325001/512000000000000000) (125790008440311716501/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (182779/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (1427/512) (123/65536) (by norm_num) hx3
  have hc3r : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4685864301/5000000000) := cos_encl2 _ (1427/512) (isub (-9384774301/10000000000) (-4685864301/5000000000) (imul_py (-9378259711/10000000000) (-1172280399/1250000000) pt187.1 hd3.1 (by norm_num)) (imul_px (-651459/1000000000) (651459/1000000000) pt187.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3488659579/10000000000) := sin_encl2 _ (1427/512) (iadd (863362661/2500000000) (3488659579/10000000000) (imul_nn (1735526027/5000000000) (3471058169/10000000000) pt187.2 hd3.1 (by norm_num)) (imul_nx (-1760141/1000000000) (1760141/1000000000) pt187.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4685864301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3488659579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5257957261/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1045632143/2000000000) := imul_px (-5257957261/10000000000) (-1045632143/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (240819967/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (488643157/2500000000) := imul_nn (240819967/1250000000) (488643157/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-122580077/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1909006799/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (29971213/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (16897343/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8076579/16777216) := rpow_mid 4 (by norm_num) rp299 rp300 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7936465902698409461/409600000000000000) := imul_nn (9918243006625585011/512000000000000000) (7936465902698409461/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (547367/1048576) (552409/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (537/1024) (2521/1048576) (by norm_num) hx4
  have hc4r : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4334106381/5000000000) := cos_encl2 _ (537/1024) (isub (8644111671/10000000000) (4334106381/5000000000) (imul_nn (8656149707/10000000000) (4328087363/5000000000) pt190.1 hd4.1 (by norm_num)) (imul_px (-3009509/2500000000) (3009509/2500000000) pt190.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2513935109/5000000000) := sin_encl2 _ (537/1024) (iadd (4986233169/10000000000) (2513935109/5000000000) (imul_nn (5007044457/10000000000) (500705893/1000000000) pt190.2 hd4.1 (by norm_num)) (imul_px (-2601411/1250000000) (2601411/1250000000) pt190.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4334106381/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2513935109/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2069406769/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4172891687/10000000000) := imul_nn (2069406769/5000000000) (4172891687/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (477483173/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (30255311/125000000) := imul_nn (477483173/2000000000) (30255311/125000000) hp4 hs4 (by norm_num)
  have hS4 : (1088766153/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (282985611/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2507300717/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (258939831/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7179969/16777216) := rpow_mid 5 (by norm_num) rp301 rp302 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18427903153589392001/819200000000000000) := imul_nn (23029447089006186603/1024000000000000000) (18427903153589392001/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816511/1048576) (3822529/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1865/512) (3009/1048576) (by norm_num) hx5
  have hc5r : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8757278207/10000000000) := cos_encl2 _ (1865/512) (isub (-1098109899/1250000000) (-8757278207/10000000000) (imul_py (-8771096757/10000000000) (-4385530321/5000000000) pt193.1 hd5.1 (by norm_num)) (imul_nx (-2756487/2000000000) (2756487/2000000000) pt193.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1194428003/2500000000) := sin_encl2 _ (1865/512) (iadd (-193122839/400000000) (-1194428003/2500000000) (imul_py (-2401450691/5000000000) (-960576321/2000000000) pt193.2 hd5.1 (by norm_num)) (imul_nx (-25169593/10000000000) (25169593/10000000000) pt193.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8757278207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1194428003/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1879786261/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3724270001/10000000000) := imul_px (-1879786261/5000000000) (-3724270001/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2066218849/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-81274063/400000000) := imul_px (-2066218849/10000000000) (-81274063/400000000) hp5 hs5 (by norm_num)
  have hS5 : (-197755027/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1460385113/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (110270467/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (111509347/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6521791/16777216) := rpow_mid 6 (by norm_num) rp303 rp304 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41030933493448994711/1638400000000000000) := imul_nn (25638286245170874389/1024000000000000000) (41030933493448994711/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3247443/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12679/2048) (1619/524288) (by norm_num) hx6
  have hc6r : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4980154527/5000000000) := cos_encl2 _ (12679/2048) (isub (9954571231/10000000000) (4980154527/5000000000) (imul_nn (2489354101/2500000000) (9957463881/10000000000) pt196.1 hd6.1 (by norm_num)) (imul_nx (-2845173/10000000000) (2845173/10000000000) pt196.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-178122353/2000000000) := sin_encl2 _ (12679/2048) (iadd (-190422681/2000000000) (-178122353/2000000000) (imul_py (-460682391/5000000000) (-230340097/2500000000) pt196.2 hd6.1 (by norm_num)) (imul_px (-30748623/10000000000) (30748623/10000000000) pt196.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4980154527/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-178122353/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3842638713/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (483982667/1250000000) := imul_nn (3842638713/10000000000) (483982667/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-185057063/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-21486983/625000000) := imul_px (-185057063/5000000000) (-21486983/625000000) hp6 hs6 (by norm_num)
  have hS6 : (2260598497/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2411476223/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (35483871/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (213755007/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (93947/262144) := rpow_mid 7 (by norm_num) rp305 rp306 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55701191539196575449/2048000000000000000) := imul_nn (27844028322819109111/1024000000000000000) (55701191539196575449/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (539673/262144) (541415/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4223/2048) (871/262144) (by norm_num) hx7
  have hc7r : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4687655791/10000000000) := cos_encl2 _ (4223/2048) (isub (-4746276583/10000000000) (-4687655791/10000000000) (imul_py (-2358489603/5000000000) (-294809573/625000000) pt199.1 hd7.1 (by norm_num)) (imul_px (-29297377/10000000000) (29297377/10000000000) pt199.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2208318691/2500000000) := sin_encl2 _ (4223/2048) (iadd (8801880807/10000000000) (2208318691/2500000000) (imul_nn (8817553449/10000000000) (4408801061/5000000000) pt199.2 hd7.1 (by norm_num)) (imul_nx (-7836321/5000000000) (7836321/5000000000) pt199.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4687655791/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2208318691/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-53155237/312500000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-833618173/5000000000) := imul_px (-53155237/312500000) (-833618173/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3130523283/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3165663393/10000000000) := imul_nn (3130523283/10000000000) (3165663393/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (559630913/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (744239877/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (128059641/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4224273/12500000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2801891/8388608) := rpow_mid 8 (by norm_num) rp307 rp308 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238093977080901560773/8192000000000000000) := imul_nn (29754729019883394409/1024000000000000000) (238093977080901560773/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2061415/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8045/2048) (1895/524288) (by norm_num) hx8
  have hc8r : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1407343317/2000000000) := cos_encl2 _ (8045/2048) (isub (-221498167/312500000) (-1407343317/2000000000) (imul_py (-7062352031/10000000000) (-3531152949/5000000000) pt202.1 hd8.1 (by norm_num)) (imul_nx (-25589313/10000000000) (25589313/10000000000) pt202.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-705420027/1000000000) := sin_encl2 _ (8045/2048) (iadd (-7105299211/10000000000) (-705420027/1000000000) (imul_py (-110621451/156250000) (-7079726617/10000000000) pt202.2 hd8.1 (by norm_num)) (imul_nx (-25526347/10000000000) (25526347/10000000000) pt202.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1407343317/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-705420027/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-295931683/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2331327679/10000000000) := imul_px (-295931683/1250000000) (-2331327679/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-237325119/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1168560091/5000000000) := imul_px (-237325119/1000000000) (-1168560091/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1807822551/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-793543901/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (165647967/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (521149109/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1316577/4194304) := rpow_mid 9 (by norm_num) rp309 rp310 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251580016880521872389/8192000000000000000) := imul_nn (7860021619272644689/256000000000000000) (251580016880521872389/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (182533/32768) (182779/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (1427/256) (123/32768) (by norm_num) hx9
  have hc9r : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1522957849/2000000000) := cos_encl2 _ (1427/256) (isub (3782929679/5000000000) (1522957849/2000000000) (imul_nn (1897574391/2500000000) (7590351039/10000000000) pt205.1 hd9.1 (by norm_num)) (imul_nx (-12219103/5000000000) (12219103/5000000000) pt205.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6481959513/10000000000) := sin_encl2 _ (1427/256) (iadd (-6538988609/10000000000) (-6481959513/10000000000) (imul_py (-1302099399/2000000000) (-6510451127/10000000000) pt205.2 hd9.1 (by norm_num)) (imul_px (-14245807/5000000000) (14245807/5000000000) pt205.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1522957849/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6481959513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (29432469/125000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (478051013/2000000000) := imul_nn (29432469/125000000) (478051013/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-20525651/100000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2017273263/10000000000) := imul_px (-20525651/100000000) (-2017273263/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (546774969/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (803167263/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-244865053/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-194995009/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2490843/8388608) := rpow_mid 10 (by norm_num) rp311 rp312 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131821845281413703031/4096000000000000000) := imul_nn (3294769009563841099/102400000000000000) (131821845281413703031/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (796099/1048576) (804413/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1563/2048) (4157/1048576) (by norm_num) hx10
  have hc10r : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1450758813/2000000000) := cos_encl2 _ (1563/2048) (isub (1799732763/2500000000) (1450758813/2000000000) (imul_nn (1806583541/2500000000) (7226390953/10000000000) pt208.1 hd10.1 (by norm_num)) (imul_px (-3425389/1250000000) (3425389/1250000000) pt208.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3470451907/5000000000) := sin_encl2 _ (1563/2048) (iadd (860444067/1250000000) (3470451907/5000000000) (imul_nn (1382440203/2000000000) (1382451067/2000000000) pt208.2 hd10.1 (by norm_num)) (imul_px (-28648479/10000000000) (28648479/10000000000) pt208.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1450758813/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3470451907/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (105922387/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (430776171/2000000000) := imul_nn (105922387/500000000) (430776171/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1012820251/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (412194769/2000000000) := imul_nn (1012820251/5000000000) (412194769/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (2665222709/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1478524059/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (801315237/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2714997/25000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4737489/16777216) := rpow_mid 11 (by norm_num) rp313 rp314 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274556610840242814237/8192000000000000000) := imul_nn (17155741729229241553/512000000000000000) (274556610840242814237/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2192717/1048576) (2201267/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4291/2048) (4275/1048576) (by norm_num) hx11
  have hc11r : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485882553/5000000000) := cos_encl2 _ (4291/2048) (isub (-157574633/312500000) (-2485882553/5000000000) (imul_py (-312943593/625000000) (-2503527937/5000000000) pt211.1 hd11.1 (by norm_num)) (imul_px (-2205673/625000000) (2205673/625000000) pt211.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8676566147/10000000000) := sin_encl2 _ (4291/2048) (iadd (2158916689/2500000000) (8676566147/10000000000) (imul_nn (8656080481/10000000000) (4328076211/5000000000) pt211.2 hd11.1 (by norm_num)) (imul_nx (-816549/400000000) (816549/400000000) pt211.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2485882553/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8676566147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-711925593/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-695409319/5000000000) := imul_px (-711925593/5000000000) (-695409319/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (301971383/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2450057071/10000000000) := imul_nn (301971383/1250000000) (2450057071/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1241371523/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (39155737/250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3217086301/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3536055871/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2262511/8388608) := rpow_mid 12 (by norm_num) rp315 rp316 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284519326494178459607/8192000000000000000) := imul_nn (35556529251803084467/1024000000000000000) (284519326494178459607/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3467895/1048576) (3476873/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3391/1024) (4489/1048576) (by norm_num) hx12
  have hc12r : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4924317289/5000000000) := cos_encl2 _ (3391/1024) (isub (-4931602299/5000000000) (-4924317289/5000000000) (imul_py (-9855964747/10000000000) (-9855874429/10000000000) pt214.1 hd12.1 (by norm_num)) (imul_nx (-7239851/10000000000) (7239851/10000000000) pt214.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-824465993/5000000000) := sin_encl2 _ (3391/1024) (iadd (-1733335123/10000000000) (-824465993/5000000000) (imul_py (-211392663/1250000000) (-338225161/2000000000) pt214.2 hd12.1 (by norm_num)) (imul_nx (-42193819/10000000000) (42193819/10000000000) pt214.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4924317289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-824465993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2660227883/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2630635811/10000000000) := imul_px (-2660227883/10000000000) (-2630635811/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-467501853/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-220220351/5000000000) := imul_px (-467501853/10000000000) (-220220351/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-35471409/250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1064406331/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (42962257/156250000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3095615169/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4337995/16777216) := rpow_mid 13 (by norm_num) rp317 rp318 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29368413648009077257/819200000000000000) := imul_nn (36701860355903711091/1024000000000000000) (29368413648009077257/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2320357/524288) (2325019/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9073/2048) (2331/524288) (by norm_num) hx13
  have hc13r : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2742090733/10000000000) := cos_encl2 _ (9073/2048) (isub (-2827521283/10000000000) (-2742090733/10000000000) (imul_py (-2784819771/10000000000) (-556958449/2000000000) pt217.1 hd13.1 (by norm_num)) (imul_nx (-5337689/1250000000) (5337689/1250000000) pt217.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-959193823/1000000000) := sin_encl2 _ (9073/2048) (iadd (-4808397971/5000000000) (-959193823/1000000000) (imul_py (-192088291/200000000) (-4802159811/5000000000) pt217.2 hd13.1 (by norm_num)) (imul_nx (-773837/625000000) (773837/625000000) pt217.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2742090733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-959193823/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-365548527/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-701938731/10000000000) := imul_px (-365548527/5000000000) (-701938731/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2486563487/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2455408523/10000000000) := imul_px (-2486563487/10000000000) (-2455408523/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1074976707/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-883172531/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (263020961/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (320103323/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4171735/16777216) := rpow_mid 14 (by norm_num) rp319 rp320 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37771178147964973481/1024000000000000000) := imul_nn (472028391618141311/12800000000000000) (37771178147964973481/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5736081/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5597/1024) (4753/1048576) (by norm_num) hx14
  have hc14r : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (343725699/500000000) := cos_encl2 _ (5597/1024) (isub (6808323931/10000000000) (343725699/500000000) (imul_nn (6841383813/10000000000) (3420727049/5000000000) pt220.1 hd14.1 (by norm_num)) (imul_nx (-16529941/5000000000) (16529941/5000000000) pt220.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3631185201/5000000000) := sin_encl2 _ (5597/1024) (iadd (-7324467411/10000000000) (-3631185201/5000000000) (imul_py (-7293456371/10000000000) (-3646690721/5000000000) pt220.2 hd14.1 (by norm_num)) (imul_px (-193819/62500000) (193819/62500000) pt220.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (343725699/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3631185201/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (335111559/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1709380781/10000000000) := imul_nn (335111559/2000000000) (1709380781/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-910631927/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-223412573/1250000000) := imul_px (-910631927/5000000000) (-223412573/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-474395619/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-56964281/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1558242893/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-573546969/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4022683/16777216) := rpow_mid 15 (by norm_num) rp321 rp322 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211207187406657441/32000000000000000) := imul_nn (38749490327558086739/1024000000000000000) (1211207187406657441/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (74369/524288) (79231/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (75/512) (2431/524288) (by norm_num) hx15
  have hc15r : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9899671221/10000000000) := cos_encl2 _ (75/512) (isub (9886029129/10000000000) (9899671221/10000000000) (imul_nn (9892797001/10000000000) (9892903349/10000000000) pt223.1 hd15.1 (by norm_num)) (imul_px (-26437/39062500) (26437/39062500) pt223.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1505481743/10000000000) := sin_encl2 _ (75/512) (iadd (1413723923/10000000000) (1505481743/10000000000) (imul_nn (1459594987/10000000000) (1459610679/10000000000) pt223.2 hd15.1 (by norm_num)) (imul_px (-5733883/1250000000) (5733883/1250000000) pt223.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9899671221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1505481743/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1172716801/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1186825011/5000000000) := imul_nn (1172716801/5000000000) (1186825011/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (335402167/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (45121281/1250000000) := imul_nn (335402167/10000000000) (45121281/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (1871037983/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2316685741/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-611420363/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-78612369/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3888079/16777216) := rpow_mid 16 (by norm_num) rp323 rp324 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79364659026958790331/2048000000000000000) := imul_nn (19836486013257795089/512000000000000000) (79364659026958790331/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1104817/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (537/512) (5041/1048576) (by norm_num) hx16
  have hc16r : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5027545247/10000000000) := cos_encl2 _ (537/512) (isub (4944141487/10000000000) (5027545247/10000000000) (imul_nn (2492907279/5000000000) (311617011/625000000) pt226.1 hd16.1 (by norm_num)) (imul_px (-41673071/10000000000) (41673071/10000000000) pt226.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4346182417/5000000000) := sin_encl2 _ (537/512) (iadd (345773031/400000000) (4346182417/5000000000) (imul_nn (4334147609/5000000000) (8668395391/10000000000) pt226.2 hd16.1 (by norm_num)) (imul_px (-23969443/10000000000) (23969443/10000000000) pt226.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5027545247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4346182417/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1133448629/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1165121383/10000000000) := imul_nn (1133448629/10000000000) (1165121383/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (247714877/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (251804301/1250000000) := imul_nn (247714877/1250000000) (251804301/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (751121653/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (870451781/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (75887829/1000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (614155359/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3765743/16777216) := rpow_mid 17 (by norm_num) rp325 rp326 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324400094681195152389/8192000000000000000) := imul_nn (10135112435021736071/256000000000000000) (324400094681195152389/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (247879/131072) (249145/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3883/2048) (633/131072) (by norm_num) hx17
  have hc17r : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3149180801/10000000000) := cos_encl2 _ (3883/2048) (isub (-648148743/2000000000) (-3149180801/10000000000) (imul_py (-399372611/1250000000) (-798735907/2500000000) pt229.1 hd17.1 (by norm_num)) (imul_px (-45762827/10000000000) (45762827/10000000000) pt229.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1898259813/2000000000) := sin_encl2 _ (3883/2048) (iadd (4730164417/5000000000) (1898259813/2000000000) (imul_nn (9475758697/10000000000) (4737934601/5000000000) pt229.2 hd17.1 (by norm_num)) (imul_nx (-15429863/10000000000) (15429863/10000000000) pt229.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3149180801/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1898259813/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-727403639/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-87383879/1250000000) := imul_px (-727403639/10000000000) (-87383879/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (1050025747/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2130376877/10000000000) := imul_nn (1050025747/5000000000) (2130376877/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2277082973/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (695684023/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (357366223/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (671737519/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3653929/16777216) := rpow_mid 18 (by norm_num) rp327 rp328 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16547233795372773647/409600000000000000) := imul_nn (5169791185465345027/128000000000000000) (16547233795372773647/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2820541/1048576) (2830915/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5519/2048) (5187/1048576) (by norm_num) hx18
  have hc18r : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8996997411/10000000000) := cos_encl2 _ (5519/2048) (isub (-9039852601/10000000000) (-8996997411/10000000000) (imul_py (-9018480177/10000000000) (-1803673967/2000000000) pt232.1 hd18.1 (by norm_num)) (imul_px (-2671553/1250000000) (2671553/1250000000) pt232.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4365145941/10000000000) := sin_encl2 _ (5519/2048) (iadd (267241843/625000000) (4365145941/10000000000) (imul_nn (4320481283/10000000000) (2160267073/5000000000) pt232.2 hd18.1 (by norm_num)) (imul_nx (-8922359/2000000000) (8922359/2000000000) pt232.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8996997411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4365145941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-393759961/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1937464531/10000000000) := imul_px (-393759961/2000000000) (-1937464531/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (36831601/400000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (14854533/156250000) := imul_nn (36831601/400000000) (14854533/156250000) hp18 hs18 (by norm_num)
  have hS18 : (9633849/312500000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (845271561/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3779719809/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4309377707/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3551219/16777216) := rpow_mid 19 (by norm_num) rp329 rp330 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42141914834460100583/1024000000000000000) := imul_nn (42131977352879125191/1024000000000000000) (42141914834460100583/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1806319/524288) (1811473/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3533/1024) (2577/524288) (by norm_num) hx19
  have hc19r : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2378136271/2500000000) := cos_encl2 _ (3533/1024) (isub (-9542518043/10000000000) (-2378136271/2500000000) (imul_py (-952758911/1000000000) (-9527474017/10000000000) pt235.1 hd19.1 (by norm_num)) (imul_nx (-14928933/10000000000) (14928933/10000000000) pt235.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990408989/10000000000) := sin_encl2 _ (3533/1024) (iadd (-1542053203/5000000000) (-2990408989/10000000000) (imul_py (-3037276043/10000000000) (-379654919/1250000000) pt235.2 hd19.1 (by norm_num)) (imul_nx (-46830363/10000000000) (46830363/10000000000) pt235.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2378136271/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2990408989/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-403971331/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-995241681/5000000000) := imul_px (-403971331/2000000000) (-995241681/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-652810173/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-78217229/1250000000) := imul_px (-652810173/10000000000) (-78217229/1250000000) hp19 hs19 (by norm_num)
  have hS19 : (-1711573487/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1145211801/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (781727409/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (29469119/80000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (427029/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3456449/16777216) := rpow_mid 20 (by norm_num) rp331 rp332 h1 h2
  have hx20r : (42865933102270578141/1024000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343008349589761006613/8192000000000000000) := imul_nn (42865933102270578141/1024000000000000000) (343008349589761006613/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2182061/524288) (2187347/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4267/1024) (2643/524288) (by norm_num) hx20
  have hc20r : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-643051253/1250000000) := cos_encl2 _ (4267/1024) (isub (-5230671223/10000000000) (-643051253/1250000000) (imul_py (-2593786791/5000000000) (-1037501533/2000000000) pt238.1 hd20.1 (by norm_num)) (imul_nx (-43097641/10000000000) (43097641/10000000000) pt238.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8522955363/10000000000) := sin_encl2 _ (4267/1024) (iadd (-8575366383/10000000000) (-8522955363/10000000000) (imul_py (-8549215189/10000000000) (-8549106557/10000000000) pt238.2 hd20.1 (by norm_num)) (imul_nx (-13075597/5000000000) (13075597/5000000000) pt238.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-643051253/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8522955363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-33675783/312500000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1047521719/10000000000) := imul_px (-33675783/312500000) (-1047521719/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-88335027/500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-433868063/2500000000) := imul_px (-88335027/500000000) (-433868063/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-2789198543/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-27409169/125000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (170026137/1250000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1948167623/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1664411/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (842163/4194304) := rpow_mid 21 (by norm_num) rp333 rp334 h1 h2
  have hx21r : (43564071561370980629/1024000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2178717341231230723/51200000000000000) := imul_nn (43564071561370980629/1024000000000000000) (2178717341231230723/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5079221/1048576) (5090123/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9931/2048) (5451/1048576) (by norm_num) hx21
  have hc21r : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (176820527/1250000000) := cos_encl2 _ (9931/2048) (isub (1311546599/10000000000) (176820527/1250000000) (imul_nn (681523099/5000000000) (1363064617/10000000000) pt241.1 hd21.1 (by norm_num)) (imul_nx (-51499599/10000000000) (51499599/10000000000) pt241.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2474861867/2500000000) := sin_encl2 _ (9931/2048) (iadd (-1982750611/2000000000) (-2474861867/2500000000) (imul_py (-1238333399/1250000000) (-9906533331/10000000000) pt241.2 hd21.1 (by norm_num)) (imul_px (-7085863/10000000000) (7085863/10000000000) pt241.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (176820527/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2474861867/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (130114113/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (142013269/5000000000) := imul_nn (130114113/5000000000) (142013269/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1990555767/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1964181573/10000000000) := imul_px (-1990555767/10000000000) (-1964181573/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2528970317/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-954353491/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-630346671/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-320279/200000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1623781/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3287017/16777216) := rpow_mid 22 (by norm_num) rp335 rp336 h1 h2
  have hx22r : (44229726465090650257/1024000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353921269867176529287/8192000000000000000) := imul_nn (44229726465090650257/1024000000000000000) (353921269867176529287/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5760741/1048576) (5771547/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5631/1024) (5403/1048576) (by norm_num) hx22
  have hc22r : (70433203/100000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7116194359/10000000000) := cos_encl2 _ (5631/1024) (isub (70433203/100000000) (7116194359/10000000000) (imul_nn (55310237/78125000) (7079804323/10000000000) pt244.1 hd22.1 (by norm_num)) (imul_nx (-9097509/2500000000) (9097509/2500000000) pt244.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7098800619/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3512873307/5000000000) := sin_encl2 _ (5631/1024) (iadd (-7098800619/10000000000) (-3512873307/5000000000) (imul_py (-3531160247/5000000000) (-7062226739/10000000000) pt244.2 hd22.1 (by norm_num)) (imul_px (-291841/80000000) (291841/80000000) pt244.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (70433203/100000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7116194359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7098800619/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3512873307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (340843489/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (174276917/1250000000) := imul_nn (340843489/2500000000) (174276917/1250000000) hp22 hc22 (by norm_num)
  have hi22 : (-1390807529/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-679986111/5000000000) := imul_px (-1390807529/10000000000) (-679986111/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1165596361/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-257245823/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-10105771/50000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-343996543/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1585885/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3210861/16777216) := rpow_mid 23 (by norm_num) rp337 rp338 h1 h2
  have hx23r : (22432893367858349827/512000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359010952229774451453/8192000000000000000) := imul_nn (22432893367858349827/512000000000000000) (359010952229774451453/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6411789/1048576) (6423027/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (6267/1024) (5619/1048576) (by norm_num) hx23
  have hc23r : (4929248489/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9876037953/10000000000) := cos_encl2 _ (6267/1024) (isub (4929248489/5000000000) (9876037953/10000000000) (imul_nn (2466799157/2500000000) (9867338303/10000000000) pt247.1 hd23.1 (by norm_num)) (imul_nx (-173993/200000000) (173993/200000000) pt247.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-838169951/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1570564457/10000000000) := sin_encl2 _ (6267/1024) (iadd (-838169951/5000000000) (-1570564457/10000000000) (imul_py (-324692767/2000000000) (-405860131/2500000000) pt247.2 hd23.1 (by norm_num)) (imul_px (-52876067/10000000000) (52876067/10000000000) pt247.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4929248489/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9876037953/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-838169951/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1570564457/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (93188539/500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1890098161/10000000000) := imul_nn (93188539/500000000) (1890098161/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-80205417/2500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-296918703/10000000000) := imul_px (-80205417/2500000000) (-296918703/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (698174419/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (275121303/2000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-585493967/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-13383239/80000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3100861/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3139601/16777216) := rpow_mid 24 (by norm_num) rp339 rp340 h1 h2
  have hx24r : (45474772258435237309/1024000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (363883985521112174657/8192000000000000000) := imul_nn (45474772258435237309/1024000000000000000) (363883985521112174657/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (111845/262144) (114715/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (885/2048) (1435/262144) (by norm_num) hx24
  have hc24r : (9057700297/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (227592197/250000000) := cos_encl2 _ (885/2048) (isub (9057700297/10000000000) (227592197/250000000) (imul_nn (454031303/500000000) (9080762117/10000000000) pt250.1 hd24.1 (by norm_num)) (imul_px (-22925763/10000000000) (22925763/10000000000) pt250.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4138277927/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4237758507/10000000000) := sin_encl2 _ (885/2048) (iadd (4138277927/10000000000) (4237758507/10000000000) (imul_nn (2093993421/5000000000) (523506199/1250000000) pt250.2 hd24.1 (by norm_num)) (imul_px (-9941783/2000000000) (9941783/2000000000) pt250.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9057700297/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (227592197/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4138277927/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4237758507/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (418523991/2500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1703616833/10000000000) := imul_nn (418523991/2500000000) (1703616833/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (76486019/1000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (793032101/10000000000) := imul_nn (76486019/1000000000) (793032101/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2372270383/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (769805837/2500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-788557839/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-439936387/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1517169/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3072737/16777216) := rpow_mid 25 (by norm_num) rp341 rp342 h1 h2
  have hx25r : (5757361772253195763/128000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368558063071686966401/8192000000000000000) := imul_nn (5757361772253195763/128000000000000000) (368558063071686966401/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1045521/1048576) (1056751/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (2053/2048) (5615/1048576) (by norm_num) hx25
  have hc25r : (1067451161/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5427593527/10000000000) := cos_encl2 _ (2053/2048) (isub (1067451161/2000000000) (5427593527/10000000000) (imul_nn (33639913/62500000) (1345615813/2500000000) pt253.1 hd25.1 (by norm_num)) (imul_px (-1805211/400000000) (1805211/400000000) pt253.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1679786489/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1057087273/1250000000) := sin_encl2 _ (2053/2048) (iadd (1679786489/2000000000) (1057087273/1250000000) (imul_nn (8427754897/10000000000) (2106968933/2500000000) pt253.2 hd25.1 (by norm_num)) (imul_px (-7205613/2500000000) (7205613/2500000000) pt253.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1067451161/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5427593527/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1679786489/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (1057087273/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (965299493/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (248515121/2500000000) := imul_nn (965299493/10000000000) (248515121/2500000000) hp25 hc25 (by norm_num)
  have hi25 : (303807257/2000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1548839177/10000000000) := imul_nn (303807257/2000000000) (1548839177/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (834392469/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (509160479/1250000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-58079393/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (668966403/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (371471/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3009837/16777216) := rpow_mid 26 (by norm_num) rp343 rp344 h1 h2
  have hx26r : (46620103362535863933/1024000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373048795507024602119/8192000000000000000) := imul_nn (46620103362535863933/1024000000000000000) (373048795507024602119/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1619725/1048576) (1631475/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3175/2048) (5875/1048576) (by norm_num) hx26
  have hc26r : (148999407/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (130517903/5000000000) := cos_encl2 _ (3175/2048) (isub (148999407/10000000000) (130517903/5000000000) (imul_nn (205015997/10000000000) (12813701/625000000) pt256.1 hd26.1 (by norm_num)) (imul_px (-5601659/1000000000) (5601659/1000000000) pt256.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9996592519/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4999523413/5000000000) := sin_encl2 _ (3175/2048) (iadd (9996592519/10000000000) (4999523413/5000000000) (imul_nn (9997741209/10000000000) (1249737267/1250000000) pt256.2 hd26.1 (by norm_num)) (imul_px (-114869/1000000000) (114869/1000000000) pt256.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (148999407/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (130517903/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9996592519/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (4999523413/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (659811/250000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (46829893/10000000000) := imul_nn (659811/250000000) (46829893/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (442677047/2500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1793831653/10000000000) := imul_nn (442677047/2500000000) (1793831653/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (840990579/2500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (164804549/400000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (342525759/2000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (307849757/1250000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2912779/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (2950527/16777216) := rpow_mid 27 (by norm_num) rp345 rp346 h1 h2
  have hx27r : (5895016214455302707/128000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (377370025320732715271/8192000000000000000) := imul_nn (5895016214455302707/128000000000000000) (377370025320732715271/8192000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (1086593/524288) (1092479/524288) hx27r (by norm_num)
  have hd27 := dtrig _ (133/64) (2943/524288) (by norm_num) hx27
  have hc27r : (-1226876063/2500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-961860329/2000000000) := cos_encl2 _ (133/64) (isub (-1226876063/2500000000) (-961860329/2000000000) (imul_py (-4858441221/10000000000) (-1214591169/2500000000) pt259.1 hd27.1 (by norm_num)) (imul_px (-49063031/10000000000) (49063031/10000000000) pt259.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8713045007/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (273991461/312500000) := sin_encl2 _ (133/64) (iadd (8713045007/10000000000) (273991461/312500000) (imul_nn (8740317027/10000000000) (2185113683/2500000000) pt259.2 hd27.1 (by norm_num)) (imul_nx (-1363601/500000000) (1363601/500000000) pt259.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-1226876063/2500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-961860329/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8713045007/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (273991461/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-431529397/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-834967663/10000000000) := imul_px (-431529397/5000000000) (-834967663/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (756358341/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1541937263/10000000000) := imul_nn (756358341/5000000000) (1541937263/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (1250451761/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (1642573031/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3225345477/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4004735319/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have e1 := imul_py (-1552744819/10000000000) (-46891941/400000000) hM hS27 (by norm_num)
  have e2 := imul_nn (45069793389/10000000000) (2798695003/500000000) hT hI27 (by norm_num)
  have e3 := icmul (-11651293719/5000000000) (-22544126901/10000000000) (((27:ℕ)):ℝ) (by positivity) hr27 (by norm_num)
  have hPR : (5053615283/2500000000) ≤ PRe 27 σ t ∧ PRe 27 σ t ≤ (16128737317/5000000000) := iadd (5053615283/2500000000) (16128737317/5000000000) (iadd (4351704857/1000000000) (10960320307/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6989341503/2000000000) (22958126157/5000000000) hT hS27 (by norm_num)
  have f2 := imul_py (-1892863179/10000000000) (-377970173/2500000000) hM hI27 (by norm_num)
  have f3 := icmul (20421675207/5000000000) (41632306101/10000000000) (((27:ℕ)):ℝ) (by positivity) hi27 (by norm_num)
  have hPI : (-2586858947/5000000000) ≤ PIm 27 σ t ∧ PIm 27 σ t ≤ (6965765079/10000000000) := isub (-2586858947/5000000000) (6965765079/10000000000) (isub (36458588207/10000000000) (47809115493/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (135/256) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (7/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (97847773/2500000000) (203965067/5000000000) hM hr27 (by norm_num)
  have u2 := imul_nn (21138147463/10000000000) (10775773601/5000000000) hT hi27 (by norm_num)
  have hY := iadd (4305907711/2000000000) (2744934667/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6031455619/5000000000) (-11667531533/10000000000) hT hr27 (by norm_num)
  have v2 := imul_py (-145761257/2000000000) (-88635743/1250000000) hM hi27 (by norm_num)
  have hYI := isub (-5676912647/5000000000) (-85458791/78125000) v1 v2 (by norm_num)
  have hm := imul_py (-2510986329/10000000000) (-617980957/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-489014087059/2500000000) (-1955096063613/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1910457611/2500000000) (1747116089/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (163244199117/10000000000) (168819163291/10000000000) hw hr27 (by norm_num)
  have g2 := imul_nn (1155992439/10000000000) (1346971701/10000000000) hwi hi27 (by norm_num)
  have hZ := iadd (41100047889/2500000000) (10635383437/625000000) g1 g2 (by norm_num)
  have g3 := imul_px (-753931953/10000000000) (-63806813/1000000000) hwi hr27 (by norm_num)
  have g4 := imul_py (-75402904297/2500000000) (-295750643033/10000000000) hw hi27 (by norm_num)
  have hZI := isub (7374917777/250000000) (150486774529/5000000000) g3 g4 (by norm_num)
  have hPR2 : (4871065231/5000000000) ≤ PRe2 27 σ t ∧ PRe2 27 σ t ≤ (11008954739/5000000000) := PRe2_encl 27 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (603064203/5000000000) ≤ PIm2 27 σ t ∧ PIm2 27 σ t ≤ (13571608433/10000000000) := PIm2_encl 27 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4871065231/5000000000)^2 ≤ PRe2 27 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (603064203/5000000000)^2 ≤ PIm2 27 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 27 σ t (135/256) (17/32) (114499/8192) (2950527/16777216) (4871065231/5000000000) (603064203/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp27.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (135/256) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (114499/8192) ≤ t) (h4 : t ≤ (57263/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114499/8192) ≤ t ∧ t ≤ (57263/4096) := ⟨h3, h4⟩
  have hM : (-121/256) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11640555/16777216) := rpow_mid 2 (by norm_num) rp295 rp296 h1 h2
  have hx2r : (39682329513413271993/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19845843500227518671/2048000000000000000) := imul_nn (39682329513413271993/4096000000000000000) (19845843500227518671/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1785139/524288) (1786573/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (109/32) (717/524288) (by norm_num) hx2
  have hc2r : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9648235589/10000000000) := cos_encl2 _ (109/32) (isub (-603462447/625000000) (-9648235589/10000000000) (imul_py (-2412955471/2500000000) (-9651812857/10000000000) pt265.1 hd2.1 (by norm_num)) (imul_nx (-894317/2500000000) (894317/2500000000) pt265.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2602583623/10000000000) := sin_encl2 _ (109/32) (iadd (-2628985137/10000000000) (-2602583623/10000000000) (imul_py (-653946401/2500000000) (-653945789/2500000000) pt265.2 hd2.1 (by norm_num)) (imul_nx (-13199533/10000000000) (13199533/10000000000) pt265.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9648235589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2602583623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6699216657/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1335228569/2000000000) := imul_px (-6699216657/10000000000) (-1335228569/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-182407177/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-28138597/156250000) := imul_px (-182407177/1000000000) (-28138597/156250000) hp2 hs2 (by norm_num)
  have hS2 : (3300783343/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (664771431/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-182407177/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-28138597/156250000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9399681/16777216) := rpow_mid 3 (by norm_num) rp297 rp298 h1 h2
  have hx3r : (62895004220051606911/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62909835486052889737/4096000000000000000) := imul_nn (62895004220051606911/4096000000000000000) (62909835486052889737/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1462017/524288) (1464063/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5715/2048) (1023/524288) (by norm_num) hx3
  have hc3r : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1172917599/1250000000) := cos_encl2 _ (5715/2048) (isub (-9396779081/10000000000) (-1172917599/1250000000) (imul_py (-75120551/80000000) (-4695025499/5000000000) pt266.1 hd3.1 (by norm_num)) (imul_px (-3355103/5000000000) (3355103/5000000000) pt266.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1728652713/5000000000) := sin_encl2 _ (5715/2048) (iadd (171032737/500000000) (1728652713/5000000000) (imul_nn (3438976809/10000000000) (3438983357/10000000000) pt266.2 hd3.1 (by norm_num)) (imul_nx (-18322069/10000000000) (18322069/10000000000) pt266.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1172917599/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1728652713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1052936623/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5234638751/10000000000) := imul_px (-1052936623/2000000000) (-5234638751/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (381652809/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (387401201/2000000000) := imul_nn (381652809/2000000000) (387401201/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-490974943/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-477695399/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3367691/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (136135797/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8076579/16777216) := rpow_mid 4 (by norm_num) rp299 rp300 h1 h2
  have hx4r : (79364659026879786021/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3969168700042961257/204800000000000000) := imul_nn (79364659026879786021/4096000000000000000) (3969168700042961257/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (138009/262144) (139239/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (1083/2048) (615/262144) (by norm_num) hx4
  have hc4r : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (432296171/500000000) := cos_encl2 _ (1083/2048) (isub (862222789/1000000000) (432296171/500000000) (imul_nn (4317031887/5000000000) (539630471/625000000) pt267.1 hd4.1 (by norm_num)) (imul_px (-2958971/2500000000) (2958971/2500000000) pt267.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1013061239/2000000000) := sin_encl2 _ (1083/2048) (iadd (10049561/20000000) (1013061239/2000000000) (imul_nn (1009007281/2000000000) (504505029/1000000000) pt267.2 hd4.1 (by norm_num)) (imul_px (-4051181/2000000000) (4051181/2000000000) pt267.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (432296171/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1013061239/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4128335551/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4162161561/10000000000) := imul_nn (4128335551/10000000000) (4162161561/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (9397939/39062500) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (121922331/500000000) := imul_nn (9397939/39062500) (121922331/500000000) hp4 hs4 (by norm_num)
  have hS4 : (2164435779/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (450275993/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2490064659/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2574582417/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7179969/16777216) := rpow_mid 5 (by norm_num) rp301 rp302 h1 h2
  have hx5r : (184279031535685188333/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9216124317976483237/409600000000000000) := imul_nn (184279031535685188333/8192000000000000000) (9216124317976483237/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3822213/1048576) (3828091/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7471/2048) (2939/1048576) (by norm_num) hx5
  have hc5r : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2182886381/2500000000) := cos_encl2 _ (7471/2048) (isub (-4379383593/5000000000) (-2182886381/2500000000) (imul_py (-8745173531/10000000000) (-8745139179/10000000000) pt268.1 hd5.1 (by norm_num)) (imul_nx (-2718731/2000000000) (2718731/2000000000) pt268.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-150794119/312500000) := sin_encl2 _ (7471/2048) (iadd (-243722683/500000000) (-150794119/312500000) (imul_py (-242497113/500000000) (-606240401/1250000000) pt268.2 hd5.1 (by norm_num)) (imul_nx (-122557/50000000) (122557/50000000) pt268.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2182886381/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-150794119/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3748397641/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-46416581/125000000) := imul_px (-3748397641/10000000000) (-46416581/125000000) hp5 hc5 (by norm_num)
  have hi5 : (-52151719/250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2052137207/10000000000) := imul_px (-52151719/250000000) (-2052137207/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-791980931/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-292389303/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (403995899/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (52244521/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6521791/16777216) := rpow_mid 6 (by norm_num) rp303 rp304 h1 h2
  have hx6r : (205154667467036127379/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20520304497291415507/819200000000000000) := imul_nn (205154667467036127379/8192000000000000000) (20520304497291415507/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6494603/1048576) (6500981/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12691/2048) (3189/1048576) (by norm_num) hx6
  have hc6r : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9965316171/10000000000) := cos_encl2 _ (12691/2048) (isub (4980010419/5000000000) (9965316171/10000000000) (imul_nn (9962645467/10000000000) (4981345771/5000000000) pt269.1 hd6.1 (by norm_num)) (imul_nx (-2624629/10000000000) (2624629/10000000000) pt269.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832701583/10000000000) := sin_encl2 _ (12691/2048) (iadd (-446651997/5000000000) (-832701583/10000000000) (imul_py (-172600957/2000000000) (-107875099/1250000000) pt269.2 hd6.1 (by norm_num)) (imul_px (-30299209/10000000000) (30299209/10000000000) pt269.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9965316171/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-832701583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3844742357/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (968451937/2500000000) := imul_nn (3844742357/10000000000) (968451937/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-347253201/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-40179673/1250000000) := imul_px (-347253201/10000000000) (-40179673/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (452156099/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2411861233/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (28371349/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (100503913/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (93947/262144) := rpow_mid 7 (by norm_num) rp305 rp306 h1 h2
  have hx7r : (222804766156577341121/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27857163216351352413/1024000000000000000) := imul_nn (222804766156577341121/8192000000000000000) (27857163216351352413/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2165417/1048576) (2172247/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1059/512) (3415/1048576) (by norm_num) hx7
  have hc7r : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4744210539/10000000000) := cos_encl2 _ (1059/512) (isub (-4801473963/10000000000) (-4744210539/10000000000) (imul_py (-1193213727/2500000000) (-2386414797/5000000000) pt270.1 hd7.1 (by norm_num)) (imul_px (-5723811/2000000000) (5723811/2000000000) pt270.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4401513571/5000000000) := sin_encl2 _ (1059/512) (iadd (8771892089/10000000000) (4401513571/5000000000) (imul_nn (8787436313/10000000000) (4393741459/5000000000) pt270.2 hd7.1 (by norm_num)) (imul_nx (-485757/312500000) (485757/312500000) pt270.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4744210539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4401513571/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-860374593/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-337470181/2000000000) := imul_px (-860374593/5000000000) (-337470181/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (3119857337/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3154823269/10000000000) := imul_nn (3119857337/10000000000) (3154823269/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (540031309/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (90563791/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (635320007/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (671166219/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2801891/8388608) := rpow_mid 8 (by norm_num) rp307 rp308 h1 h2
  have hx8r : (238093977080692485599/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119075061001263470201/4096000000000000000) := imul_nn (238093977080692485599/8192000000000000000) (119075061001263470201/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1030609/262144) (1032495/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8059/2048) (943/262144) (by norm_num) hx8
  have hc8r : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6988104277/10000000000) := cos_encl2 _ (8059/2048) (isub (-7039431363/10000000000) (-6988104277/10000000000) (imul_py (-7013790511/10000000000) (-7013745129/10000000000) pt271.1 hd8.1 (by norm_num)) (imul_nx (-6410213/2500000000) (6410213/2500000000) pt271.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3551304161/5000000000) := sin_encl2 _ (8059/2048) (iadd (-1788278823/2500000000) (-3551304161/5000000000) (imul_py (-7127884867/10000000000) (-7127838747/10000000000) pt271.2 hd8.1 (by norm_num)) (imul_nx (-1009217/400000000) (1009217/400000000) pt271.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6988104277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3551304161/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-94050023/400000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2315221983/10000000000) := imul_px (-94050023/400000000) (-2315221983/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-597305577/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1176579103/5000000000) := imul_px (-597305577/2500000000) (-1176579103/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-905609633/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-318142331/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (787377727/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1002672889/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1316577/4194304) := rpow_mid 9 (by norm_num) rp309 rp310 h1 h2
  have hx9r : (62895004220078170679/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125819670972054987193/4096000000000000000) := imul_nn (62895004220078170679/2048000000000000000) (125819670972054987193/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5848649/1048576) (5856695/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11431/2048) (4023/1048576) (by norm_num) hx9
  have hc9r : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (30650383/40000000) := cos_encl2 _ (11431/2048) (isub (7613010693/10000000000) (30650383/40000000) (imul_nn (3818887557/5000000000) (7637831329/10000000000) pt272.1 hd9.1 (by norm_num)) (imul_nx (-24764421/10000000000) (24764421/10000000000) pt272.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3212689211/5000000000) := sin_encl2 _ (11431/2048) (iadd (-6484033023/10000000000) (-3212689211/5000000000) (imul_py (-1613682369/2500000000) (-6454681969/10000000000) pt272.2 hd9.1 (by norm_num)) (imul_px (-29303547/10000000000) (29303547/10000000000) pt272.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (30650383/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3212689211/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (592317913/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (601315339/2500000000) := imul_nn (592317913/2500000000) (601315339/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-1017657369/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-124979029/625000000) := imul_px (-1017657369/5000000000) (-124979029/625000000) hp9 hs9 (by norm_num)
  have hS9 : (279026193/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (814549701/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1247937011/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-39879663/400000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2490843/8388608) := rpow_mid 10 (by norm_num) rp311 rp312 h1 h2
  have hx10r : (26364369056261810189/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65926465090084567347/2048000000000000000) := imul_nn (26364369056261810189/819200000000000000) (65926465090084567347/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (402201/524288) (406247/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1579/2048) (2023/524288) (by norm_num) hx10
  have hc10r : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7199057397/10000000000) := cos_encl2 _ (1579/2048) (isub (1786306791/2500000000) (7199057397/10000000000) (imul_nn (56032153/78125000) (7172168977/10000000000) pt273.1 hd10.1 (by norm_num)) (imul_px (-1344421/500000000) (1344421/500000000) pt273.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1399234857/2000000000) := sin_encl2 _ (1579/2048) (iadd (1735193457/2500000000) (1399234857/2000000000) (imul_nn (3484224059/5000000000) (1393699999/2000000000) pt273.2 hd10.1 (by norm_num)) (imul_px (-2767429/1000000000) (2767429/1000000000) pt273.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7199057397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1399234857/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (6570763/31250000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (66800869/312500000) := imul_nn (6570763/31250000) (66800869/312500000) hp10 hc10 (by norm_num)
  have hi10 : (2042479157/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (519346349/2500000000) := imul_nn (2042479157/10000000000) (519346349/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (1330348273/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2952177509/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (397271073/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1080393821/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4737489/16777216) := rpow_mid 11 (by norm_num) rp313 rp314 h1 h2
  have hx11r : (137278305420016697783/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137310677006304197169/4096000000000000000) := imul_nn (137278305420016697783/4096000000000000000) (137310677006304197169/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1100407/524288) (1104777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4307/2048) (2185/524288) (by norm_num) hx11
  have hc11r : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1007723047/2000000000) := cos_encl2 _ (4307/2048) (isub (-5110481069/10000000000) (-1007723047/2000000000) (imul_py (-5074570187/10000000000) (-5074526117/10000000000) pt274.1 hd11.1 (by norm_num)) (imul_px (-17955441/5000000000) (17955441/5000000000) pt274.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2159479817/2500000000) := sin_encl2 _ (4307/2048) (iadd (2148886829/2500000000) (2159479817/2500000000) (imul_nn (2154173969/2500000000) (2154192677/2500000000) pt274.2 hd11.1 (by norm_num)) (imul_nx (-264357/125000000) (264357/125000000) pt274.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1007723047/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2159479817/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-721539493/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1409519523/10000000000) := imul_px (-721539493/5000000000) (-1409519523/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1202273957/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1219572053/5000000000) := imul_nn (1202273957/5000000000) (1219572053/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (30440439/250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (771328993/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (159954503/500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3519537927/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2262511/8388608) := rpow_mid 12 (by norm_num) rp315 rp316 h1 h2
  have hx12r : (284519326493968926437/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142293209486861379859/4096000000000000000) := imul_nn (284519326493968926437/8192000000000000000) (142293209486861379859/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1738035/524288) (1742541/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3399/1024) (2253/524288) (by norm_num) hx12
  have hc12r : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2458690813/2500000000) := cos_encl2 _ (3399/1024) (isub (-9850049993/10000000000) (-2458690813/2500000000) (imul_py (-4921226031/5000000000) (-9842361183/10000000000) pt275.1 hd12.1 (by norm_num)) (imul_nx (-7597931/10000000000) (7597931/10000000000) pt275.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-13482631/78125000) := sin_encl2 _ (3399/1024) (iadd (-1810384177/10000000000) (-13482631/78125000) (imul_py (-442022159/2500000000) (-1768072309/10000000000) pt275.2 hd12.1 (by norm_num)) (imul_nx (-42295541/10000000000) (42295541/10000000000) pt275.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2458690813/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-13482631/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-664169981/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2565362/9765625) := imul_px (-664169981/2500000000) (-2565362/9765625) hp12 hc12 (by norm_num)
  have hi12 : (-488282933/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-92193291/2000000000) := imul_px (-488282933/10000000000) (-92193291/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-359765591/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-542136351/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2710807127/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (191160717/625000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4337995/16777216) := rpow_mid 13 (by norm_num) rp317 rp318 h1 h2
  have hx13r : (293684136479881124901/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14687669505637112909/409600000000000000) := imul_nn (293684136479881124901/8192000000000000000) (14687669505637112909/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4649579/1048576) (4658581/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4545/1024) (4501/1048576) (by norm_num) hx13
  have hc13r : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16647819/62500000) := cos_encl2 _ (4545/1024) (isub (-1373162621/5000000000) (-16647819/62500000) (imul_py (-1352500301/5000000000) (-8453049/31250000) pt276.1 hd13.1 (by norm_num)) (imul_nx (-258279/62500000) (258279/62500000) pt276.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9615499703/10000000000) := sin_encl2 _ (4545/1024) (iadd (-9638810763/10000000000) (-9615499703/10000000000) (imul_py (-481359979/500000000) (-4813555443/5000000000) pt276.2 hd13.1 (by norm_num)) (imul_nx (-11611183/10000000000) (11611183/10000000000) pt276.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-16647819/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9615499703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-177525657/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-340929607/5000000000) := imul_px (-177525657/2500000000) (-340929607/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1246127871/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1230719973/5000000000) := imul_px (-1246127871/5000000000) (-1230719973/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-33580703/156250000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-441532979/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (43710277/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (298565763/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4171735/16777216) := rpow_mid 14 (by norm_num) rp319 rp320 h1 h2
  have hx14r : (3777117814793875321/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18890042483226213997/512000000000000000) := imul_nn (3777117814793875321/102400000000000000) (18890042483226213997/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1433809/262144) (1436207/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11211/2048) (1199/262144) (by norm_num) hx14
  have hc14r : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6934857173/10000000000) := cos_encl2 _ (11211/2048) (isub (3434294409/5000000000) (6934857173/10000000000) (imul_nn (6901686899/10000000000) (1725439773/2500000000) pt277.1 hd14.1 (by norm_num)) (imul_nx (-33098081/10000000000) (33098081/10000000000) pt277.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1801193307/2500000000) := sin_encl2 _ (11211/2048) (iadd (-3633991879/5000000000) (-1801193307/2500000000) (imul_py (-361820817/500000000) (-3618170323/5000000000) pt277.2 hd14.1 (by norm_num)) (imul_px (-15783709/5000000000) (15783709/5000000000) pt277.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6934857173/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1801193307/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1690389243/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (431096351/2500000000) := imul_nn (1690389243/10000000000) (431096351/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-1807218923/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-221640709/1250000000) := imul_px (-1807218923/10000000000) (-221640709/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-458775749/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-2609157/625000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-794333769/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-587997073/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4022683/16777216) := rpow_mid 15 (by norm_num) rp321 rp322 h1 h2
  have hx15r : (310069039975894428229/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605746401038152517/16000000000000000) := imul_nn (310069039975894428229/8192000000000000000) (605746401038152517/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (9903/65536) (10513/65536) hx15r (by norm_num)
  have hd15 := dtrig _ (319/2048) (305/65536) (by norm_num) hx15
  have hc15r : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4943078133/5000000000) := cos_encl2 _ (319/2048) (isub (2467902437/2500000000) (4943078133/5000000000) (imul_nn (4939414757/5000000000) (19757873/20000000) pt278.1 hd15.1 (by norm_num)) (imul_px (-3609883/5000000000) (3609883/5000000000) pt278.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (15973023/100000000) := sin_encl2 _ (319/2048) (iadd (752666863/5000000000) (15973023/100000000) (imul_nn (387827403/2500000000) (775663207/5000000000) pt278.2 hd15.1 (by norm_num)) (imul_px (-22987943/5000000000) (22987943/5000000000) pt278.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4943078133/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (15973023/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2342012643/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1185204767/5000000000) := imul_nn (2342012643/10000000000) (1185204767/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (44642043/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (382986117/10000000000) := imul_nn (44642043/1250000000) (382986117/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (941618447/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1164331511/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-615765597/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-793008029/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3888079/16777216) := rpow_mid 16 (by norm_num) rp323 rp324 h1 h2
  have hx16r : (158729318053812585079/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39691687000416957447/1024000000000000000) := imul_nn (158729318053812585079/4096000000000000000) (39691687000416957447/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (138009/131072) (139239/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1083/1024) (615/131072) (by norm_num) hx16
  have hc16r : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950370339/10000000000) := cos_encl2 _ (1083/1024) (isub (4868562649/10000000000) (4950370339/10000000000) (imul_nn (306839967/625000000) (1227373379/2500000000) pt279.1 hd16.1 (by norm_num)) (imul_px (-40876823/10000000000) (40876823/10000000000) pt279.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (873491689/1000000000) := sin_encl2 _ (1083/1024) (iadd (434437477/500000000) (873491689/1000000000) (imul_nn (1742357053/2000000000) (1742376233/2000000000) pt279.2 hd16.1 (by norm_num)) (imul_px (-921429/400000000) (921429/400000000) pt279.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4950370339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (873491689/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1116122117/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (573618143/5000000000) := imul_nn (1116122117/10000000000) (573618143/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (995951601/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2024295743/10000000000) := imul_nn (995951601/5000000000) (2024295743/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2999359011/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (868974827/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (95046501/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (615643857/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3765743/16777216) := rpow_mid 17 (by norm_num) rp325 rp326 h1 h2
  have hx17r : (81100023670246261681/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162238295720742347193/4096000000000000000) := imul_nn (81100023670246261681/2048000000000000000) (162238295720742347193/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1992823/1048576) (2002825/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1951/1024) (5001/1048576) (by norm_num) hx17
  have hc17r : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6475331/20000000) := cos_encl2 _ (1951/1024) (isub (-3327803223/10000000000) (-6475331/20000000) (imul_py (-328275303/1000000000) (-3282715693/10000000000) pt280.1 hd17.1 (by norm_num)) (imul_px (-45050193/10000000000) (45050193/10000000000) pt280.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9461477421/10000000000) := sin_encl2 _ (1951/1024) (iadd (2357514239/2500000000) (9461477421/10000000000) (imul_nn (9445713473/10000000000) (1180727613/1250000000) pt280.2 hd17.1 (by norm_num)) (imul_nx (-15656517/10000000000) (15656517/10000000000) pt280.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-6475331/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9461477421/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-93368081/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-22459791/312500000) := imul_px (-93368081/1250000000) (-22459791/312500000) hp17 hc17 (by norm_num)
  have hi17 : (209333159/1000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2123683237/10000000000) := imul_nn (209333159/1000000000) (2123683237/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2252414363/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (689296499/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1426851799/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3354970951/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3653929/16777216) := rpow_mid 18 (by norm_num) rp327 rp328 h1 h2
  have hx18r : (41368084488405656597/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8275567898622967339/204800000000000000) := imul_nn (41368084488405656597/1024000000000000000) (8275567898622967339/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (707595/262144) (710133/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (2769/1024) (1269/262144) (by norm_num) hx18
  have hc18r : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9037559299/10000000000) := cos_encl2 _ (2769/1024) (isub (-2269670931/2500000000) (-9037559299/10000000000) (imul_py (-9058174579/10000000000) (-2264517111/2500000000) pt281.1 hd18.1 (by norm_num)) (imul_px (-4101829/2000000000) (4101829/2000000000) pt281.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2140265573/5000000000) := sin_encl2 _ (2769/1024) (iadd (52409787/125000000) (2140265573/5000000000) (imul_nn (529579029/1250000000) (2118340937/5000000000) pt281.2 hd18.1 (by norm_num)) (imul_nx (-5481159/1250000000) (5481159/1250000000) pt281.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9037559299/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2140265573/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1977256879/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1946199359/10000000000) := imul_px (-1977256879/10000000000) (-1946199359/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (9028977/100000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (932261759/10000000000) := imul_nn (9028977/100000000) (932261759/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (68789371/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (810986637/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1878300649/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (428723271/1000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3551219/16777216) := rpow_mid 19 (by norm_num) rp329 rp330 h1 h2
  have hx19r : (337135318675470470001/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21075926158007395171/512000000000000000) := imul_nn (337135318675470470001/8192000000000000000) (21075926158007395171/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (905733/262144) (908283/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3543/1024) (1275/262144) (by norm_num) hx19
  have hc19r : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-296316803/312500000) := cos_encl2 _ (3543/1024) (isub (-9512698719/10000000000) (-296316803/312500000) (imul_py (-1187184297/1250000000) (-9497362039/10000000000) pt282.1 hd19.1 (by norm_num)) (imul_nx (-15224343/10000000000) (15224343/10000000000) pt282.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3083942337/10000000000) := sin_encl2 _ (3543/1024) (iadd (-794091459/2500000000) (-3083942337/10000000000) (imul_py (-3130172599/10000000000) (-1565067787/5000000000) pt282.2 hd19.1 (by norm_num)) (imul_nx (-46193237/10000000000) (46193237/10000000000) pt282.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-296316803/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3083942337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-251693103/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1984120669/10000000000) := imul_px (-251693103/1250000000) (-1984120669/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-84042331/1250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-8066369/125000000) := imul_px (-84042331/1250000000) (-8066369/125000000) hp19 hs19 (by norm_num)
  have hS19 : (-86919367/500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-73320877/625000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (61685253/200000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (364192319/1000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (427029/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3456449/16777216) := rpow_mid 20 (by norm_num) rp331 rp332 h1 h2
  have hx20r : (343008349589550557451/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171544617180573494281/4096000000000000000) := imul_nn (343008349589550557451/8192000000000000000) (171544617180573494281/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4374249/1048576) (4385047/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4277/1024) (5399/1048576) (by norm_num) hx20
  have hc20r : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2529746887/5000000000) := cos_encl2 _ (4277/1024) (isub (-2574058403/5000000000) (-2529746887/5000000000) (imul_py (-2551919559/5000000000) (-2551885731/5000000000) pt283.1 hd20.1 (by norm_num)) (imul_nx (-5534711/1250000000) (5534711/1250000000) pt283.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-428653677/500000000) := sin_encl2 _ (4277/1024) (iadd (-4312872861/5000000000) (-428653677/500000000) (imul_py (-8599466627/10000000000) (-1719870527/2000000000) pt283.2 hd20.1 (by norm_num)) (imul_nx (-5255819/2000000000) (5255819/2000000000) pt283.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2529746887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-428653677/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-26515429/250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-128778849/1250000000) := imul_px (-26515429/250000000) (-128778849/1250000000) hp20 hc20 (by norm_num)
  have hi20 : (-55533741/312500000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1745677481/10000000000) := imul_px (-55533741/312500000) (-1745677481/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-5598009/20000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-275420603/1250000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (653591469/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1896245709/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1664411/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (842163/4194304) := rpow_mid 21 (by norm_num) rp333 rp334 h1 h2
  have hx21r : (348594774596786352019/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1089615552196298351/25600000000000000) := imul_nn (348594774596786352019/8192000000000000000) (1089615552196298351/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2544773/524288) (2550139/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (9951/2048) (2683/524288) (by norm_num) hx21
  have hc21r : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1510368887/10000000000) := cos_encl2 _ (9951/2048) (isub (8806861/62500000) (1510368887/10000000000) (imul_nn (729861883/5000000000) (1459742881/10000000000) pt284.1 hd21.1 (by norm_num)) (imul_nx (-25313003/5000000000) (25313003/5000000000) pt284.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885284191/10000000000) := sin_encl2 _ (9951/2048) (iadd (-2475088489/2500000000) (-9885284191/10000000000) (imul_py (-9892883843/10000000000) (-77287143/78125000) pt284.2 hd21.1 (by norm_num)) (imul_px (-7470113/10000000000) (7470113/10000000000) pt284.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1510368887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9885284191/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (27958367/1000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (3032629/100000000) := imul_nn (27958367/1000000000) (3032629/100000000) hp21 hc21 (by norm_num)
  have hi21 : (-993932699/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1961371391/10000000000) := imul_px (-993932699/5000000000) (-1961371391/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-251942083/1000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-475025481/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-34034123/500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-32562841/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1623781/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3287017/16777216) := rpow_mid 22 (by norm_num) rp335 rp336 h1 h2
  have hx22r : (353921269866965851127/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177002364006708614019/4096000000000000000) := imul_nn (353921269866965851127/8192000000000000000) (177002364006708614019/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2885767/524288) (2891129/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11283/2048) (2681/524288) (by norm_num) hx22
  have hc22r : (142320259/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1796897003/2500000000) := cos_encl2 _ (11283/2048) (isub (142320259/200000000) (1796897003/2500000000) (imul_nn (7151753727/10000000000) (1430369447/2000000000) pt285.1 hd22.1 (by norm_num)) (imul_nx (-35740777/10000000000) (35740777/10000000000) pt285.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7025926543/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6952691761/10000000000) := sin_encl2 _ (11283/2048) (iadd (-7025926543/10000000000) (-6952691761/10000000000) (imul_py (-1747338711/2500000000) (-349463173/500000000) pt285.2 hd22.1 (by norm_num)) (imul_px (-36571699/10000000000) (36571699/10000000000) pt285.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (142320259/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1796897003/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7025926543/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6952691761/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (21522579/156250000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (704101443/5000000000) := imul_nn (21522579/156250000) (704101443/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-344132483/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-134583101/1000000000) := imul_px (-344132483/2500000000) (-134583101/1000000000) hp22 hs22 (by norm_num)
  have hS22 : (-570987887/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-245949519/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-257151549/1250000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-352739173/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1585885/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3210861/16777216) := rpow_mid 23 (by norm_num) rp337 rp338 h1 h2
  have hx23r : (179505476114781829397/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179547805286802281361/4096000000000000000) := imul_nn (179505476114781829397/4096000000000000000) (179547805286802281361/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6423013/1048576) (6434331/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (3139/512) (5659/1048576) (by norm_num) hx23
  have hc23r : (395035009/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2473099311/2500000000) := cos_encl2 _ (3139/512) (isub (395035009/400000000) (2473099311/2500000000) (imul_nn (4942032131/5000000000) (9884208207/10000000000) pt286.1 hd23.1 (by norm_num)) (imul_nx (-8189037/10000000000) (8189037/10000000000) pt286.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1570718927/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-366002447/2500000000) := sin_encl2 _ (3139/512) (iadd (-1570718927/10000000000) (-366002447/2500000000) (imul_py (-1517375407/10000000000) (-379338327/2500000000) pt286.2 hd23.1 (by norm_num)) (imul_px (-333397/62500000) (333397/62500000) pt286.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (395035009/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2473099311/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1570718927/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-366002447/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (116691011/625000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (946614519/5000000000) := imul_nn (116691011/625000000) (946614519/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-30060769/1000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-138387153/5000000000) := imul_px (-30060769/1000000000) (-138387153/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (362540201/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (140133/1000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1178910041/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-843865499/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3100861/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3139601/16777216) := rpow_mid 24 (by norm_num) rp339 rp340 h1 h2
  have hx24r : (363883985520901267499/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181984896487265796709/4096000000000000000) := imul_nn (363883985520901267499/8192000000000000000) (181984896487265796709/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (458363/1048576) (469381/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (453/1024) (5509/1048576) (by norm_num) hx24
  have hc24r : (4507362859/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9059832793/10000000000) := cos_encl2 _ (453/1024) (isub (4507362859/5000000000) (9059832793/10000000000) (imul_nn (2259304223/2500000000) (9037341619/10000000000) pt287.1 hd24.1 (by norm_num)) (imul_px (-11245587/5000000000) (11245587/5000000000) pt287.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (52917521/125000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4328421387/10000000000) := sin_encl2 _ (453/1024) (iadd (52917521/125000000) (4328421387/10000000000) (imul_nn (535110249/1250000000) (171237643/400000000) pt287.2 hd24.1 (by norm_num)) (imul_px (-5935039/1250000000) (5935039/1250000000) pt287.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4507362859/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9059832793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (52917521/125000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4328421387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1666153157/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1695410019/10000000000) := imul_nn (1666153157/10000000000) (1695410019/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (391220753/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (809998281/10000000000) := imul_nn (391220753/5000000000) (809998281/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2391233559/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3096740019/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-98461161/625000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-877732717/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1517169/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3072737/16777216) := rpow_mid 25 (by norm_num) rp341 rp342 h1 h2
  have hx25r : (46069757883934493093/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (184322486359479216037/4096000000000000000) := imul_nn (46069757883934493093/1024000000000000000) (184322486359479216037/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1056645/1048576) (1068155/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (2075/2048) (5755/1048576) (by norm_num) hx25
  have hc25r : (5244970743/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5338190799/10000000000) := cos_encl2 _ (2075/2048) (isub (5244970743/10000000000) (5338190799/10000000000) (imul_nn (5291540921/10000000000) (5291620621/10000000000) pt288.1 hd25.1 (by norm_num)) (imul_px (-23285089/5000000000) (23285089/5000000000) pt288.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8456037481/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1064281287/1250000000) := sin_encl2 _ (2075/2048) (iadd (8456037481/10000000000) (1064281287/1250000000) (imul_nn (8485079989/10000000000) (2121301947/2500000000) pt288.2 hd25.1 (by norm_num)) (imul_px (-7260627/2500000000) (7260627/2500000000) pt288.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (5244970743/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5338190799/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8456037481/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (1064281287/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (474304379/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (244421607/2500000000) := imul_nn (474304379/5000000000) (244421607/2500000000) hp25 hc25 (by norm_num)
  have hi25 : (764682169/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1559379811/10000000000) := imul_nn (764682169/5000000000) (1559379811/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (3339842317/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4074426447/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-23007119/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (340823547/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (371471/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3009837/16777216) := rpow_mid 26 (by norm_num) rp343 rp344 h1 h2
  have hx26r : (373048795506813465963/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (186568382056775603203/4096000000000000000) := imul_nn (373048795506813465963/8192000000000000000) (186568382056775603203/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1630993/1048576) (1642735/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3197/2048) (5871/1048576) (by norm_num) hx26
  have hc26r : (41621073/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (38399427/2500000000) := cos_encl2 _ (3197/2048) (isub (41621073/10000000000) (38399427/2500000000) (imul_nn (780869/80000000) (24402539/2500000000) pt289.1 hd26.1 (by norm_num)) (imul_px (-1749611/312500000) (1749611/312500000) pt289.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9998820341/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500017531/2500000000) := sin_encl2 _ (3197/2048) (iadd (9998820341/10000000000) (2500017531/2500000000) (imul_nn (9999366863/10000000000) (4999761801/5000000000) pt289.2 hd26.1 (by norm_num)) (imul_px (-273261/5000000000) (273261/5000000000) pt289.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (41621073/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (38399427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9998820341/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (2500017531/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (7372389/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (2755547/1000000000) := imul_nn (7372389/10000000000) (2755547/1000000000) hp26 hc26 (by norm_num)
  have hi26 : (354220561/2000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1794015233/10000000000) := imul_nn (354220561/2000000000) (1794015233/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (1673607353/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4101981917/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1725088567/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2475662327/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2912779/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (2950527/16777216) := rpow_mid 27 (by norm_num) rp345 rp346 h1 h2
  have hx27r : (47171253165065183077/1024000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (188729506458057428227/4096000000000000000) := imul_nn (47171253165065183077/1024000000000000000) (188729506458057428227/4096000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (17067/8192) (17157/8192) hx27r (by norm_num)
  have hd27 := dtrig _ (2139/1024) (45/8192) (by norm_num) hx27
  have hc27r : (-4999774001/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-490425269/1000000000) := cos_encl2 _ (2139/1024) (isub (-4999774001/10000000000) (-490425269/1000000000) (imul_py (-4952050703/10000000000) (-1237993997/2500000000) pt290.1 hd27.1 (by norm_num)) (imul_px (-23861649/5000000000) (23861649/5000000000) pt290.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8660427649/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (435748179/500000000) := sin_encl2 _ (2139/1024) (iadd (8660427649/10000000000) (435748179/500000000) (imul_nn (2171907519/2500000000) (8687761153/10000000000) pt290.2 hd27.1 (by norm_num)) (imul_nx (-27202427/10000000000) (27202427/10000000000) pt290.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-4999774001/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-490425269/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8660427649/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (435748179/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-13738841/156250000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-851452603/10000000000) := imul_px (-13738841/156250000) (-851452603/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (1503581511/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (766329031/5000000000) := imul_nn (1503581511/10000000000) (766329031/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (1233964441/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (1625264657/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (1614335039/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4008320389/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2857043/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (180905/1048576) := rpow_mid 28 (by norm_num) rp347 rp348 h1 h2
  have hx28r : (190767042105221183371/4096000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (23851503358276780419/512000000000000000) := imul_nn (190767042105221183371/4096000000000000000) (23851503358276780419/512000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (679387/262144) (682277/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (5319/2048) (1445/262144) (by norm_num) hx28
  have hc28r : (-1716560669/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2131393689/2500000000) := cos_encl2 _ (5319/2048) (isub (-1716560669/2000000000) (-2131393689/2500000000) (imul_py (-8554254031/10000000000) (-855412407/1000000000) pt291.1 hd28.1 (by norm_num)) (imul_px (-14274657/5000000000) (14274657/5000000000) pt291.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (5132028603/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1306603363/2500000000) := sin_encl2 _ (5319/2048) (iadd (5132028603/10000000000) (1306603363/2500000000) (imul_nn (1294795421/2500000000) (5179260371/10000000000) pt291.2 hd28.1 (by norm_num)) (imul_nx (-47153081/10000000000) (47153081/10000000000) pt291.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-1716560669/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2131393689/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (5132028603/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (1306603363/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-740371723/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-45370187/312500000) := imul_px (-740371723/5000000000) (-45370187/312500000) hp28 hc28 (by norm_num)
  have hi28 : (218487179/2500000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (450842059/5000000000) := imul_nn (218487179/2500000000) (450842059/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (246796359/2500000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (179868333/1000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (2051309397/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4910004507/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have e1 := imul_py (-425079459/5000000000) (-462743173/10000000000) hM hS28 (by norm_num)
  have e2 := imul_nn (57342010411/10000000000) (68642965841/10000000000) hT hI28 (by norm_num)
  have e3 := icmul (-5182602061/1250000000) (-317591309/78125000) (((28:ℕ)):ℝ) (by positivity) hr28 (by norm_num)
  have hPR : (3006207001/2000000000) ≤ PRe 28 σ t ∧ PRe 28 σ t ≤ (6882133779/2500000000) := iadd (3006207001/2000000000) (6882133779/2500000000) (iadd (56491851493/10000000000) (17045055667/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (13797820463/10000000000) (5029199391/2000000000) hT hS28 (by norm_num)
  have f2 := imul_py (-1160372159/5000000000) (-1923102559/10000000000) hM hI28 (by norm_num)
  have f3 := icmul (1529410253/625000000) (3155894413/1250000000) (((28:ℕ)):ℝ) (by positivity) hi28 (by norm_num)
  have hPI : (-4763116141/5000000000) ≤ PIm 28 σ t ∧ PIm 28 σ t ≤ (119847089/400000000) := isub (-4763116141/5000000000) (119847089/400000000) (isub (7860461511/5000000000) (27466741273/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (135/256) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (7/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (136110561/2000000000) (139976529/2000000000) hM hr28 (by norm_num)
  have u2 := imul_nn (122151189/100000000) (12605746497/10000000000) hT hi28 (by norm_num)
  have hY := iadd (2579134341/2000000000) (6652814571/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5175281491/2500000000) (-20292347817/10000000000) hT hr28 (by norm_num)
  have v2 := imul_py (-213093317/5000000000) (-20483173/500000000) hM hi28 (by norm_num)
  have hYI := isub (-2536432813/1250000000) (-19866161183/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2510986329/10000000000) (-617980957/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-391395557523/2000000000) (-978008642867/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (955454111/1250000000) (8737640381/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (70995896023/2500000000) (144889101649/5000000000) hw hr28 (by norm_num)
  have g2 := imul_nn (334007157/5000000000) (787859157/10000000000) hwi hi28 (by norm_num)
  have hZ := iadd (142325799203/5000000000) (58113212491/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1293820373/10000000000) (-1109737771/10000000000) hwi hr28 (by norm_num)
  have g4 := imul_py (-88228789519/5000000000) (-85472939767/5000000000) hw hi28 (by norm_num)
  have hZI := isub (169652059161/10000000000) (175347841267/10000000000) g3 g4 (by norm_num)
  have hPR2 : (922539781/1000000000) ≤ PRe2 28 σ t ∧ PRe2 28 σ t ≤ (5486369803/2500000000) := PRe2_encl 28 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (911765151/10000000000) ≤ PIm2 28 σ t ∧ PIm2 28 σ t ≤ (13663777053/10000000000) := PIm2_encl 28 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (922539781/1000000000)^2 ≤ PRe2 28 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (911765151/10000000000)^2 ≤ PIm2 28 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 28 σ t (135/256) (17/32) (57263/4096) (180905/1048576) (922539781/1000000000) (911765151/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp28.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (135/256)) (h3 : (57263/4096) ≤ t) (h4 : t ≤ (114553/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57263/4096) ≤ t ∧ t ≤ (114553/8192) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-121/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp185 rp186 h1 h2
  have hx2r : (19845843500175409341/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39701044487392608601/4096000000000000000) := imul_nn (19845843500175409341/2048000000000000000) (39701044487392608601/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (111639/32768) (111721/32768) hx2r (by norm_num)
  have hd2 := dtrig _ (1745/512) (41/32768) (by norm_num) hx2
  have hc2r : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9643390463/10000000000) := cos_encl2 _ (1745/512) (isub (-2412497757/2500000000) (-9643390463/10000000000) (imul_py (-4823347261/5000000000) (-9646686969/10000000000) pt93.1 hd2.1 (by norm_num)) (imul_nx (-1648253/5000000000) (1648253/5000000000) pt93.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-262255961/1000000000) := sin_encl2 _ (1745/512) (iadd (-1323350981/5000000000) (-262255961/1000000000) (imul_py (-1317315909/5000000000) (-1317314877/5000000000) pt93.2 hd2.1 (by norm_num)) (imul_nx (-47149/39062500) (47149/39062500) pt93.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9643390463/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-262255961/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6713617723/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-334544089/500000000) := imul_px (-6713617723/10000000000) (-334544089/500000000) hp2 hc2 (by norm_num)
  have hi2 : (-115083949/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1819612757/10000000000) := imul_px (-115083949/625000000) (-1819612757/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3286382277/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (165455911/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-115083949/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1819612757/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp188 rp189 h1 h2
  have hx3r : (31454917742974306907/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125849333503899842447/8192000000000000000) := imul_nn (31454917742974306907/2048000000000000000) (125849333503899842447/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2928121/1048576) (2932231/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5723/2048) (2055/1048576) (by norm_num) hx3
  have hc3r : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9396744883/10000000000) := cos_encl2 _ (5723/2048) (isub (-1882019703/2000000000) (-9396744883/10000000000) (imul_py (-9403430729/10000000000) (-9403412669/10000000000) pt96.1 hd3.1 (by norm_num)) (imul_px (-3333893/5000000000) (3333893/5000000000) pt96.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (855176527/2500000000) := sin_encl2 _ (5723/2048) (iadd (3383841871/10000000000) (855176527/2500000000) (imul_nn (1701135361/5000000000) (3402277257/10000000000) pt96.2 hd3.1 (by norm_num)) (imul_nx (-18428851/10000000000) (18428851/10000000000) pt96.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9396744883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (855176527/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5294819323/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2632330577/5000000000) := imul_px (-5294819323/10000000000) (-2632330577/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (947922981/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1924742953/10000000000) := imul_nn (947922981/5000000000) (1924742953/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1004218523/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-977771467/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (27251389/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (26282549/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp191 rp192 h1 h2
  have hx4r : (39691687000377445977/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7940208897473435567/409600000000000000) := imul_nn (39691687000377445977/2048000000000000000) (7940208897473435567/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (556461/1048576) (561747/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (273/512) (2643/1048576) (by norm_num) hx4
  have hc4r : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8624645479/10000000000) := cos_encl2 _ (273/512) (isub (13758391/16000000) (8624645479/10000000000) (imul_nn (1076475781/1250000000) (4305916803/5000000000) pt99.1 hd4.1 (by norm_num)) (imul_px (-12811873/10000000000) (12811873/10000000000) pt99.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2552325437/5000000000) := sin_encl2 _ (273/512) (iadd (2530610709/5000000000) (2552325437/5000000000) (imul_nn (635366009/1250000000) (254147211/500000000) pt99.2 hd4.1 (by norm_num)) (imul_px (-10853327/5000000000) (10853327/5000000000) pt99.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8624645479/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2552325437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4139567279/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4174462819/10000000000) := imul_nn (4139567279/10000000000) (4174462819/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2436478693/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1235365287/5000000000) := imul_nn (2436478693/10000000000) (1235365287/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2131130233/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (443783977/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2490981471/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (257586077/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp194 rp195 h1 h2
  have hx5r : (92161243179660441921/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18436594118316540947/819200000000000000) := imul_nn (92161243179660441921/4096000000000000000) (18436594118316540947/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3827915/1048576) (3833653/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3741/1024) (2869/1048576) (by norm_num) hx5
  have hc5r : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8705567169/10000000000) := cos_encl2 _ (3741/1024) (isub (-8732396231/10000000000) (-8705567169/10000000000) (imul_py (-8718998019/10000000000) (-8718965381/10000000000) pt102.1 hd5.1 (by norm_num)) (imul_nx (-3349553/2500000000) (3349553/2500000000) pt102.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1218242229/2500000000) := sin_encl2 _ (3741/1024) (iadd (-4920699203/10000000000) (-1218242229/2500000000) (imul_py (-195873729/400000000) (-2448412447/5000000000) pt102.2 hd5.1 (by norm_num)) (imul_nx (-11927989/5000000000) (11927989/5000000000) pt102.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8705567169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1218242229/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3760680831/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3725627593/10000000000) := imul_px (-3760680831/10000000000) (-3725627593/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2119141033/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2085431897/10000000000) := imul_px (-2119141033/10000000000) (-2085431897/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-814775299/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-376676927/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (185920219/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (490428873/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp197 rp198 h1 h2
  have hx6r : (102601522486352629823/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41050284495716667317/1638400000000000000) := imul_nn (102601522486352629823/4096000000000000000) (41050284495716667317/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6500795/1048576) (6507077/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12703/2048) (3141/1048576) (by norm_num) hx6
  have hc6r : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9969987379/10000000000) := cos_encl2 _ (12703/2048) (isub (4982561111/5000000000) (9969987379/10000000000) (imul_nn (249188311/250000000) (9967577161/10000000000) pt105.1 hd6.1 (by norm_num)) (imul_nx (-1205109/5000000000) (1205109/5000000000) pt105.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774753759/10000000000) := sin_encl2 _ (12703/2048) (iadd (-417236473/5000000000) (-774753759/10000000000) (imul_py (-402307579/5000000000) (-804611547/10000000000) pt105.2 hd6.1 (by norm_num)) (imul_px (-7464447/2500000000) (7464447/2500000000) pt105.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9969987379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-774753759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3873729383/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3902844143/10000000000) := imul_nn (3873729383/10000000000) (3902844143/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-40832773/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-6023381/200000000) := imul_px (-40832773/1250000000) (-6023381/200000000) hp6 hs6 (by norm_num)
  have hS6 : (448835757/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (479227287/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22589127/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (189259823/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp200 rp201 h1 h2
  have hx7r : (111428652865300904677/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55727461326208834203/2048000000000000000) := imul_nn (111428652865300904677/4096000000000000000) (55727461326208834203/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2172099/1048576) (2178877/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4249/2048) (3389/1048576) (by norm_num) hx7
  have hc7r : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4800210403/10000000000) := cos_encl2 _ (4249/2048) (isub (-2428420487/5000000000) (-4800210403/10000000000) (imul_py (-4828538299/10000000000) (-2414256539/5000000000) pt108.1 hd7.1 (by norm_num)) (imul_px (-1132107/400000000) (1132107/400000000) pt108.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8772615491/10000000000) := sin_encl2 _ (4249/2048) (iadd (4370679029/5000000000) (8772615491/10000000000) (imul_nn (1751392781/2000000000) (2189252411/2500000000) pt108.2 hd7.1 (by norm_num)) (imul_nx (-15605847/10000000000) (15605847/10000000000) pt108.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4800210403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8772615491/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-70154901/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-43007373/250000000) := imul_px (-70154901/400000000) (-43007373/250000000) hp7 hc7 (by norm_num)
  have hi7 : (391589967/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3167912923/10000000000) := imul_nn (391589967/1250000000) (3167912923/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (24515313/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (135168303/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (317789799/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1678586373/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp203 rp204 h1 h2
  have hx8r : (119075061001158907963/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238206266924152320031/8192000000000000000) := imul_nn (119075061001158907963/4096000000000000000) (238206266924152320031/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4129623/1048576) (4137129/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8073/2048) (3753/1048576) (by norm_num) hx8
  have hc8r : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3469586961/5000000000) := cos_encl2 _ (8073/2048) (isub (-6990583943/10000000000) (-3469586961/5000000000) (imul_py (-6964901239/10000000000) (-3482428313/5000000000) pt111.1 hd8.1 (by norm_num)) (imul_nx (-1605169/625000000) (1605169/625000000) pt111.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1787672367/2500000000) := sin_encl2 _ (8073/2048) (iadd (-360029607/500000000) (-1787672367/2500000000) (imul_py (-1435132757/2000000000) (-7175617823/10000000000) pt111.2 hd8.1 (by norm_num)) (imul_nx (-4985671/2000000000) (4985671/2000000000) pt111.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3469586961/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1787672367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1176989261/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1158880687/5000000000) := imul_px (-1176989261/5000000000) (-1158880687/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-30308697/125000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2388409923/10000000000) := imul_px (-30308697/125000000) (-2388409923/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-931836131/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1641919859/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (75320223/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (968762823/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp206 rp207 h1 h2
  have hx9r : (31454917742987591923/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251698667007698076383/8192000000000000000) := imul_nn (31454917742987591923/1024000000000000000) (251698667007698076383/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2927917/524288) (2931923/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11445/2048) (2003/524288) (by norm_num) hx9
  have hc9r : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7706236383/10000000000) := cos_encl2 _ (11445/2048) (isub (1531452173/2000000000) (7706236383/10000000000) (imul_nn (7681720593/10000000000) (1536355331/2000000000) pt114.1 hd9.1 (by norm_num)) (imul_nx (-1528733/625000000) (1528733/625000000) pt114.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3186486499/5000000000) := sin_encl2 _ (11445/2048) (iadd (-6431714939/10000000000) (-3186486499/5000000000) (imul_py (-6402367331/10000000000) (-3201160303/5000000000) pt114.2 hd9.1 (by norm_num)) (imul_px (-3668451/1250000000) (3668451/1250000000) pt114.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7706236383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3186486499/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (300448059/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (487962233/2000000000) := imul_nn (300448059/1250000000) (487962233/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-203629491/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1000225747/5000000000) := imul_px (-203629491/1000000000) (-1000225747/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (53991221/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (398945653/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-32077317/250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1031688671/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp209 rp210 h1 h2
  have hx10r : (13185293018006445793/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131884015078924566357/4096000000000000000) := imul_nn (13185293018006445793/409600000000000000) (131884015078924566357/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (811927/1048576) (820329/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (797/1024) (4201/1048576) (by norm_num) hx10
  have hc10r : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (142981329/200000000) := cos_encl2 _ (797/1024) (isub (1418550577/2000000000) (142981329/200000000) (imul_nn (1780220273/2500000000) (7120938243/10000000000) pt117.1 hd10.1 (by norm_num)) (imul_px (-28128207/10000000000) (28128207/10000000000) pt117.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7049372377/10000000000) := sin_encl2 _ (797/1024) (iadd (6992257577/10000000000) (7049372377/10000000000) (imul_nn (7020786803/10000000000) (7020843151/10000000000) pt117.2 hd10.1 (by norm_num)) (imul_px (-14264613/5000000000) (14264613/5000000000) pt117.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (142981329/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7049372377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2106060521/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1070981733/5000000000) := imul_nn (2106060521/10000000000) (1070981733/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (519055079/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2112093683/10000000000) := imul_nn (519055079/2500000000) (2112093683/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2645972731/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (734963693/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (198281909/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (270101253/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp212 rp213 h1 h2
  have hx11r : (68655338503099731571/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274686097184973974439/8192000000000000000) := imul_nn (68655338503099731571/2048000000000000000) (274686097184973974439/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2209543/1048576) (2218233/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1081/512) (4345/1048576) (by norm_num) hx11
  have hc11r : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5110346621/10000000000) := cos_encl2 _ (1081/512) (isub (-5181450137/10000000000) (-5110346621/10000000000) (imul_py (-5145920469/10000000000) (-5145876289/10000000000) pt120.1 hd11.1 (by norm_num)) (imul_px (-8882417/2500000000) (8882417/2500000000) pt120.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8595674663/10000000000) := sin_encl2 _ (1081/512) (iadd (8552954593/10000000000) (8595674663/10000000000) (imul_nn (8574277821/10000000000) (1714870287/2000000000) pt120.2 hd11.1 (by norm_num)) (imul_nx (-5330807/2500000000) (5330807/2500000000) pt120.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5110346621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8595674663/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1476887919/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1443039497/10000000000) := imul_px (-1476887919/10000000000) (-1443039497/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2415149541/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1225028489/5000000000) := imul_nn (2415149541/10000000000) (1225028489/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (292271203/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (59872611/400000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3208277177/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (353046199/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp215 rp216 h1 h2
  have hx12r : (142293209486756588569/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284653511453267059829/8192000000000000000) := imul_nn (142293209486756588569/4096000000000000000) (284653511453267059829/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1742445/524288) (1746835/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6815/2048) (2195/524288) (by norm_num) hx12
  have hc12r : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1227450797/1250000000) := cos_encl2 _ (6815/2048) (isub (-9835180751/10000000000) (-1227450797/1250000000) (imul_py (-2456859157/2500000000) (-9827350499/10000000000) pt123.1 hd12.1 (by norm_num)) (imul_nx (-7744123/10000000000) (7744123/10000000000) pt123.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-180856677/1000000000) := sin_encl2 _ (6815/2048) (iadd (-189087067/1000000000) (-180856677/1000000000) (imul_py (-924863413/5000000000) (-924855307/5000000000) pt123.2 hd12.1 (by norm_num)) (imul_nx (-10285961/2500000000) (10285961/2500000000) pt123.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1227450797/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-180856677/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-133927151/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1324232989/5000000000) := imul_px (-133927151/500000000) (-1324232989/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-257482733/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-60974027/1250000000) := imul_px (-257482733/5000000000) (-60974027/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-47170569/312500000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1151650703/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2693311711/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1521334887/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp218 rp219 h1 h2
  have hx13r : (146876695056266280537/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29382264374539374379/819200000000000000) := imul_nn (146876695056266280537/4096000000000000000) (29382264374539374379/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4658249/1048576) (4667319/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9107/2048) (4535/1048576) (by norm_num) hx13
  have hc13r : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2583238023/10000000000) := cos_encl2 _ (9107/2048) (isub (-2666727527/10000000000) (-2583238023/10000000000) (imul_py (-2624995051/10000000000) (-2624970499/10000000000) pt126.1 hd13.1 (by norm_num)) (imul_nx (-10433119/2500000000) (10433119/2500000000) pt126.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9637878149/10000000000) := sin_encl2 _ (9107/2048) (iadd (-9660674147/10000000000) (-9637878149/10000000000) (imul_py (-9649321271/10000000000) (-385969241/400000000) pt126.2 hd13.1 (by norm_num)) (imul_nx (-2838219/2500000000) (2838219/2500000000) pt126.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2583238023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9637878149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-696464857/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-166983317/2500000000) := imul_px (-696464857/10000000000) (-166983317/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-2523062431/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2492011727/10000000000) := imul_px (-2523062431/10000000000) (-2492011727/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-441184613/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1819583971/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (532029/31250000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (550658047/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2085865/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp221 rp222 h1 h2
  have hx14r : (1889004248321310077/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37788991784939882507/1024000000000000000) := imul_nn (1889004248321310077/51200000000000000) (37788991784939882507/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1436137/262144) (1438487/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11229/2048) (1175/262144) (by norm_num) hx14
  have hc14r : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3498627721/5000000000) := cos_encl2 _ (11229/2048) (isub (3466430313/5000000000) (3498627721/5000000000) (imul_nn (139300461/200000000) (3482546509/5000000000) pt129.1 hd14.1 (by norm_num)) (imul_nx (-4020303/1250000000) (4020303/1250000000) pt129.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-446511633/625000000) := sin_encl2 _ (11229/2048) (iadd (-225209283/312500000) (-446511633/625000000) (imul_py (-7175477633/10000000000) (-7175405551/10000000000) pt129.2 hd14.1 (by norm_num)) (imul_px (-31219423/10000000000) (31219423/10000000000) pt129.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3498627721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-446511633/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (861943443/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (219741261/1250000000) := imul_nn (861943443/5000000000) (219741261/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-226318549/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1387839/7812500) := imul_px (-226318549/1250000000) (-1387839/7812500) hp14 hs14 (by norm_num)
  have hS14 : (-482036179/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-61653883/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-205037389/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1225775873/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2011339/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp224 rp225 h1 h2
  have hx15r : (155071078665662081273/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211778416745952627/32000000000000000) := imul_nn (155071078665662081273/4096000000000000000) (1211778416745952627/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (167807/1048576) (177281/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (337/2048) (4737/1048576) (by norm_num) hx15
  have hc15r : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4936160291/5000000000) := cos_encl2 _ (337/2048) (isub (394296783/400000000) (4936160291/5000000000) (imul_nn (4932409873/5000000000) (9864920411/10000000000) pt132.1 hd15.1 (by norm_num)) (imul_px (-7400171/10000000000) (7400171/10000000000) pt132.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (420664323/2500000000) := sin_encl2 _ (337/2048) (iadd (1593509929/10000000000) (420664323/2500000000) (imul_nn (409518813/2500000000) (1638091969/10000000000) pt132.2 hd15.1 (by norm_num)) (imul_px (-44565323/10000000000) (44565323/10000000000) pt132.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4936160291/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (420664323/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1181758191/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1196132427/5000000000) := imul_nn (1181758191/5000000000) (1196132427/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (191038171/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (407742219/10000000000) := imul_nn (191038171/5000000000) (407742219/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1881480203/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2330610971/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-125822277/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-409016827/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1944037/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp227 rp228 h1 h2
  have hx16r : (79383374000781404723/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79402088974709039457/2048000000000000000) := imul_nn (79383374000781404723/2048000000000000000) (79402088974709039457/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1113899/1048576) (1123541/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2185/2048) (4821/1048576) (by norm_num) hx16
  have hc16r : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1217180567/2500000000) := cos_encl2 _ (2185/2048) (isub (4788147263/10000000000) (1217180567/2500000000) (imul_nn (150887789/312500000) (4828460283/10000000000) pt135.1 hd16.1 (by norm_num)) (imul_px (-8052397/2000000000) (8052397/2000000000) pt135.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8779252299/10000000000) := sin_encl2 _ (2185/2048) (iadd (4367380233/5000000000) (8779252299/10000000000) (imul_nn (1094620013/1250000000) (8757052661/10000000000) pt135.2 hd16.1 (by norm_num)) (imul_px (-11099819/5000000000) (11099819/5000000000) pt135.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1217180567/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8779252299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (554820027/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (570300483/5000000000) := imul_nn (554820027/5000000000) (570300483/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (253032111/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1028362587/5000000000) := imul_nn (253032111/1250000000) (1028362587/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2991120257/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3471211937/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (383017059/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (3870911/31250000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1882869/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp230 rp231 h1 h2
  have hx17r : (40559573930159317397/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324553088201774236383/8192000000000000000) := imul_nn (40559573930159317397/1024000000000000000) (324553088201774236383/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2002615/1048576) (2012489/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3921/2048) (4937/1048576) (by norm_num) hx17
  have hc17r : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-332587691/1000000000) := cos_encl2 _ (3921/2048) (isub (-3414570991/10000000000) (-332587691/1000000000) (imul_py (-3370242629/10000000000) (-421275659/1250000000) pt138.1 hd17.1 (by norm_num)) (imul_px (-22164181/5000000000) (22164181/5000000000) pt138.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (94308277/100000000) := sin_encl2 _ (3921/2048) (iadd (9398987181/10000000000) (94308277/100000000) (imul_nn (4707427631/5000000000) (9414959619/10000000000) pt138.2 hd17.1 (by norm_num)) (imul_nx (-15868081/10000000000) (15868081/10000000000) pt138.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-332587691/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (94308277/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-774949267/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-186627821/2500000000) := imul_px (-774949267/10000000000) (-186627821/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (2109654139/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (107018027/500000000) := imul_nn (2109654139/10000000000) (107018027/500000000) hp17 hs17 (by norm_num)
  have hS17 : (221617099/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2724700653/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2875688257/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (168952603/500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (913481/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp233 rp234 h1 h2
  have hx18r : (20688919746544276489/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16555037799119095709/409600000000000000) := imul_nn (20688919746544276489/512000000000000000) (16555037799119095709/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2840519/1048576) (2850873/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2779/1024) (5177/1048576) (by norm_num) hx18
  have hc18r : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9078525443/10000000000) := cos_encl2 _ (2779/1024) (isub (-1823919069/2000000000) (-9078525443/10000000000) (imul_py (-2274778961/2500000000) (-568687809/625000000) pt141.1 hd18.1 (by norm_num)) (imul_px (-20479501/10000000000) (20479501/10000000000) pt141.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (167717857/400000000) := sin_encl2 _ (2779/1024) (iadd (1025762017/2500000000) (167717857/400000000) (imul_nn (32406031/78125000) (165920901/400000000) pt141.2 hd18.1 (by norm_num)) (imul_nx (-449239/100000000) (449239/100000000) pt141.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9078525443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (167717857/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-200871871/1000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-19772197/100000000) := imul_px (-200871871/1000000000) (-19772197/100000000) hp18 hc18 (by norm_num)
  have hi18 : (893606293/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (461777613/5000000000) := imul_nn (893606293/10000000000) (461777613/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (5186307/250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (747480953/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (75385891/200000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2151303643/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1775607/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (898075/4194304) := rpow_mid 19 (by norm_num) rp236 rp237 h1 h2
  have hx19r : (168607409263953969237/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42161789797569480101/1024000000000000000) := imul_nn (168607409263953969237/4096000000000000000) (42161789797569480101/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (908277/262144) (910859/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3553/1024) (1291/262144) (by norm_num) hx19
  have hc19r : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4725233841/5000000000) := cos_encl2 _ (3553/1024) (isub (-2370581329/2500000000) (-4725233841/5000000000) (imul_py (-4733226949/5000000000) (-94663391/100000000) pt144.1 hd19.1 (by norm_num)) (imul_nx (-7935709/5000000000) (7935709/5000000000) pt144.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-317611141/1000000000) := sin_encl2 _ (3553/1024) (iadd (-3269390789/10000000000) (-317611141/1000000000) (imul_py (-3222770641/10000000000) (-1611365779/5000000000) pt144.2 hd19.1 (by norm_num)) (imul_nx (-11655037/2500000000) (11655037/2500000000) pt144.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4725233841/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-317611141/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-507583577/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-125023101/625000000) := imul_px (-507583577/2500000000) (-125023101/625000000) hp19 hc19 (by norm_num)
  have hi19 : (-700034651/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-336141923/5000000000) := imul_px (-700034651/10000000000) (-336141923/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-455720507/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1252888663/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3069259899/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (45379043/125000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (864111/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1748567/8388608) := rpow_mid 20 (by norm_num) rp239 rp240 h1 h2
  have hx20r : (171544617180468244887/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343170119132532970511/8192000000000000000) := imul_nn (171544617180468244887/4096000000000000000) (343170119132532970511/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4385033/1048576) (4395767/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8575/2048) (5367/1048576) (by norm_num) hx20
  have hc20r : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-310690483/625000000) := cos_encl2 _ (8575/2048) (isub (-5059675027/10000000000) (-310690483/625000000) (imul_py (-2507697113/5000000000) (-5015328529/10000000000) pt147.1 hd20.1 (by norm_num)) (imul_nx (-44280801/10000000000) (44280801/10000000000) pt147.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8625563949/10000000000) := sin_encl2 _ (8575/2048) (iadd (-8677018561/10000000000) (-8625563949/10000000000) (imul_py (-8651347917/10000000000) (-8651234593/10000000000) pt147.2 hd20.1 (by norm_num)) (imul_nx (-6417661/2500000000) (6417661/2500000000) pt147.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-310690483/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8625563949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-131833267/1250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1024135833/10000000000) := imul_px (-131833267/1250000000) (-1024135833/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-28260701/156250000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-444259923/2500000000) := imul_px (-28260701/156250000) (-444259923/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-719387041/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-142314031/625000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (252115007/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (463320937/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3368647/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3408953/16777216) := rpow_mid 21 (by norm_num) rp242 rp243 h1 h2
  have hx21r : (174338488351302429503/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2179744867553962681/51200000000000000) := imul_nn (174338488351302429503/4096000000000000000) (2179744867553962681/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (637533/131072) (638883/131072) hx21r (by norm_num)
  have hd21 := dtrig _ (2493/512) (675/131072) (by norm_num) hx21
  have hc21r : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1611972089/10000000000) := cos_encl2 _ (2493/512) (isub (1510217343/10000000000) (1611972089/10000000000) (imul_nn (312216873/2000000000) (1561105067/10000000000) pt150.1 hd21.1 (by norm_num)) (imul_nx (-25433511/5000000000) (25433511/5000000000) pt150.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4934612769/5000000000) := sin_encl2 _ (2493/512) (iadd (-4942717703/5000000000) (-4934612769/5000000000) (imul_py (-4938697981/5000000000) (-4938632491/5000000000) pt150.2 hd21.1 (by norm_num)) (imul_px (-2009861/2500000000) (2009861/2500000000) pt150.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1611972089/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4934612769/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (303232021/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (65507139/2000000000) := imul_nn (303232021/10000000000) (65507139/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-502154003/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-396322453/2000000000) := imul_px (-502154003/2500000000) (-396322453/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2574316143/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1949488801/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-748040977/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-128328517/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (821753/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3326947/16777216) := rpow_mid 22 (by norm_num) rp245 rp246 h1 h2
  have hx22r : (177002364006603250099/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354088186159657926789/8192000000000000000) := imul_nn (177002364006603250099/4096000000000000000) (354088186159657926789/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (722777/131072) (724135/131072) hx22r (by norm_num)
  have hd22 := dtrig _ (1413/256) (679/131072) (by norm_num) hx22
  have hc22r : (449200981/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3629481881/5000000000) := cos_encl2 _ (1413/256) (isub (449200981/625000000) (3629481881/5000000000) (imul_nn (1805760317/2500000000) (722313819/1000000000) pt153.1 hd22.1 (by norm_num)) (imul_nx (-8956393/2500000000) (8956393/2500000000) pt153.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6953072771/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6878143077/10000000000) := sin_encl2 _ (1413/256) (iadd (-6953072771/10000000000) (-6878143077/10000000000) (imul_py (-3457827161/5000000000) (-3457780763/5000000000) pt153.2 hd22.1 (by norm_num)) (imul_px (-37418449/10000000000) (37418449/10000000000) pt153.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (449200981/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (3629481881/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6953072771/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6878143077/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (704063899/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (4498323/31250000) := imul_nn (704063899/5000000000) (4498323/31250000) hp22 hc22 (by norm_num)
  have hi22 : (-17235059/125000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-53902957/400000000) := imul_px (-17235059/125000000) (-53902957/400000000) hp22 hs22 (by norm_num)
  have hS22 : (-233237669/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-510025441/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2126845697/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-737951221/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (401357/2097152) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1625215/8388608) := rpow_mid 23 (by norm_num) rp248 rp249 h1 h2
  have hx23r : (89773902643348430089/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359180268917434673991/8192000000000000000) := imul_nn (89773902643348430089/2048000000000000000) (359180268917434673991/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6433849/1048576) (6444999/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12577/2048) (5575/1048576) (by norm_num) hx23
  have hc23r : (618223701/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4953387773/5000000000) := cos_encl2 _ (12577/2048) (isub (618223701/625000000) (4953387773/5000000000) (imul_nn (9899107423/10000000000) (9899247339/10000000000) pt156.1 hd23.1 (by norm_num)) (imul_nx (-7528207/10000000000) (7528207/10000000000) pt156.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-734288669/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-681646993/5000000000) := sin_encl2 _ (12577/2048) (iadd (-734288669/5000000000) (-681646993/5000000000) (imul_py (-1415945669/10000000000) (-283185131/2000000000) pt156.2 hd23.1 (by norm_num)) (imul_px (-52631669/10000000000) (52631669/10000000000) pt156.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (618223701/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4953387773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-734288669/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-681646993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (946534767/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (959672941/5000000000) := imul_nn (946534767/5000000000) (959672941/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-284523239/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-52181967/2000000000) := imul_px (-284523239/10000000000) (-52181967/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (726881189/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1409320441/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-301421117/1250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1736812277/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (784899/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (794705/4194304) := rpow_mid 24 (by norm_num) rp251 rp252 h1 h2
  have hx24r : (181984896487160318263/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (364055600427951012179/8192000000000000000) := imul_nn (181984896487160318263/4096000000000000000) (364055600427951012179/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (234451/524288) (240173/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (927/2048) (2861/524288) (by norm_num) hx24
  have hc24r : (8968971803/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9016836137/10000000000) := cos_encl2 _ (927/2048) (isub (8968971803/10000000000) (9016836137/10000000000) (imul_nn (8992837021/10000000000) (8992970919/10000000000) pt159.1 hd24.1 (by norm_num)) (imul_px (-11932609/5000000000) (11932609/5000000000) pt159.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1081060843/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (884491283/2000000000) := sin_encl2 _ (927/2048) (iadd (1081060843/2500000000) (884491283/2000000000) (imul_nn (874663467/2000000000) (1093345613/2500000000) pt159.2 hd24.1 (by norm_num)) (imul_px (-49073963/10000000000) (49073963/10000000000) pt159.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (8968971803/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9016836137/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1081060843/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (884491283/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (419601023/2500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1708441917/10000000000) := imul_nn (419601023/2500000000) (1708441917/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (809215139/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (167586719/2000000000) := imul_nn (809215139/10000000000) (167586719/2000000000) hp24 hs24 (by norm_num)
  have hS24 : (2405285281/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1558881179/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1602153797/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-449439341/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (768183/4194304) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (48619/262144) := rpow_mid 25 (by norm_num) rp254 rp255 h1 h2
  have hx25r : (23040310794921710041/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368731882366229897747/8192000000000000000) := imul_nn (23040310794921710041/512000000000000000) (368731882366229897747/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (533697/524288) (539455/524288) hx25r (by norm_num)
  have hd25 := dtrig _ (131/128) (2879/524288) (by norm_num) hx25
  have hc25r : (1031473803/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (525122739/1000000000) := cos_encl2 _ (131/128) (isub (1031473803/2000000000) (525122739/1000000000) (imul_nn (5204258969/10000000000) (1301084359/2500000000) pt162.1 hd25.1 (by norm_num)) (imul_px (-23444977/5000000000) (23444977/5000000000) pt162.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1063789181/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4283799449/5000000000) := sin_encl2 _ (131/128) (iadd (1063789181/1250000000) (4283799449/5000000000) (imul_nn (8538891801/10000000000) (1707804109/2000000000) pt162.2 hd25.1 (by norm_num)) (imul_px (-28578353/10000000000) (28578353/10000000000) pt162.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1031473803/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (525122739/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1063789181/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (4283799449/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (94456749/1000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (243482041/2500000000) := imul_nn (94456749/1000000000) (243482041/2500000000) hp25 hc25 (by norm_num)
  have hi25 : (1558656243/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (24828201/156250000) := imul_nn (1558656243/10000000000) (24828201/156250000) hp25 hs25 (by norm_num)
  have hS25 : (3349852771/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (2045845261/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-21748777/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (345063091/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (376229/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3048387/16777216) := rpow_mid 26 (by norm_num) rp257 rp258 h1 h2
  have hx26r : (186568382056670010231/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373224732720077810693/8192000000000000000) := imul_nn (186568382056670010231/4096000000000000000) (373224732720077810693/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1642261/1048576) (1653995/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3219/2048) (5867/1048576) (by norm_num) hx26
  have hc26r : (-32881107/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (46142033/10000000000) := cos_encl2 _ (3219/2048) (isub (-32881107/5000000000) (46142033/10000000000) (imul_py (-1226271/1250000000) (-9810013/10000000000) pt165.1 hd26.1 (by norm_num)) (imul_px (-27976023/5000000000) (27976023/5000000000) pt165.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4999891883/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000050079/10000000000) := sin_encl2 _ (3219/2048) (iadd (4999891883/5000000000) (10000050079/10000000000) (imul_nn (156247479/156250000) (9999995189/10000000000) pt165.2 hd26.1 (by norm_num)) (imul_nx (-5489/1000000000) (5489/1000000000) pt165.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-32881107/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (46142033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4999891883/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (10000050079/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-2389773/2000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (8383917/10000000000) := imul_px (-2389773/2000000000) (8383917/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (1793960879/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (908494671/5000000000) := imul_nn (1793960879/10000000000) (908494671/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (1668951953/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4100074439/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (70018533/400000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (626778881/2500000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1475261/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (1494379/8388608) := rpow_mid 27 (by norm_num) rp260 rp261 h1 h2
  have hx27r : (23591188307243972249/512000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (377548000511496997637/8192000000000000000) := imul_nn (23591188307243972249/512000000000000000) (377548000511496997637/8192000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2195827/1048576) (2207373/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (1075/512) (5773/1048576) (by norm_num) hx27
  have hc27r : (-509262413/1000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4997476907/10000000000) := cos_encl2 _ (1075/512) (isub (-509262413/1000000000) (-4997476907/10000000000) (imul_py (-4036071/8000000) (-5045012287/10000000000) pt168.1 hd27.1 (by norm_num)) (imul_px (-2376769/500000000) (2376769/500000000) pt168.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (4303079079/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1082730139/1250000000) := sin_encl2 _ (1075/512) (iadd (4303079079/5000000000) (1082730139/1250000000) (imul_nn (8633934207/10000000000) (8634065063/10000000000) pt168.2 hd27.1 (by norm_num)) (imul_nx (-27776049/10000000000) (27776049/10000000000) pt168.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-509262413/1000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-4997476907/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (4303079079/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (1082730139/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-181443943/2000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-175776071/2000000000) := imul_px (-181443943/2000000000) (-175776071/2000000000) hp27 hc27 (by norm_num)
  have hi27 : (756760209/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1543053801/10000000000) := imul_nn (756760209/5000000000) (1543053801/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (2430684191/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (805298521/2500000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3263983743/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (162006773/400000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2894475/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1466201/8388608) := rpow_mid 28 (by norm_num) rp263 rp264 h1 h2
  have hx28r : (95406013433054267927/2048000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (47714252906775405189/1024000000000000000) := imul_nn (95406013433054267927/2048000000000000000) (47714252906775405189/1024000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (682273/262144) (685279/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (2671/1024) (1503/262144) (by norm_num) hx28
  have hc28r : (-432051073/500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-858259477/1000000000) := cos_encl2 _ (2671/1024) (isub (-432051073/500000000) (-858259477/1000000000) (imul_py (-861187889/1000000000) (-430586867/500000000) pt171.1 hd28.1 (by norm_num)) (imul_px (-2914257/1000000000) (2914257/1000000000) pt171.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (503340783/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (256612181/500000000) := sin_encl2 _ (2671/1024) (iadd (503340783/1000000000) (256612181/500000000) (imul_nn (317673997/625000000) (2541433749/5000000000) pt171.2 hd28.1 (by norm_num)) (imul_nx (-24688061/5000000000) (24688061/5000000000) pt171.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-432051073/500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-858259477/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (503340783/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (256612181/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-1510319031/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1480704903/10000000000) := imul_px (-1510319031/10000000000) (-1480704903/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (217096107/2500000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (89703807/1000000000) := imul_nn (217096107/2500000000) (89703807/1000000000) hp28 hs28 (by norm_num)
  have hS28 : (23009129/250000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (1740489181/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (4132368171/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (989441479/2000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2841405/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (2879031/16777216) := rpow_mid 29 (by norm_num) rp293 rp294 h1 h2
  have hx29r : (24102682639057661233/512000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (3085870713700350147/65536000000000000) := imul_nn (24102682639057661233/512000000000000000) (3085870713700350147/65536000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (405393/131072) (406895/131072) hx29r (by norm_num)
  have hd29 := dtrig _ (3173/1024) (751/131072) (by norm_num) hx29
  have hc29r : (-9993234383/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9988148981/10000000000) := cos_encl2 _ (3173/1024) (isub (-9993234383/10000000000) (-9988148981/10000000000) (imul_py (-124884671/125000000) (-2497652421/2500000000) pt174.1 hd29.1 (by norm_num)) (imul_px (-2460703/10000000000) (2460703/10000000000) pt174.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (186107671/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (486710173/10000000000) := sin_encl2 _ (3173/1024) (iadd (186107671/5000000000) (486710173/10000000000) (imul_nn (13420601/312500000) (429466283/10000000000) pt174.2 hd29.1 (by norm_num)) (imul_nx (-5724389/1000000000) (5724389/1000000000) pt174.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-9993234383/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9988148981/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (186107671/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (486710173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-1714875197/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1691602257/10000000000) := imul_px (-1714875197/10000000000) (-1691602257/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (31519369/5000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (20880307/2500000000) := imul_nn (31519369/5000000000) (20880307/2500000000) hp29 hs29 (by norm_num)
  have hS29 : (-794510037/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (12221731/2500000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (4195406909/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (5030728623/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (1395529/8388608) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (353549/2097152) := rpow_mid 30 (by norm_num) rp349 rp350 h1 h2
  have hx30r : (194762765666065810967/4096000000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (389617363661648168521/8192000000000000000) := imul_nn (194762765666065810967/4096000000000000000) (389617363661648168521/8192000000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (3740357/1048576) (3752251/1048576) hx30r (by norm_num)
  have hd30 := dtrig _ (7317/2048) (5947/1048576) (by norm_num) hx30
  have hc30r : (-1138564141/1250000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2265240413/2500000000) := cos_encl2 _ (7317/2048) (isub (-1138564141/1250000000) (-2265240413/2500000000) (imul_py (-4542405223/5000000000) (-4542332167/5000000000) pt177.1 hd30.1 (by norm_num)) (imul_nx (-11851341/5000000000) (11851341/5000000000) pt177.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-2115392557/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-515958609/1250000000) := sin_encl2 _ (7317/2048) (iadd (-2115392557/5000000000) (-515958609/1250000000) (imul_py (-4179260601/10000000000) (-835838677/2000000000) pt177.2 hd30.1 (by norm_num)) (imul_nx (-51524513/10000000000) (51524513/10000000000) pt177.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-1138564141/1250000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-2265240413/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-2115392557/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-515958609/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-1535561423/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1507381767/10000000000) := imul_px (-1535561423/10000000000) (-1507381767/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-35662409/500000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-343339539/5000000000) := imul_px (-35662409/500000000) (-343339539/5000000000) hp30 hs30 (by norm_num)
  have hS30 : (-116503573/500000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-1458494843/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (3482158729/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (868809909/2000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have e1 := imul_nx (689366703/10000000000) (1110424681/10000000000) hM hS30 (by norm_num)
  have e2 := imul_nn (12170340289/2500000000) (607451059/100000000) hT hI30 (by norm_num)
  have e3 := icmul (-4606684269/1000000000) (-4522145301/1000000000) (((30:ℕ)):ℝ) (by positivity) hr30 (by norm_num)
  have hPR : (3303885169/10000000000) ≤ PRe 30 σ t ∧ PRe 30 σ t ≤ (16634077571/10000000000) := iadd (3303885169/10000000000) (16634077571/10000000000) (iadd (49370727859/10000000000) (61855530581/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-16291301023/5000000000) (-2548760687/1250000000) hT hS30 (by norm_num)
  have f2 := imul_py (-258776389/1250000000) (-822932043/5000000000) hM hI30 (by norm_num)
  have f3 := icmul (-106987227/50000000) (-1030018617/500000000) (((30:ℕ)):ℝ) (by positivity) hi30 (by norm_num)
  have hPI : (-516818281/500000000) ≤ PIm 30 σ t ∧ PIm 30 σ t ≤ (384696377/1250000000) := isub (-516818281/500000000) (384696377/1250000000) (isub (-773418449/250000000) (-1144992149/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (67/128) ≤ σ ∧ σ ≤ (135/256) := ⟨h1, h2⟩
  have h2s : (3/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (712473413/10000000000) (731790991/10000000000) hM hr30 (by norm_num)
  have u2 := imul_px (-9973720553/10000000000) (-149998871/156250000) hT hi30 (by norm_num)
  have hY := iadd (-463062357/500000000) (-8868136753/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-429451093/200000000) (-10536767837/5000000000) hT hr30 (by norm_num)
  have v2 := imul_nx (324563157/10000000000) (42488417/1250000000) hM hi30 (by norm_num)
  have hYI := isub (-10906230993/5000000000) (-21398098831/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2513122559/10000000000) (-1237030029/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-489475395121/2500000000) (-1956940861343/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1310646057/2000000000) (3823618889/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (73746424337/2500000000) (300647813703/10000000000) hw hr30 (by norm_num)
  have g2 := imul_px (-545437843/10000000000) (-449996613/10000000000) hwi hi30 (by norm_num)
  have hZ := iadd (58888051901/2000000000) (30019781709/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1174280333/10000000000) (-30869437/312500000) hwi hr30 (by norm_num)
  have g4 := imul_nx (33594758659/2500000000) (13964697389/1000000000) hw hi30 (by norm_num)
  have hZI := isub (-140821254223/10000000000) (-6768342831/500000000) g3 g4 (by norm_num)
  have hPR2 : (4277921577/5000000000) ≤ PRe2 30 σ t ∧ PRe2 30 σ t ≤ (22098583967/10000000000) := PRe2_encl 30 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-7121589/2500000000) ≤ PIm2 30 σ t ∧ PIm2 30 σ t ≤ (13607782963/10000000000) := PIm2_encl 30 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4277921577/5000000000)^2 ≤ PRe2 30 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 30 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 30 σ t (67/128) (135/256) (114553/8192) (353549/2097152) (4277921577/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp30.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (135/256)) (h3 : (114553/8192) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114553/8192) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-121/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp185 rp186 h1 h2
  have hx2r : (39701044487288365371/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (39701044487288365371/4096000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3575069/1048576) (3577571/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6985/2048) (1251/1048576) (by norm_num) hx2
  have hc2r : (-96434049/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4818527691/5000000000) := cos_encl2 _ (6985/2048) (isub (-96434049/100000000) (-4818527691/5000000000) (imul_py (-2410058393/2500000000) (-964022671/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-3097/9765625) (3097/9765625) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2669676691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1323336151/5000000000) := sin_encl2 _ (6985/2048) (iadd (-2669676691/10000000000) (-1323336151/5000000000) (imul_py (-2658175443/10000000000) (-53163471/200000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-179707/156250000) (179707/156250000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-96434049/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4818527691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2669676691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1323336151/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6709035673/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1337297261/2000000000) := imul_px (-6709035673/10000000000) (-1337297261/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-928663493/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-918171443/5000000000) := imul_px (-928663493/5000000000) (-918171443/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3290964327/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (662702739/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-928663493/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-918171443/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp188 rp189 h1 h2
  have hx3r : (62924666751845620717/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (62924666751845620717/4096000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (366475/131072) (366965/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2865/1024) (245/131072) (by norm_num) hx3
  have hc3r : (-2355326021/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9408688779/10000000000) := cos_encl2 _ (2865/1024) (isub (-2355326021/2500000000) (-9408688779/10000000000) (imul_py (-588437791/625000000) (-9414988207/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-1574857/2500000000) (1574857/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3352512381/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (846928839/2500000000) := sin_encl2 _ (2865/1024) (iadd (3352512381/10000000000) (846928839/2500000000) (imul_nn (842527731/2500000000) (3370116813/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-17598543/10000000000) (17598543/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2355326021/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9408688779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3352512381/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (846928839/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5301124407/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5271352893/10000000000) := imul_px (-5301124407/10000000000) (-5271352893/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (939146583/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1906179909/10000000000) := imul_nn (939146583/5000000000) (1906179909/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-25127001/125000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-978919599/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1048309/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (69837023/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp191 rp192 h1 h2
  have hx4r : (79402088974629997887/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (79402088974629997887/4096000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (140435/262144) (141677/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (551/1024) (621/262144) (by norm_num) hx4
  have hc4r : (8574747291/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (343962103/400000000) := cos_encl2 _ (551/1024) (isub (8574747291/10000000000) (343962103/400000000) (imul_nn (1717377577/2000000000) (8586911981/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-6070297/5000000000) (6070297/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5104577279/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5145275197/10000000000) := sin_encl2 _ (551/1024) (iadd (5104577279/10000000000) (5145275197/10000000000) (imul_nn (5124919047/10000000000) (5124933429/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2542721/1250000000) (2542721/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8574747291/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (343962103/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5104577279/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5145275197/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4127894701/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2081037727/5000000000) := imul_nn (4127894701/10000000000) (2081037727/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2457350261/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (124519669/500000000) := imul_nn (2457350261/10000000000) (124519669/500000000) hp4 hs4 (by norm_num)
  have hS4 : (2117734621/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (68882383/312500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2478316441/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2560230403/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp194 rp195 h1 h2
  have hx5r : (184365941182956579351/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (184365941182956579351/8192000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3833617/1048576) (3839215/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7493/2048) (2799/1048576) (by norm_num) hx5
  have hc5r : (-4352883553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2169835969/2500000000) := cos_encl2 _ (7493/2048) (isub (-4352883553/5000000000) (-2169835969/2500000000) (imul_py (-271642843/312500000) (-4346270003/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-1319613/1000000000) (1319613/1000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4966806301/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920381929/10000000000) := sin_encl2 _ (7493/2048) (iadd (-4966806301/10000000000) (-4920381929/10000000000) (imul_py (-2471801461/5000000000) (-1235896327/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-23203379/10000000000) (23203379/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4352883553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2169835969/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4966806301/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4920381929/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3749212771/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3714405093/10000000000) := imul_px (-3749212771/10000000000) (-3714405093/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-267374681/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-526430683/2500000000) := imul_px (-267374681/1250000000) (-526430683/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-32629563/200000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1510168837/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (339318993/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (454507671/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp197 rp198 h1 h2
  have hx6r : (205251422478374391913/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (205251422478374391913/8192000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6506973/1048576) (6513187/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12715/2048) (3107/1048576) (by norm_num) hx6
  have hc6r : (62311661/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987165803/5000000000) := cos_encl2 _ (12715/2048) (isub (62311661/62500000) (4987165803/5000000000) (imul_nn (4986038397/5000000000) (2493030143/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-1105517/5000000000) (1105517/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-775745961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-358323289/5000000000) := sin_encl2 _ (12715/2048) (iadd (-775745961/10000000000) (-358323289/5000000000) (imul_py (-186549477/2500000000) (-746194631/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-29548053/10000000000) (29548053/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (62311661/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4987165803/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-775745961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-358323289/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3875573333/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3904544731/10000000000) := imul_nn (3875573333/10000000000) (3904544731/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-303672961/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-278581119/10000000000) := imul_px (-303672961/10000000000) (-278581119/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2244095183/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1197187947/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2227877/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21990819/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp200 rp201 h1 h2
  have hx7r : (222909845304626277587/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (222909845304626277587/8192000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1089343/524288) (1092801/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2131/1024) (1729/524288) (by norm_num) hx7
  have hc7r : (-2456402197/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1213805829/2500000000) := cos_encl2 _ (2131/1024) (isub (-2456402197/5000000000) (-1213805829/2500000000) (imul_py (-976805427/2000000000) (-195360023/400000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-28777259/10000000000) (28777259/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8710029503/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8742290101/10000000000) := sin_encl2 _ (2131/1024) (iadd (8710029503/10000000000) (8742290101/10000000000) (imul_nn (2181534019/2500000000) (1090772941/1250000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-16106573/10000000000) (16106573/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2456402197/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1213805829/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8710029503/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8742290101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1774081691/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1740010397/10000000000) := imul_px (-1774081691/10000000000) (-1740010397/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1560746119/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (789240501/2500000000) := imul_nn (1560746119/5000000000) (789240501/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (117503373/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (654365497/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (315713827/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (833222139/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp203 rp204 h1 h2
  have hx8r : (238206266923943146253/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (238206266923943146253/8192000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4136809/1048576) (4144279/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8087/2048) (3735/1048576) (by norm_num) hx8
  have hc8r : (-1388283003/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3444957053/5000000000) := cos_encl2 _ (8087/2048) (isub (-1388283003/2000000000) (-3444957053/5000000000) (imul_py (-6915686497/10000000000) (-27014229/39062500) pt18.1 hd8.1 (by norm_num)) (imul_nx (-12864259/5000000000) (12864259/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7247740877/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7198428067/10000000000) := sin_encl2 _ (8087/2048) (iadd (-7247740877/10000000000) (-7198428067/10000000000) (imul_py (-902888423/1250000000) (-180576539/250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-24633493/10000000000) (24633493/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1388283003/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3444957053/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7247740877/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7198428067/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2337421593/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2301308047/10000000000) := imul_px (-2337421593/10000000000) (-2301308047/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1220286209/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1202177573/5000000000) := imul_px (-1220286209/5000000000) (-1202177573/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1867408101/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-32938851/200000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (179141463/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (92853341/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp206 rp207 h1 h2
  have hx9r : (62924666751872197013/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (62924666751872197013/2048000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (366475/65536) (366965/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (2865/512) (245/65536) (by norm_num) hx9
  have hc9r : (7704684869/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (484511637/625000000) := cos_encl2 _ (2865/512) (isub (7704684869/10000000000) (484511637/625000000) (imul_nn (7728408527/10000000000) (3864231267/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-11861829/5000000000) (11861829/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6374825207/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6316996641/10000000000) := sin_encl2 _ (2865/512) (iadd (-6374825207/10000000000) (-6316996641/10000000000) (imul_py (-6345933097/10000000000) (-6345888751/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-2889211/1000000000) (2889211/1000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7704684869/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (484511637/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6374825207/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6316996641/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2418470683/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (98174359/400000000) := imul_nn (2418470683/10000000000) (98174359/400000000) hp9 hc9 (by norm_num)
  have hi9 : (-2018283497/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1982880733/10000000000) := imul_px (-2018283497/10000000000) (-1982880733/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (275531291/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (32296657/400000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-260343529/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1054347323/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp209 rp210 h1 h2
  have hx10r : (26376803015763972983/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (26376803015763972983/819200000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (820317/1048576) (828323/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (805/1024) (4003/1048576) (by norm_num) hx10
  have hc10r : (7038805623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7092885189/10000000000) := cos_encl2 _ (805/1024) (isub (7038805623/10000000000) (7092885189/10000000000) (imul_nn (7065819661/10000000000) (7065871151/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-13507019/5000000000) (13507019/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7049234717/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (887904379/1250000000) := sin_encl2 _ (805/1024) (iadd (7049234717/10000000000) (887904379/1250000000) (imul_nn (1769052273/2500000000) (7076260657/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-43159/16000000) (43159/16000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7038805623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7092885189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7049234717/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (887904379/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2090041889/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (8500523/40000000) := imul_nn (2090041889/10000000000) (8500523/40000000) hp10 hc10 (by norm_num)
  have hi10 : (1046569307/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (66507241/312500000) := imul_nn (1046569307/5000000000) (66507241/312500000) hp10 hs10 (by norm_num)
  have hS10 : (2641104471/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (117301887/400000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (791420969/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1073884389/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp212 rp213 h1 h2
  have hx11r : (137343048592382228501/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (137343048592382228501/4096000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1108915/524288) (1113165/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1085/512) (2125/524288) (by norm_num) hx11
  have hc11r : (-327958669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2589059107/5000000000) := cos_encl2 _ (1085/512) (isub (-327958669/625000000) (-2589059107/5000000000) (imul_py (-1303187467/2500000000) (-104254141/200000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-8647209/2500000000) (8647209/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (266021553/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4277507777/5000000000) := sin_encl2 _ (1085/512) (iadd (266021553/312500000) (4277507777/5000000000) (imul_nn (1066727197/1250000000) (4266943837/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-528197/250000000) (528197/250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-327958669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2589059107/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (266021553/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4277507777/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1495668381/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-365544143/2500000000) := imul_px (-1495668381/10000000000) (-365544143/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2403779699/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1219233881/5000000000) := imul_nn (2403779699/10000000000) (1219233881/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (114543609/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1470370603/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (798800167/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3512352151/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp215 rp216 h1 h2
  have hx12r : (284653511453057427839/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (284653511453057427839/8192000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3493659/1048576) (3502309/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (427/128) (4325/1048576) (by norm_num) hx12
  have hc12r : (-4909854861/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9803694933/10000000000) := cos_encl2 _ (427/128) (isub (-4909854861/5000000000) (-9803694933/10000000000) (imul_py (-9811744059/10000000000) (-2452915149/2500000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-7965663/10000000000) (7965663/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-492926873/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1890751211/10000000000) := sin_encl2 _ (427/128) (iadd (-492926873/2500000000) (-1890751211/10000000000) (imul_py (-965618783/5000000000) (-1931221137/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-20234963/5000000000) (20234963/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4909854861/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9803694933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-492926873/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1890751211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2674329593/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-264417447/1000000000) := imul_px (-2674329593/10000000000) (-264417447/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (-134245203/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-509958349/10000000000) := imul_px (-134245203/2500000000) (-509958349/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1528893503/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1173803867/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (166138741/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1501196901/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp218 rp219 h1 h2
  have hx13r : (293822643745183997247/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (293822643745183997247/8192000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1166827/262144) (1169173/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (9125/2048) (1173/262144) (by norm_num) hx13
  have hc13r : (-1291682537/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496782033/10000000000) := cos_encl2 _ (9125/2048) (isub (-1291682537/5000000000) (-2496782033/10000000000) (imul_py (-2540086269/10000000000) (-1270030419/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-8655761/2000000000) (8655761/2000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9683385501/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9660556727/10000000000) := sin_encl2 _ (9125/2048) (iadd (-9683385501/10000000000) (-9660556727/10000000000) (imul_py (-9672019529/10000000000) (-9671922699/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2841493/2500000000) (2841493/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1291682537/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2496782033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9683385501/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9660556727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-337346611/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-64557883/1000000000) := imul_px (-337346611/5000000000) (-64557883/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1264496959/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2497875599/10000000000) := imul_px (-1264496959/5000000000) (-2497875599/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-88143469/400000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1819382697/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (64612969/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (504518203/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2085865/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp221 rp222 h1 h2
  have hx14r : (3778899178491364987/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (3778899178491364987/102400000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5753859/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11247/2048) (4605/1048576) (by norm_num) hx14
  have hc14r : (3498289431/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3529565593/5000000000) := cos_encl2 _ (11247/2048) (isub (3498289431/5000000000) (3529565593/5000000000) (imul_nn (7027821137/10000000000) (7027888911/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-1249691/400000000) (1249691/400000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1786212203/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3541525933/5000000000) := sin_encl2 _ (11247/2048) (iadd (-1786212203/2500000000) (-3541525933/5000000000) (imul_py (-7113984641/10000000000) (-7113916037/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-30864171/10000000000) (30864171/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3498289431/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3529565593/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1786212203/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3541525933/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1739730711/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (110842201/625000000) := imul_nn (1739730711/10000000000) (110842201/625000000) hp14 hc14 (by norm_num)
  have hi14 : (-1795010173/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-440308153/2500000000) := imul_px (-1795010173/10000000000) (-440308153/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-231928007/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-45907481/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-333156847/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1256714409/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2011339/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp224 rp225 h1 h2
  have hx15r : (310215274686753896863/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (310215274686753896863/8192000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (176981/1048576) (186539/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (355/2048) (4779/1048576) (by norm_num) hx15
  have hc15r : (984217933/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1232250367/1250000000) := cos_encl2 _ (355/2048) (isub (984217933/1000000000) (1232250367/1250000000) (imul_nn (9850039981/10000000000) (1970028457/2000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-7860651/10000000000) (7860651/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (26247187/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (221203011/1250000000) := sin_encl2 _ (355/2048) (iadd (26247187/156250000) (221203011/1250000000) (imul_nn (1724713071/10000000000) (344946197/2000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-44893103/10000000000) (44893103/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (984217933/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1232250367/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (26247187/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (221203011/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (147491389/625000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (597198849/2500000000) := imul_nn (147491389/625000000) (597198849/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (201385463/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (8576321/200000000) := imul_nn (201385463/5000000000) (8576321/200000000) hp15 hs15 (by norm_num)
  have hS15 : (189600621/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (468577583/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1263013309/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-827898359/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1944037/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp227 rp228 h1 h2
  have hx16r : (158804177949313033813/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (158804177949313033813/4096000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1123481/1048576) (1133415/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (551/512) (4967/1048576) (by norm_num) hx16
  have hc16r : (1176316631/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4788703161/10000000000) := cos_encl2 _ (551/512) (isub (1176316631/2500000000) (4788703161/10000000000) (imul_nn (4746958213/10000000000) (296688217/625000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-41691689/10000000000) (41691689/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (548680349/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2205989143/2500000000) := sin_encl2 _ (551/512) (iadd (548680349/625000000) (2205989143/2500000000) (imul_nn (1760274341/2000000000) (8801470451/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-22486121/10000000000) (22486121/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1176316631/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4788703161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (548680349/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2205989143/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1090432669/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1121854801/10000000000) := imul_nn (1090432669/10000000000) (1121854801/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (508620691/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2067198093/10000000000) := imul_nn (508620691/2500000000) (2067198093/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2986438879/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (866185679/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (154293891/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (619649867/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1882869/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp230 rp231 h1 h2
  have hx17r : (81138272050391007907/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (81138272050391007907/2048000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (503087/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (985/512) (1233/262144) (by norm_num) hx17
  have hc17r : (-3501576657/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3413269411/10000000000) := cos_encl2 _ (985/512) (isub (-3501576657/10000000000) (-3413269411/10000000000) (imul_py (-3457442157/10000000000) (-3457403911/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-88269/20000000) (88269/20000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9366922053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4699775079/5000000000) := sin_encl2 _ (985/512) (iadd (9366922053/10000000000) (4699775079/5000000000) (imul_nn (586449013/625000000) (9383288003/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-3252431/2000000000) (3252431/2000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3501576657/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3413269411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9366922053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4699775079/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-397347759/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-766127009/10000000000) := imul_px (-397347759/5000000000) (-766127009/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1051228473/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2133261989/10000000000) := imul_nn (1051228473/5000000000) (2133261989/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2191743361/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2698615707/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2873926401/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3372561723/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (913481/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp233 rp234 h1 h2
  have hx18r : (41387594497771449359/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (827946990049612837/20480000000000000) := imul_nn (41387594497771449359/1024000000000000000) (827946990049612837/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2850337/1048576) (2860511/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5577/2048) (5087/1048576) (by norm_num) hx18
  have hc18r : (-9156919433/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9117385739/10000000000) := cos_encl2 _ (5577/2048) (isub (-9156919433/10000000000) (-9117385739/10000000000) (imul_py (-9137206349/10000000000) (-9137098823/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-4928271/2500000000) (4928271/2500000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4019054077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (410775731/1000000000) := sin_encl2 _ (5577/2048) (iadd (4019054077/10000000000) (410775731/1000000000) (imul_nn (507922723/1250000000) (4063429603/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-44327707/10000000000) (44327707/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9156919433/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9117385739/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4019054077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (410775731/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-2016939863/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1985683117/10000000000) := imul_px (-2016939863/10000000000) (-1985683117/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (875313171/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (904791129/10000000000) := imul_nn (875313171/10000000000) (904791129/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (87401749/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (71293259/1000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (937309893/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1069338213/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1775607/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (898075/4194304) := rpow_mid 19 (by norm_num) rp236 rp237 h1 h2
  have hx19r : (337294318380345406947/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2108586363956208493/51200000000000000) := imul_nn (337294318380345406947/8192000000000000000) (2108586363956208493/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (910821/262144) (913435/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3563/1024) (1307/262144) (by norm_num) hx19
  have hc19r : (-9451058901/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2354471277/2500000000) := cos_encl2 _ (3563/1024) (isub (-9451058901/10000000000) (-2354471277/2500000000) (imul_py (-9434530637/10000000000) (-2358603343/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-2066033/1250000000) (2066033/1250000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3362100109/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1633990681/5000000000) := sin_encl2 _ (3563/1024) (iadd (-3362100109/10000000000) (-1633990681/5000000000) (imul_py (-1657530669/5000000000) (-3315020133/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-47038771/10000000000) (47038771/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9451058901/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2354471277/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3362100109/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1633990681/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2023639613/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-19934729/100000000) := imul_px (-2023639613/10000000000) (-19934729/100000000) hp19 hc19 (by norm_num)
  have hi19 : (-719885363/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-691729853/10000000000) := imul_px (-719885363/10000000000) (-691729853/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-369767223/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-128054031/1000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3029354209/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3585622999/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (864111/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1748567/8388608) := rpow_mid 20 (by norm_num) rp239 rp240 h1 h2
  have hx20r : (343170119132322422097/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (17162550195195947623/409600000000000000) := imul_nn (343170119132322422097/8192000000000000000) (17162550195195947623/409600000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2197693/524288) (2202947/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8595/2048) (2627/524288) (by norm_num) hx20
  have hc20r : (-198970497/400000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2443508437/5000000000) := cos_encl2 _ (8595/2048) (isub (-198970497/400000000) (-2443508437/5000000000) (imul_py (-2465335299/5000000000) (-4930608701/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-43591827/10000000000) (43591827/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1744923743/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8675098217/10000000000) := sin_encl2 _ (8595/2048) (iadd (-1744923743/2000000000) (-8675098217/10000000000) (imul_py (-543744567/625000000) (-434990193/500000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-24705643/10000000000) (24705643/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-198970497/400000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2443508437/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1744923743/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8675098217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-103686227/1000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1006823787/10000000000) := imul_px (-103686227/1000000000) (-1006823787/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-909303449/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1787244747/10000000000) := imul_px (-909303449/5000000000) (-1787244747/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-577139677/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2287364097/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1210747311/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (449594563/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3368647/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3408953/16777216) := rpow_mid 21 (by norm_num) rp242 rp243 h1 h2
  have hx21r : (348759178808423365993/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (109012931535766433/2560000000000000) := imul_nn (348759178808423365993/8192000000000000000) (109012931535766433/2560000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2555243/524288) (2560661/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (1249/256) (2709/524288) (by norm_num) hx21
  have hc21r : (803255269/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (341688683/2000000000) := cos_encl2 _ (1249/256) (isub (803255269/5000000000) (341688683/2000000000) (imul_nn (1657465913/10000000000) (41437201/250000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-407643/80000000) (407643/80000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-616890269/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9852984151/10000000000) := sin_encl2 _ (1249/256) (iadd (-616890269/625000000) (-9852984151/10000000000) (imul_py (-197233601/200000000) (-1972309681/2000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-4282127/5000000000) (4282127/5000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (803255269/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (341688683/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-616890269/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9852984151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (322566443/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (347137649/10000000000) := imul_nn (322566443/10000000000) (347137649/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-100276467/500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-395670241/2000000000) := imul_px (-100276467/500000000) (-395670241/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1281565971/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-121264153/625000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-794782029/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-179972953/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (821753/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3326947/16777216) := rpow_mid 22 (by norm_num) rp245 rp246 h1 h2
  have hx22r : (354088186159447149269/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (17708582215294931277/409600000000000000) := imul_nn (354088186159447149269/8192000000000000000) (17708582215294931277/409600000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5792899/1048576) (5803901/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11325/2048) (5501/1048576) (by norm_num) hx22
  have hc22r : (1451535827/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7329559879/10000000000) := cos_encl2 _ (11325/2048) (isub (1451535827/2000000000) (7329559879/10000000000) (imul_nn (3646784661/5000000000) (1823417423/2500000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-35890187/10000000000) (35890187/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1719872613/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1700717189/2500000000) := sin_encl2 _ (11325/2048) (iadd (-1719872613/2500000000) (-1700717189/2500000000) (imul_py (-1710306669/2500000000) (-1710283133/2500000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-1195743/312500000) (1195743/312500000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1451535827/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7329559879/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1719872613/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1700717189/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1421933079/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (363365669/2500000000) := imul_nn (1421933079/10000000000) (363365669/2500000000) hp22 hc22 (by norm_num)
  have hi22 : (-341053309/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1332826091/10000000000) := imul_px (-341053309/2500000000) (-1332826091/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1141198863/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-121690943/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-431799053/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-378199761/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (401357/2097152) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1625215/8388608) := rpow_mid 23 (by norm_num) rp248 rp249 h1 h2
  have hx23r : (179590134458611890959/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (17963246363063239263/409600000000000000) := imul_nn (179590134458611890959/4096000000000000000) (17963246363063239263/409600000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3222343/524288) (3227833/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (6299/1024) (2745/524288) (by norm_num) hx23
  have hc23r : (4953114089/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4960063621/5000000000) := cos_encl2 _ (6299/1024) (isub (4953114089/5000000000) (4960063621/5000000000) (imul_nn (9913109773/10000000000) (9913245647/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-1376319/2000000000) (1376319/2000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1366269559/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1262446537/10000000000) := sin_encl2 _ (6299/1024) (iadd (-1366269559/10000000000) (-1262446537/10000000000) (imul_py (-82147941/625000000) (-16429363/125000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-51902503/10000000000) (51902503/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4953114089/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4960063621/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1366269559/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1262446537/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (47396827/250000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (38438653/200000000) := imul_nn (47396827/250000000) (38438653/200000000) hp23 hc23 (by norm_num)
  have hi23 : (-33087757/1250000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-15100591/625000000) := imul_px (-33087757/1250000000) (-15100591/625000000) hp23 hs23 (by norm_num)
  have hS23 : (754674217/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (717584439/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2423697321/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-3508817/20000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (784899/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (794705/4194304) := rpow_mid 24 (by norm_num) rp251 rp252 h1 h2
  have hx24r : (364055600427740005553/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (18207070394068521547/409600000000000000) := imul_nn (364055600427740005553/8192000000000000000) (18207070394068521547/409600000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (240165/524288) (245723/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (949/2048) (2779/524288) (by norm_num) hx24
  have hc24r : (8921655683/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4484582589/5000000000) := cos_encl2 _ (949/2048) (isub (8921655683/10000000000) (4484582589/5000000000) (imul_nn (4472673799/5000000000) (8945473263/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-4738383/2000000000) (4738383/2000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (552781747/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4517148121/10000000000) := sin_encl2 _ (949/2048) (iadd (552781747/1250000000) (4517148121/10000000000) (imul_nn (4469669653/10000000000) (1117433111/2500000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-47415677/10000000000) (47415677/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (8921655683/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4484582589/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (552781747/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4517148121/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1669549613/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (106213099/625000000) := imul_nn (1669549613/10000000000) (106213099/625000000) hp24 hc24 (by norm_num)
  have hi24 : (165511261/2000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (855875063/10000000000) := imul_nn (165511261/2000000000) (855875063/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (242422383/1000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1567289231/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-199517627/1250000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-898533437/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (768183/4194304) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (48619/262144) := rpow_mid 25 (by norm_num) rp254 rp255 h1 h2
  have hx25r : (46091485295752347071/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (18440939600675068171/409600000000000000) := imul_nn (46091485295752347071/1024000000000000000) (18440939600675068171/409600000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (539399/524288) (545017/524288) hx25r (by norm_num)
  have hd25 := dtrig _ (1059/1024) (2809/524288) (by norm_num) hx25
  have hc25r : (5066191033/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1289589481/2500000000) := cos_encl2 _ (1059/1024) (isub (5066191033/10000000000) (1289589481/2500000000) (imul_nn (511223779/1000000000) (5112311167/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-46046757/10000000000) (46046757/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (2141729741/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8621823211/10000000000) := sin_encl2 _ (1059/1024) (iadd (2141729741/2500000000) (8621823211/10000000000) (imul_nn (859430941/1000000000) (1718886553/2000000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-13695223/5000000000) (13695223/5000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (5066191033/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (1289589481/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (2141729741/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8621823211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (231967081/2500000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (239175991/2500000000) := imul_nn (231967081/2500000000) (239175991/2500000000) hp25 hc25 (by norm_num)
  have hi25 : (392255873/2500000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (199882709/1250000000) := imul_nn (392255873/2500000000) (199882709/1250000000) hp25 hs25 (by norm_num)
  have hS25 : (1676046077/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (2045641213/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-6779381/2500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (140105647/2000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (376229/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3048387/16777216) := rpow_mid 26 (by norm_num) rp257 rp258 h1 h2
  have hx26r : (373224732719866574961/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (18665635066330220749/409600000000000000) := imul_nn (373224732719866574961/8192000000000000000) (18665635066330220749/409600000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1653529/1048576) (1665255/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3241/2048) (5863/1048576) (by norm_num) hx26
  have hc26r : (-173139443/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-61317443/10000000000) := cos_encl2 _ (3241/2048) (isub (-173139443/10000000000) (-61317443/10000000000) (imul_py (-1465367/125000000) (-58613763/5000000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-55910083/10000000000) (55910083/10000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (156226579/156250000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9999968317/10000000000) := sin_encl2 _ (3241/2048) (iadd (156226579/156250000) (9999968317/10000000000) (imul_nn (2499789133/2500000000) (9999312841/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-163869/2500000000) (163869/2500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-173139443/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-61317443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (156226579/156250000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9999968317/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-6291819/2000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-11000347/10000000000) := imul_px (-6291819/2000000000) (-11000347/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (1793730761/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (908487243/5000000000) := imul_nn (1793730761/10000000000) (908487243/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (3320633059/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4080282079/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1766613237/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2517502721/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1475261/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (1494379/8388608) := rpow_mid 27 (by norm_num) rp260 rp261 h1 h2
  have hx27r : (47193500063910705919/1024000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (18881849405343956941/409600000000000000) := imul_nn (47193500063910705919/1024000000000000000) (18881849405343956941/409600000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2206965/1048576) (2218763/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (2161/1024) (5899/1048576) (by norm_num) hx27
  have hc27r : (-5185809817/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5089198137/10000000000) := cos_encl2 _ (2161/1024) (isub (-5185809817/10000000000) (-5089198137/10000000000) (imul_py (-5137544627/10000000000) (-5137463327/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_px (-4826519/1000000000) (4826519/1000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8550334481/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (67252149/78125000) := sin_encl2 _ (2161/1024) (iadd (8550334481/10000000000) (67252149/78125000) (imul_nn (4289618447/5000000000) (8579372659/10000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-28902413/10000000000) (28902413/10000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-5185809817/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-5089198137/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8550334481/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (67252149/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-923820173/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-223752723/2500000000) := imul_px (-923820173/10000000000) (-223752723/2500000000) hp27 hc27 (by norm_num)
  have hi27 : (1503702997/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (76675567/500000000) := imul_nn (1503702997/10000000000) (76675567/500000000) hp27 hs27 (by norm_num)
  have hS27 : (1198406443/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3185271187/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (1635158117/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4051014061/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2894475/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1466201/8388608) := rpow_mid 28 (by norm_num) rp263 rp264 h1 h2
  have hx28r : (190857011626995888337/4096000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2386274954849862477/51200000000000000) := imul_nn (190857011626995888337/4096000000000000000) (2386274954849862477/51200000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (685149/262144) (688035/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (1341/512) (1443/262144) (by norm_num) hx28
  have hc28r : (-4346725217/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2159595607/2500000000) := cos_encl2 _ (1341/512) (isub (-4346725217/5000000000) (-2159595607/2500000000) (imul_py (-4332991039/5000000000) (-270807837/312500000) pt78.1 hd28.1 (by norm_num)) (imul_px (-6867089/2500000000) (6867089/2500000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (1235571789/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5037768431/10000000000) := sin_encl2 _ (1341/512) (iadd (1235571789/2500000000) (5037768431/10000000000) (imul_nn (623748749/1250000000) (998013119/2000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-11925709/2500000000) (11925709/2500000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-4346725217/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2159595607/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (1235571789/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (5037768431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-759741409/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1490329621/10000000000) := imul_px (-759741409/5000000000) (-1490329621/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (852663911/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (176105049/2000000000) := imul_nn (852663911/10000000000) (176105049/2000000000) hp28 hs28 (by norm_num)
  have hS28 : (219332517/2500000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (847470783/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (824596029/2000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (2465769653/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2841405/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (2879031/16777216) := rpow_mid 29 (by norm_num) rp293 rp294 h1 h2
  have hx29r : (48216729901541523623/1024000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (154329902479981371/3276800000000000) := imul_nn (48216729901541523623/1024000000000000000) (154329902479981371/3276800000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (1627529/524288) (1633399/524288) hx29r (by norm_num)
  have hd29 := dtrig _ (6369/2048) (2935/524288) (by norm_num) hx29
  have hc29r : (-9996742591/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9993034109/10000000000) := cos_encl2 _ (6369/2048) (isub (-9996742591/10000000000) (-9993034109/10000000000) (imul_py (-9994966657/10000000000) (-9994810043/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_px (-887967/5000000000) (887967/5000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (261283009/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (373192993/10000000000) := sin_encl2 _ (6369/2048) (iadd (261283009/10000000000) (373192993/10000000000) (imul_nn (63447103/2000000000) (317240487/10000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-27976253/5000000000) (27976253/5000000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-9996742591/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9993034109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (261283009/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (373192993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-857738609/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1692429607/10000000000) := imul_px (-857738609/5000000000) (-1692429607/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (22125567/5000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (64041269/10000000000) := imul_nn (22125567/5000000000) (64041269/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-16762943/200000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (2511959/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (4167231279/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (199823223/400000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (1395529/8388608) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (353549/2097152) := rpow_mid 30 (by norm_num) rp349 rp350 h1 h2
  have hx30r : (389617363661436474577/8192000000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (19485459799547653553/409600000000000000) := imul_nn (389617363661436474577/8192000000000000000) (19485459799547653553/409600000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (1876077/524288) (1882003/524288) hx30r (by norm_num)
  have hd30 := dtrig _ (1835/512) (2963/524288) (by norm_num) hx30
  have hc30r : (-9061497563/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4506482537/5000000000) := cos_encl2 _ (1835/512) (isub (-9061497563/10000000000) (-4506482537/5000000000) (imul_py (-225932587/250000000) (-9037159157/10000000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-24194083/10000000000) (24194083/10000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-4332095673/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4229879133/10000000000) := sin_encl2 _ (1835/512) (iadd (-4332095673/10000000000) (-4229879133/10000000000) (imul_py (-4281021587/10000000000) (-4280953219/10000000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-25537043/5000000000) (25537043/5000000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-9061497563/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-4506482537/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-4332095673/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-4229879133/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-152763529/1000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-299879411/2000000000) := imul_px (-152763529/1000000000) (-299879411/2000000000) hp30 hc30 (by norm_num)
  have hi30 : (-730327651/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-703682779/10000000000) := imul_px (-730327651/10000000000) (-703682779/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-59144561/250000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-187110637/1250000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (859225907/2500000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (1072974449/2500000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2743211/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (1390131/8388608) := rpow_mid 31 (by norm_num) rp351 rp352 h1 h2
  have hx31r : (393373536235278448047/8192000000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (614791021703142781/12800000000000000) := imul_nn (393373536235278448047/8192000000000000000) (614791021703142781/12800000000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (4232787/1048576) (4244909/1048576) hx31r (by norm_num)
  have hd31 := dtrig _ (8279/2048) (6061/1048576) (by norm_num) hx31
  have hc31r : (-39090329/62500000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-616372911/1000000000) := cos_encl2 _ (8279/2048) (isub (-39090329/62500000) (-616372911/1000000000) (imul_py (-6209142739/10000000000) (-6209039011/10000000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-45309901/10000000000) (45309901/10000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-984334371/1250000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-975345449/1250000000) := sin_encl2 _ (8279/2048) (iadd (-984334371/1250000000) (-975345449/1250000000) (imul_py (-1959696189/2500000000) (-1959663451/2500000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-8972553/2500000000) (8972553/2500000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-39090329/62500000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-616372911/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-984334371/1250000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-975345449/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-518233091/5000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-1007819741/10000000000) := imul_px (-518233091/5000000000) (-1007819741/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-652481901/5000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1275815183/10000000000) := imul_px (-652481901/5000000000) (-1275815183/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-1701124311/5000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-2504704837/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (1065969913/5000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (3016082613/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have e1 := imul_nx (236772879/2000000000) (1621384109/10000000000) hM hS31 (by norm_num)
  have e2 := imul_nn (14906012139/5000000000) (1687415751/400000000) hT hI31 (by norm_num)
  have e3 := icmul (-16065225821/5000000000) (-31242411971/10000000000) (((31:ℕ)):ℝ) (by positivity) hr31 (by norm_num)
  have hPR : (-1134562969/10000000000) ≤ PRe 31 σ t ∧ PRe 31 σ t ≤ (12564365913/10000000000) := iadd (-1134562969/10000000000) (12564365913/10000000000) (iadd (30995888673/10000000000) (10951694471/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-9517325369/2000000000) (-17512295727/5000000000) hT hS31 (by norm_num)
  have f2 := imul_py (-1437351871/10000000000) (-1007674683/10000000000) hM hI31 (by norm_num)
  have f3 := icmul (-20226938931/5000000000) (-39550270673/10000000000) (((31:ℕ)):ℝ) (by positivity) hi31 (by norm_num)
  have hPI : (-7028681489/10000000000) ≤ PIm 31 σ t ∧ PIm 31 σ t ≤ (6866638279/10000000000) := isub (-7028681489/10000000000) (6866638279/10000000000) (isub (-23289476081/5000000000) (-33587239583/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (67/128) ≤ σ ∧ σ ≤ (135/256) := ⟨h1, h2⟩
  have h2s : (3/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (476352299/10000000000) (98788183/2000000000) hM hr31 (by norm_num)
  have u2 := imul_px (-4563072279/2500000000) (-713615511/400000000) hT hi31 (by norm_num)
  have hY := iadd (-17775936817/10000000000) (-867322343/500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-14496862199/10000000000) (-880804251/625000000) hT hr31 (by norm_num)
  have v2 := imul_nx (30151101/500000000) (155474203/2500000000) hM hi31 (by norm_num)
  have hYI := isub (-15118759011/10000000000) (-3673972509/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-2513122559/10000000000) (-1237030029/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1958823454381/10000000000) (-978931258991/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3277387619/5000000000) (7649040223/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (98658624789/5000000000) (101512713349/5000000000) hw hr31 (by norm_num)
  have g2 := imul_px (-499086031/5000000000) (-52266761/625000000) hwi hi31 (by norm_num)
  have hZ := iadd (49079769379/2500000000) (101094579261/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-24774911/312500000) (-165150797/2500000000) hwi hr31 (by norm_num)
  have g4 := imul_nx (124893536333/5000000000) (31952421281/1250000000) hw hi31 (by norm_num)
  have hZI := isub (-1282060837/50000000) (-125223837927/5000000000) g3 g4 (by norm_num)
  have hPR2 : (2016599979/2500000000) ≤ PRe2 31 σ t ∧ PRe2 31 σ t ≤ (10997926783/5000000000) := PRe2_encl 31 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-370016491/10000000000) ≤ PIm2 31 σ t ∧ PIm2 31 σ t ≤ (2750554269/2000000000) := PIm2_encl 31 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2016599979/2500000000)^2 ≤ PRe2 31 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 31 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 31 σ t (67/128) (135/256) (28645/2048) (1390131/8388608) (2016599979/2500000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp31.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (135/256) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (57263/4096) ≤ t) (h4 : t ≤ (114553/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57263/4096) ≤ t ∧ t ≤ (114553/8192) := ⟨h3, h4⟩
  have hM : (-121/256) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11640555/16777216) := rpow_mid 2 (by norm_num) rp295 rp296 h1 h2
  have hx2r : (19845843500175409341/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39701044487392608601/4096000000000000000) := imul_nn (19845843500175409341/2048000000000000000) (39701044487392608601/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (111639/32768) (111721/32768) hx2r (by norm_num)
  have hd2 := dtrig _ (1745/512) (41/32768) (by norm_num) hx2
  have hc2r : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9643390463/10000000000) := cos_encl2 _ (1745/512) (isub (-2412497757/2500000000) (-9643390463/10000000000) (imul_py (-4823347261/5000000000) (-9646686969/10000000000) pt93.1 hd2.1 (by norm_num)) (imul_nx (-1648253/5000000000) (1648253/5000000000) pt93.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-262255961/1000000000) := sin_encl2 _ (1745/512) (iadd (-1323350981/5000000000) (-262255961/1000000000) (imul_py (-1317315909/5000000000) (-1317314877/5000000000) pt93.2 hd2.1 (by norm_num)) (imul_nx (-47149/39062500) (47149/39062500) pt93.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9643390463/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-262255961/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1673866083/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6672790237/10000000000) := imul_px (-1673866083/2500000000) (-6672790237/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-367272851/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-113418293/625000000) := imul_px (-367272851/2000000000) (-113418293/625000000) hp2 hs2 (by norm_num)
  have hS2 : (826133917/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3327209763/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-367272851/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-113418293/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9399681/16777216) := rpow_mid 3 (by norm_num) rp297 rp298 h1 h2
  have hx3r : (31454917742974306907/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125849333503899842447/8192000000000000000) := imul_nn (31454917742974306907/2048000000000000000) (125849333503899842447/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2928121/1048576) (2932231/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5723/2048) (2055/1048576) (by norm_num) hx3
  have hc3r : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9396744883/10000000000) := cos_encl2 _ (5723/2048) (isub (-1882019703/2000000000) (-9396744883/10000000000) (imul_py (-9403430729/10000000000) (-9403412669/10000000000) pt96.1 hd3.1 (by norm_num)) (imul_px (-3333893/5000000000) (3333893/5000000000) pt96.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (855176527/2500000000) := sin_encl2 _ (5723/2048) (iadd (3383841871/10000000000) (855176527/2500000000) (imul_nn (1701135361/5000000000) (3402277257/10000000000) pt96.2 hd3.1 (by norm_num)) (imul_nx (-18428851/10000000000) (18428851/10000000000) pt96.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9396744883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (855176527/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5272145523/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2621058213/5000000000) := imul_px (-5272145523/10000000000) (-2621058213/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (471931857/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1916500701/10000000000) := imul_nn (471931857/2500000000) (1916500701/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-393521971/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1914906663/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (51363173/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (101808013/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8076579/16777216) := rpow_mid 4 (by norm_num) rp299 rp300 h1 h2
  have hx4r : (39691687000377445977/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7940208897473435567/409600000000000000) := imul_nn (39691687000377445977/2048000000000000000) (7940208897473435567/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (556461/1048576) (561747/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (273/512) (2643/1048576) (by norm_num) hx4
  have hc4r : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8624645479/10000000000) := cos_encl2 _ (273/512) (isub (13758391/16000000) (8624645479/10000000000) (imul_nn (1076475781/1250000000) (4305916803/5000000000) pt99.1 hd4.1 (by norm_num)) (imul_px (-12811873/10000000000) (12811873/10000000000) pt99.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2552325437/5000000000) := sin_encl2 _ (273/512) (iadd (2530610709/5000000000) (2552325437/5000000000) (imul_nn (635366009/1250000000) (254147211/500000000) pt99.2 hd4.1 (by norm_num)) (imul_px (-10853327/5000000000) (10853327/5000000000) pt99.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8624645479/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2552325437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4117211309/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2075959163/5000000000) := imul_nn (4117211309/10000000000) (2075959163/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (48466407/200000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (614346803/2500000000) := imul_nn (48466407/200000000) (614346803/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (1074800727/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2237011663/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2474683523/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (102367809/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7179969/16777216) := rpow_mid 5 (by norm_num) rp301 rp302 h1 h2
  have hx5r : (92161243179660441921/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18436594118316540947/819200000000000000) := imul_nn (92161243179660441921/4096000000000000000) (18436594118316540947/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3827915/1048576) (3833653/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3741/1024) (2869/1048576) (by norm_num) hx5
  have hc5r : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8705567169/10000000000) := cos_encl2 _ (3741/1024) (isub (-8732396231/10000000000) (-8705567169/10000000000) (imul_py (-8718998019/10000000000) (-8718965381/10000000000) pt102.1 hd5.1 (by norm_num)) (imul_nx (-3349553/2500000000) (3349553/2500000000) pt102.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1218242229/2500000000) := sin_encl2 _ (3741/1024) (iadd (-4920699203/10000000000) (-1218242229/2500000000) (imul_py (-195873729/400000000) (-2448412447/5000000000) pt102.2 hd5.1 (by norm_num)) (imul_nx (-11927989/5000000000) (11927989/5000000000) pt102.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8705567169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1218242229/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3737111941/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-46278481/125000000) := imul_px (-3737111941/10000000000) (-46278481/125000000) hp5 hc5 (by norm_num)
  have hi5 : (-105292999/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-518090539/2500000000) := imul_px (-105292999/500000000) (-518090539/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-1587510487/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1465266817/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (368823543/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (486833069/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6521791/16777216) := rpow_mid 6 (by norm_num) rp303 rp304 h1 h2
  have hx6r : (102601522486352629823/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41050284495716667317/1638400000000000000) := imul_nn (102601522486352629823/4096000000000000000) (41050284495716667317/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6500795/1048576) (6507077/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12703/2048) (3141/1048576) (by norm_num) hx6
  have hc6r : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9969987379/10000000000) := cos_encl2 _ (12703/2048) (isub (4982561111/5000000000) (9969987379/10000000000) (imul_nn (249188311/250000000) (9967577161/10000000000) pt105.1 hd6.1 (by norm_num)) (imul_nx (-1205109/5000000000) (1205109/5000000000) pt105.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774753759/10000000000) := sin_encl2 _ (12703/2048) (iadd (-417236473/5000000000) (-774753759/10000000000) (imul_py (-402307579/5000000000) (-804611547/10000000000) pt105.2 hd6.1 (by norm_num)) (imul_px (-7464447/2500000000) (7464447/2500000000) pt105.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9969987379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-774753759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (192335579/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1937811791/5000000000) := imul_nn (192335579/500000000) (1937811791/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-40547983/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-29906851/1000000000) := imul_px (-40547983/1250000000) (-29906851/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (2259201093/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (482071353/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (44439679/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (187764559/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (93947/262144) := rpow_mid 7 (by norm_num) rp305 rp306 h1 h2
  have hx7r : (111428652865300904677/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55727461326208834203/2048000000000000000) := imul_nn (111428652865300904677/4096000000000000000) (55727461326208834203/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2172099/1048576) (2178877/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4249/2048) (3389/1048576) (by norm_num) hx7
  have hc7r : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4800210403/10000000000) := cos_encl2 _ (4249/2048) (isub (-2428420487/5000000000) (-4800210403/10000000000) (imul_py (-4828538299/10000000000) (-2414256539/5000000000) pt108.1 hd7.1 (by norm_num)) (imul_px (-1132107/400000000) (1132107/400000000) pt108.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8772615491/10000000000) := sin_encl2 _ (4249/2048) (iadd (4370679029/5000000000) (8772615491/10000000000) (imul_nn (1751392781/2000000000) (2189252411/2500000000) pt108.2 hd7.1 (by norm_num)) (imul_nx (-15605847/10000000000) (15605847/10000000000) pt108.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4800210403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8772615491/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-87029579/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-106704257/625000000) := imul_px (-87029579/500000000) (-106704257/625000000) hp7 hc7 (by norm_num)
  have hi7 : (3108997443/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3143924361/10000000000) := imul_nn (3108997443/10000000000) (3143924361/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (518609513/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (703088653/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1576718561/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (83292223/250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2801891/8388608) := rpow_mid 8 (by norm_num) rp307 rp308 h1 h2
  have hx8r : (119075061001158907963/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238206266924152320031/8192000000000000000) := imul_nn (119075061001158907963/4096000000000000000) (238206266924152320031/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4129623/1048576) (4137129/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8073/2048) (3753/1048576) (by norm_num) hx8
  have hc8r : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3469586961/5000000000) := cos_encl2 _ (8073/2048) (isub (-6990583943/10000000000) (-3469586961/5000000000) (imul_py (-6964901239/10000000000) (-3482428313/5000000000) pt111.1 hd8.1 (by norm_num)) (imul_nx (-1605169/625000000) (1605169/625000000) pt111.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1787672367/2500000000) := sin_encl2 _ (8073/2048) (iadd (-360029607/500000000) (-1787672367/2500000000) (imul_py (-1435132757/2000000000) (-7175617823/10000000000) pt111.2 hd8.1 (by norm_num)) (imul_nx (-4985671/2000000000) (4985671/2000000000) pt111.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3469586961/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1787672367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1167467489/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-459802183/2000000000) := imul_px (-1167467489/5000000000) (-459802183/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1202540059/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2369087923/10000000000) := imul_px (-1202540059/5000000000) (-2369087923/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-363265093/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-797961131/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (187089251/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (962600997/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1316577/4194304) := rpow_mid 9 (by norm_num) rp309 rp310 h1 h2
  have hx9r : (31454917742987591923/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251698667007698076383/8192000000000000000) := imul_nn (31454917742987591923/1024000000000000000) (251698667007698076383/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2927917/524288) (2931923/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11445/2048) (2003/524288) (by norm_num) hx9
  have hc9r : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7706236383/10000000000) := cos_encl2 _ (11445/2048) (isub (1531452173/2000000000) (7706236383/10000000000) (imul_nn (7681720593/10000000000) (1536355331/2000000000) pt114.1 hd9.1 (by norm_num)) (imul_nx (-1528733/625000000) (1528733/625000000) pt114.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3186486499/5000000000) := sin_encl2 _ (11445/2048) (iadd (-6431714939/10000000000) (-3186486499/5000000000) (imul_py (-6402367331/10000000000) (-3201160303/5000000000) pt114.2 hd9.1 (by norm_num)) (imul_px (-3668451/1250000000) (3668451/1250000000) pt114.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7706236383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3186486499/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2383042903/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1209479997/5000000000) := imul_nn (2383042903/10000000000) (1209479997/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2018892279/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1983355189/10000000000) := imul_px (-2018892279/10000000000) (-1983355189/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (283358719/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (205759433/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-50821411/400000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-63797137/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2490843/8388608) := rpow_mid 10 (by norm_num) rp311 rp312 h1 h2
  have hx10r : (13185293018006445793/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131884015078924566357/4096000000000000000) := imul_nn (13185293018006445793/409600000000000000) (131884015078924566357/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (811927/1048576) (820329/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (797/1024) (4201/1048576) (by norm_num) hx10
  have hc10r : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (142981329/200000000) := cos_encl2 _ (797/1024) (isub (1418550577/2000000000) (142981329/200000000) (imul_nn (1780220273/2500000000) (7120938243/10000000000) pt117.1 hd10.1 (by norm_num)) (imul_px (-28128207/10000000000) (28128207/10000000000) pt117.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7049372377/10000000000) := sin_encl2 _ (797/1024) (iadd (6992257577/10000000000) (7049372377/10000000000) (imul_nn (7020786803/10000000000) (7020843151/10000000000) pt117.2 hd10.1 (by norm_num)) (imul_px (-14264613/5000000000) (14264613/5000000000) pt117.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (142981329/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7049372377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2087202421/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (424556783/2000000000) := imul_nn (2087202421/10000000000) (424556783/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (2057629411/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2093181591/10000000000) := imul_nn (2057629411/10000000000) (2093181591/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2653919859/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2945821647/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (98386767/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1072427399/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4737489/16777216) := rpow_mid 11 (by norm_num) rp313 rp314 h1 h2
  have hx11r : (68655338503099731571/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274686097184973974439/8192000000000000000) := imul_nn (68655338503099731571/2048000000000000000) (274686097184973974439/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2209543/1048576) (2218233/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1081/512) (4345/1048576) (by norm_num) hx11
  have hc11r : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5110346621/10000000000) := cos_encl2 _ (1081/512) (isub (-5181450137/10000000000) (-5110346621/10000000000) (imul_py (-5145920469/10000000000) (-5145876289/10000000000) pt120.1 hd11.1 (by norm_num)) (imul_px (-8882417/2500000000) (8882417/2500000000) pt120.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8595674663/10000000000) := sin_encl2 _ (1081/512) (iadd (8552954593/10000000000) (8595674663/10000000000) (imul_nn (8574277821/10000000000) (1714870287/2000000000) pt120.2 hd11.1 (by norm_num)) (imul_nx (-5330807/2500000000) (5330807/2500000000) pt120.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5110346621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8595674663/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1463118973/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1429585907/10000000000) := imul_px (-1463118973/10000000000) (-1429585907/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (29907911/125000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2427215229/10000000000) := imul_nn (29907911/125000000) (2427215229/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (595400443/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (75811787/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (397465877/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (874910657/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2262511/8388608) := rpow_mid 12 (by norm_num) rp315 rp316 h1 h2
  have hx12r : (142293209486756588569/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284653511453267059829/8192000000000000000) := imul_nn (142293209486756588569/4096000000000000000) (284653511453267059829/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1742445/524288) (1746835/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6815/2048) (2195/524288) (by norm_num) hx12
  have hc12r : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1227450797/1250000000) := cos_encl2 _ (6815/2048) (isub (-9835180751/10000000000) (-1227450797/1250000000) (imul_py (-2456859157/2500000000) (-9827350499/10000000000) pt123.1 hd12.1 (by norm_num)) (imul_nx (-7744123/10000000000) (7744123/10000000000) pt123.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-180856677/1000000000) := sin_encl2 _ (6815/2048) (iadd (-189087067/1000000000) (-180856677/1000000000) (imul_py (-924863413/5000000000) (-924855307/5000000000) pt123.2 hd12.1 (by norm_num)) (imul_nx (-10285961/2500000000) (10285961/2500000000) pt123.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1227450797/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-180856677/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1326334753/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-524576437/2000000000) := imul_px (-1326334753/5000000000) (-524576437/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-509991133/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-96616043/2000000000) := imul_px (-509991133/10000000000) (-96616043/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-73093431/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-221329289/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2669735883/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3016562413/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4337995/16777216) := rpow_mid 13 (by norm_num) rp317 rp318 h1 h2
  have hx13r : (146876695056266280537/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29382264374539374379/819200000000000000) := imul_nn (146876695056266280537/4096000000000000000) (29382264374539374379/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4658249/1048576) (4667319/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9107/2048) (4535/1048576) (by norm_num) hx13
  have hc13r : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2583238023/10000000000) := cos_encl2 _ (9107/2048) (isub (-2666727527/10000000000) (-2583238023/10000000000) (imul_py (-2624995051/10000000000) (-2624970499/10000000000) pt126.1 hd13.1 (by norm_num)) (imul_nx (-10433119/2500000000) (10433119/2500000000) pt126.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9637878149/10000000000) := sin_encl2 _ (9107/2048) (iadd (-9660674147/10000000000) (-9637878149/10000000000) (imul_py (-9649321271/10000000000) (-385969241/400000000) pt126.2 hd13.1 (by norm_num)) (imul_nx (-2838219/2500000000) (2838219/2500000000) pt126.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2583238023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9637878149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-689521473/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-82659319/1250000000) := imul_px (-689521473/10000000000) (-82659319/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-62447721/250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2467168531/10000000000) := imul_px (-62447721/250000000) (-2467168531/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2151390093/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1767920997/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (171827043/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (274696941/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4171735/16777216) := rpow_mid 14 (by norm_num) rp319 rp320 h1 h2
  have hx14r : (1889004248321310077/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37788991784939882507/1024000000000000000) := imul_nn (1889004248321310077/51200000000000000) (37788991784939882507/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1436137/262144) (1438487/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11229/2048) (1175/262144) (by norm_num) hx14
  have hc14r : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3498627721/5000000000) := cos_encl2 _ (11229/2048) (isub (3466430313/5000000000) (3498627721/5000000000) (imul_nn (139300461/200000000) (3482546509/5000000000) pt129.1 hd14.1 (by norm_num)) (imul_nx (-4020303/1250000000) (4020303/1250000000) pt129.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-446511633/625000000) := sin_encl2 _ (11229/2048) (iadd (-225209283/312500000) (-446511633/625000000) (imul_py (-7175477633/10000000000) (-7175405551/10000000000) pt129.2 hd14.1 (by norm_num)) (imul_px (-31219423/10000000000) (31219423/10000000000) pt129.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3498627721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-446511633/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1706206811/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (217487629/1250000000) := imul_nn (1706206811/10000000000) (217487629/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-1791979691/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-879107463/5000000000) := imul_px (-1791979691/10000000000) (-879107463/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-222591641/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-5603993/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-202519081/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-302205261/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4022683/16777216) := rpow_mid 15 (by norm_num) rp321 rp322 h1 h2
  have hx15r : (155071078665662081273/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211778416745952627/32000000000000000) := imul_nn (155071078665662081273/4096000000000000000) (1211778416745952627/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (167807/1048576) (177281/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (337/2048) (4737/1048576) (by norm_num) hx15
  have hc15r : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4936160291/5000000000) := cos_encl2 _ (337/2048) (isub (394296783/400000000) (4936160291/5000000000) (imul_nn (4932409873/5000000000) (9864920411/10000000000) pt132.1 hd15.1 (by norm_num)) (imul_px (-7400171/10000000000) (7400171/10000000000) pt132.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (420664323/2500000000) := sin_encl2 _ (337/2048) (iadd (1593509929/10000000000) (420664323/2500000000) (imul_nn (409518813/2500000000) (1638091969/10000000000) pt132.2 hd15.1 (by norm_num)) (imul_px (-44565323/10000000000) (44565323/10000000000) pt132.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4936160291/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (420664323/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2338646063/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (147943259/625000000) := imul_nn (2338646063/10000000000) (147943259/625000000) hp15 hc15 (by norm_num)
  have hi15 : (378055909/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (201725867/5000000000) := imul_nn (378055909/10000000000) (201725867/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1893462781/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2339072179/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1242096739/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-80536931/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3888079/16777216) := rpow_mid 16 (by norm_num) rp323 rp324 h1 h2
  have hx16r : (79383374000781404723/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79402088974709039457/2048000000000000000) := imul_nn (79383374000781404723/2048000000000000000) (79402088974709039457/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1113899/1048576) (1123541/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2185/2048) (4821/1048576) (by norm_num) hx16
  have hc16r : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1217180567/2500000000) := cos_encl2 _ (2185/2048) (isub (4788147263/10000000000) (1217180567/2500000000) (imul_nn (150887789/312500000) (4828460283/10000000000) pt135.1 hd16.1 (by norm_num)) (imul_px (-8052397/2000000000) (8052397/2000000000) pt135.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8779252299/10000000000) := sin_encl2 _ (2185/2048) (iadd (4367380233/5000000000) (8779252299/10000000000) (imul_nn (1094620013/1250000000) (8757052661/10000000000) pt135.2 hd16.1 (by norm_num)) (imul_px (-11099819/5000000000) (11099819/5000000000) pt135.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1217180567/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8779252299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1097686821/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (70519659/625000000) := imul_nn (1097686821/10000000000) (70519659/625000000) hp16 hc16 (by norm_num)
  have hi16 : (1001225623/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2034570367/10000000000) := imul_nn (1001225623/5000000000) (2034570367/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1495574801/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3467386723/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (760354507/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1229201057/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3765743/16777216) := rpow_mid 17 (by norm_num) rp325 rp326 h1 h2
  have hx17r : (40559573930159317397/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324553088201774236383/8192000000000000000) := imul_nn (40559573930159317397/1024000000000000000) (324553088201774236383/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2002615/1048576) (2012489/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3921/2048) (4937/1048576) (by norm_num) hx17
  have hc17r : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-332587691/1000000000) := cos_encl2 _ (3921/2048) (isub (-3414570991/10000000000) (-332587691/1000000000) (imul_py (-3370242629/10000000000) (-421275659/1250000000) pt138.1 hd17.1 (by norm_num)) (imul_px (-22164181/5000000000) (22164181/5000000000) pt138.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (94308277/100000000) := sin_encl2 _ (3921/2048) (iadd (9398987181/10000000000) (94308277/100000000) (imul_nn (4707427631/5000000000) (9414959619/10000000000) pt138.2 hd17.1 (by norm_num)) (imul_nx (-15868081/10000000000) (15868081/10000000000) pt138.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-332587691/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (94308277/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-30656807/400000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-29531797/400000000) := imul_px (-30656807/400000000) (-29531797/400000000) hp17 hc17 (by norm_num)
  have hi17 : (417286913/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (211680373/1000000000) := imul_nn (417286913/2000000000) (211680373/1000000000) hp17 hs17 (by norm_num)
  have hS17 : (2224729427/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1364545899/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (177924317/625000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3346004787/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3653929/16777216) := rpow_mid 18 (by norm_num) rp327 rp328 h1 h2
  have hx18r : (20688919746544276489/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16555037799119095709/409600000000000000) := imul_nn (20688919746544276489/512000000000000000) (16555037799119095709/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2840519/1048576) (2850873/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2779/1024) (5177/1048576) (by norm_num) hx18
  have hc18r : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9078525443/10000000000) := cos_encl2 _ (2779/1024) (isub (-1823919069/2000000000) (-9078525443/10000000000) (imul_py (-2274778961/2500000000) (-568687809/625000000) pt141.1 hd18.1 (by norm_num)) (imul_px (-20479501/10000000000) (20479501/10000000000) pt141.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (167717857/400000000) := sin_encl2 _ (2779/1024) (iadd (1025762017/2500000000) (167717857/400000000) (imul_nn (32406031/78125000) (165920901/400000000) pt141.2 hd18.1 (by norm_num)) (imul_nx (-449239/100000000) (449239/100000000) pt141.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9078525443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (167717857/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-496541767/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1955021241/10000000000) := imul_px (-496541767/2500000000) (-1955021241/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (883573679/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (913186583/10000000000) := imul_nn (883573679/10000000000) (913186583/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (238562359/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (774070557/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3730362751/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (425919137/1000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3551219/16777216) := rpow_mid 19 (by norm_num) rp329 rp330 h1 h2
  have hx19r : (168607409263953969237/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42161789797569480101/1024000000000000000) := imul_nn (168607409263953969237/4096000000000000000) (42161789797569480101/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (908277/262144) (910859/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3553/1024) (1291/262144) (by norm_num) hx19
  have hc19r : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4725233841/5000000000) := cos_encl2 _ (3553/1024) (isub (-2370581329/2500000000) (-4725233841/5000000000) (imul_py (-4733226949/5000000000) (-94663391/100000000) pt144.1 hd19.1 (by norm_num)) (imul_nx (-7935709/5000000000) (7935709/5000000000) pt144.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-317611141/1000000000) := sin_encl2 _ (3553/1024) (iadd (-3269390789/10000000000) (-317611141/1000000000) (imul_py (-3222770641/10000000000) (-1611365779/5000000000) pt144.2 hd19.1 (by norm_num)) (imul_nx (-11655037/2500000000) (11655037/2500000000) pt144.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4725233841/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-317611141/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-31361183/156250000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-988746887/5000000000) := imul_px (-31361183/156250000) (-988746887/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-17300729/250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-664595737/10000000000) := imul_px (-17300729/250000000) (-664595737/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1768553353/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1203423217/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3038333591/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3594595633/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (427029/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3456449/16777216) := rpow_mid 20 (by norm_num) rp331 rp332 h1 h2
  have hx20r : (171544617180468244887/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343170119132532970511/8192000000000000000) := imul_nn (171544617180468244887/4096000000000000000) (343170119132532970511/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4385033/1048576) (4395767/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8575/2048) (5367/1048576) (by norm_num) hx20
  have hc20r : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-310690483/625000000) := cos_encl2 _ (8575/2048) (isub (-5059675027/10000000000) (-310690483/625000000) (imul_py (-2507697113/5000000000) (-5015328529/10000000000) pt147.1 hd20.1 (by norm_num)) (imul_nx (-44280801/10000000000) (44280801/10000000000) pt147.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8625563949/10000000000) := sin_encl2 _ (8575/2048) (iadd (-8677018561/10000000000) (-8625563949/10000000000) (imul_py (-8651347917/10000000000) (-8651234593/10000000000) pt147.2 hd20.1 (by norm_num)) (imul_nx (-6417661/2500000000) (6417661/2500000000) pt147.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-310690483/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8625563949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-260599087/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1012221117/10000000000) := imul_px (-260599087/2500000000) (-1012221117/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-446910741/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1756365751/10000000000) := imul_px (-446910741/2500000000) (-1756365751/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2810949701/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1107822167/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1250690627/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (919114941/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1664411/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (842163/4194304) := rpow_mid 21 (by norm_num) rp333 rp334 h1 h2
  have hx21r : (174338488351302429503/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2179744867553962681/51200000000000000) := imul_nn (174338488351302429503/4096000000000000000) (2179744867553962681/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (637533/131072) (638883/131072) hx21r (by norm_num)
  have hd21 := dtrig _ (2493/512) (675/131072) (by norm_num) hx21
  have hc21r : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1611972089/10000000000) := cos_encl2 _ (2493/512) (isub (1510217343/10000000000) (1611972089/10000000000) (imul_nn (312216873/2000000000) (1561105067/10000000000) pt150.1 hd21.1 (by norm_num)) (imul_nx (-25433511/5000000000) (25433511/5000000000) pt150.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4934612769/5000000000) := sin_encl2 _ (2493/512) (iadd (-4942717703/5000000000) (-4934612769/5000000000) (imul_py (-4938697981/5000000000) (-4938632491/5000000000) pt150.2 hd21.1 (by norm_num)) (imul_px (-2009861/2500000000) (2009861/2500000000) pt150.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1611972089/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4934612769/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (59929427/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (323663533/10000000000) := imul_nn (59929427/2000000000) (323663533/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1984869943/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1958185141/10000000000) := imul_px (-1984869943/10000000000) (-1958185141/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1255651283/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1891980801/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-183544829/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-119955259/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1623781/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3287017/16777216) := rpow_mid 22 (by norm_num) rp335 rp336 h1 h2
  have hx22r : (177002364006603250099/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354088186159657926789/8192000000000000000) := imul_nn (177002364006603250099/4096000000000000000) (354088186159657926789/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (722777/131072) (724135/131072) hx22r (by norm_num)
  have hd22 := dtrig _ (1413/256) (679/131072) (by norm_num) hx22
  have hc22r : (449200981/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3629481881/5000000000) := cos_encl2 _ (1413/256) (isub (449200981/625000000) (3629481881/5000000000) (imul_nn (1805760317/2500000000) (722313819/1000000000) pt153.1 hd22.1 (by norm_num)) (imul_nx (-8956393/2500000000) (8956393/2500000000) pt153.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6953072771/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6878143077/10000000000) := sin_encl2 _ (1413/256) (iadd (-6953072771/10000000000) (-6878143077/10000000000) (imul_py (-3457827161/5000000000) (-3457780763/5000000000) pt153.2 hd22.1 (by norm_num)) (imul_px (-37418449/10000000000) (37418449/10000000000) pt153.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (449200981/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (3629481881/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6953072771/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6878143077/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (347806939/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1422186929/10000000000) := imul_nn (347806939/2500000000) (1422186929/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1362256313/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-665700319/5000000000) := imul_px (-1362256313/10000000000) (-665700319/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-112007481/1000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-29362117/625000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2096435629/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1451355897/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1585885/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3210861/16777216) := rpow_mid 23 (by norm_num) rp337 rp338 h1 h2
  have hx23r : (89773902643348430089/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359180268917434673991/8192000000000000000) := imul_nn (89773902643348430089/2048000000000000000) (359180268917434673991/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6433849/1048576) (6444999/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12577/2048) (5575/1048576) (by norm_num) hx23
  have hc23r : (618223701/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4953387773/5000000000) := cos_encl2 _ (12577/2048) (isub (618223701/625000000) (4953387773/5000000000) (imul_nn (9899107423/10000000000) (9899247339/10000000000) pt156.1 hd23.1 (by norm_num)) (imul_nx (-7528207/10000000000) (7528207/10000000000) pt156.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-734288669/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-681646993/5000000000) := sin_encl2 _ (12577/2048) (iadd (-734288669/5000000000) (-681646993/5000000000) (imul_py (-1415945669/10000000000) (-283185131/2000000000) pt156.2 hd23.1 (by norm_num)) (imul_px (-52631669/10000000000) (52631669/10000000000) pt156.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (618223701/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4953387773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-734288669/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-681646993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1870025051/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (189598079/1000000000) := imul_nn (1870025051/10000000000) (189598079/1000000000) hp23 hc23 (by norm_num)
  have hi23 : (-56211921/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-402709/15625000) := imul_px (-56211921/2000000000) (-402709/15625000) hp23 hs23 (by norm_num)
  have hS23 : (749950241/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (713093459/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1188747617/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1709089657/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3100861/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3139601/16777216) := rpow_mid 24 (by norm_num) rp339 rp340 h1 h2
  have hx24r : (181984896487160318263/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (364055600427951012179/8192000000000000000) := imul_nn (181984896487160318263/4096000000000000000) (364055600427951012179/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (234451/524288) (240173/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (927/2048) (2861/524288) (by norm_num) hx24
  have hc24r : (8968971803/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9016836137/10000000000) := cos_encl2 _ (927/2048) (isub (8968971803/10000000000) (9016836137/10000000000) (imul_nn (8992837021/10000000000) (8992970919/10000000000) pt159.1 hd24.1 (by norm_num)) (imul_px (-11932609/5000000000) (11932609/5000000000) pt159.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1081060843/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (884491283/2000000000) := sin_encl2 _ (927/2048) (iadd (1081060843/2500000000) (884491283/2000000000) (imul_nn (874663467/2000000000) (1093345613/2500000000) pt159.2 hd24.1 (by norm_num)) (imul_px (-49073963/10000000000) (49073963/10000000000) pt159.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (8968971803/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9016836137/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1081060843/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (884491283/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (103606041/625000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1687363849/10000000000) := imul_nn (103606041/625000000) (1687363849/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (799231387/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (206898877/2500000000) := imul_nn (799231387/10000000000) (206898877/2500000000) hp24 hs24 (by norm_num)
  have hS24 : (2407646897/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3113550767/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1578263847/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-881494149/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1517169/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3072737/16777216) := rpow_mid 25 (by norm_num) rp341 rp342 h1 h2
  have hx25r : (23040310794921710041/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368731882366229897747/8192000000000000000) := imul_nn (23040310794921710041/512000000000000000) (368731882366229897747/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (533697/524288) (539455/524288) hx25r (by norm_num)
  have hd25 := dtrig _ (131/128) (2879/524288) (by norm_num) hx25
  have hc25r : (1031473803/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (525122739/1000000000) := cos_encl2 _ (131/128) (isub (1031473803/2000000000) (525122739/1000000000) (imul_nn (5204258969/10000000000) (1301084359/2500000000) pt162.1 hd25.1 (by norm_num)) (imul_px (-23444977/5000000000) (23444977/5000000000) pt162.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1063789181/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4283799449/5000000000) := sin_encl2 _ (131/128) (iadd (1063789181/1250000000) (4283799449/5000000000) (imul_nn (8538891801/10000000000) (1707804109/2000000000) pt162.2 hd25.1 (by norm_num)) (imul_px (-28578353/10000000000) (28578353/10000000000) pt162.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1031473803/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (525122739/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1063789181/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (4283799449/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (932765053/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (240439783/2500000000) := imul_nn (932765053/10000000000) (240439783/2500000000) hp25 hc25 (by norm_num)
  have hi25 : (61567229/400000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (98071911/625000000) := imul_nn (61567229/400000000) (98071911/625000000) hp25 hs25 (by norm_num)
  have hS25 : (66808239/200000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4075309899/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-19541561/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (687656427/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (371471/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3009837/16777216) := rpow_mid 26 (by norm_num) rp343 rp344 h1 h2
  have hx26r : (186568382056670010231/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373224732720077810693/8192000000000000000) := imul_nn (186568382056670010231/4096000000000000000) (373224732720077810693/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1642261/1048576) (1653995/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3219/2048) (5867/1048576) (by norm_num) hx26
  have hc26r : (-32881107/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (46142033/10000000000) := cos_encl2 _ (3219/2048) (isub (-32881107/5000000000) (46142033/10000000000) (imul_py (-1226271/1250000000) (-9810013/10000000000) pt165.1 hd26.1 (by norm_num)) (imul_px (-27976023/5000000000) (27976023/5000000000) pt165.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4999891883/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000050079/10000000000) := sin_encl2 _ (3219/2048) (iadd (4999891883/5000000000) (10000050079/10000000000) (imul_nn (156247479/156250000) (9999995189/10000000000) pt165.2 hd26.1 (by norm_num)) (imul_nx (-5489/1000000000) (5489/1000000000) pt165.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-32881107/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (46142033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4999891883/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (10000050079/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-11797759/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (8277893/10000000000) := imul_px (-11797759/10000000000) (8277893/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (885636729/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1794011637/10000000000) := imul_nn (885636729/5000000000) (1794011637/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (3328614191/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (255224237/625000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (13532737/78125000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (77552127/312500000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2912779/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (2950527/16777216) := rpow_mid 27 (by norm_num) rp345 rp346 h1 h2
  have hx27r : (23591188307243972249/512000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (377548000511496997637/8192000000000000000) := imul_nn (23591188307243972249/512000000000000000) (377548000511496997637/8192000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2195827/1048576) (2207373/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (1075/512) (5773/1048576) (by norm_num) hx27
  have hc27r : (-509262413/1000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4997476907/10000000000) := cos_encl2 _ (1075/512) (isub (-509262413/1000000000) (-4997476907/10000000000) (imul_py (-4036071/8000000) (-5045012287/10000000000) pt168.1 hd27.1 (by norm_num)) (imul_px (-2376769/500000000) (2376769/500000000) pt168.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (4303079079/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1082730139/1250000000) := sin_encl2 _ (1075/512) (iadd (4303079079/5000000000) (1082730139/1250000000) (imul_nn (8633934207/10000000000) (8634065063/10000000000) pt168.2 hd27.1 (by norm_num)) (imul_nx (-27776049/10000000000) (27776049/10000000000) pt168.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-509262413/1000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-4997476907/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (4303079079/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (1082730139/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-447807461/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-43381887/500000000) := imul_px (-447807461/5000000000) (-43381887/500000000) hp27 hc27 (by norm_num)
  have hi27 : (93384969/625000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1523315673/10000000000) := imul_nn (93384969/625000000) (1523315673/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (2432999269/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (803987513/2500000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (40329373/125000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4004983737/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2857043/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (180905/1048576) := rpow_mid 28 (by norm_num) rp347 rp348 h1 h2
  have hx28r : (95406013433054267927/2048000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (47714252906775405189/1024000000000000000) := imul_nn (95406013433054267927/2048000000000000000) (47714252906775405189/1024000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (682273/262144) (685279/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (2671/1024) (1503/262144) (by norm_num) hx28
  have hc28r : (-432051073/500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-858259477/1000000000) := cos_encl2 _ (2671/1024) (isub (-432051073/500000000) (-858259477/1000000000) (imul_py (-861187889/1000000000) (-430586867/500000000) pt171.1 hd28.1 (by norm_num)) (imul_px (-2914257/1000000000) (2914257/1000000000) pt171.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (503340783/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (256612181/500000000) := sin_encl2 _ (2671/1024) (iadd (503340783/1000000000) (256612181/500000000) (imul_nn (317673997/625000000) (2541433749/5000000000) pt171.2 hd28.1 (by norm_num)) (imul_nx (-24688061/5000000000) (24688061/5000000000) pt171.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-432051073/500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-858259477/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (503340783/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (256612181/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-745393747/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-292311219/2000000000) := imul_px (-745393747/5000000000) (-292311219/2000000000) hp28 hc28 (by norm_num)
  have hi28 : (428577143/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (11067969/125000000) := imul_nn (428577143/5000000000) (11067969/125000000) hp28 hs28 (by norm_num)
  have hS28 : (37688471/400000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (1754393957/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (2041752063/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4890421257/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2804275/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1420705/8388608) := rpow_mid 29 (by norm_num) rp353 rp354 h1 h2
  have hx29r : (24102682639057661233/512000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (3085870713700350147/65536000000000000) := imul_nn (24102682639057661233/512000000000000000) (3085870713700350147/65536000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (405393/131072) (406895/131072) hx29r (by norm_num)
  have hd29 := dtrig _ (3173/1024) (751/131072) (by norm_num) hx29
  have hc29r : (-9993234383/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9988148981/10000000000) := cos_encl2 _ (3173/1024) (isub (-9993234383/10000000000) (-9988148981/10000000000) (imul_py (-124884671/125000000) (-2497652421/2500000000) pt174.1 hd29.1 (by norm_num)) (imul_px (-2460703/10000000000) (2460703/10000000000) pt174.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (186107671/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (486710173/10000000000) := sin_encl2 _ (3173/1024) (iadd (186107671/5000000000) (486710173/10000000000) (imul_nn (13420601/312500000) (429466283/10000000000) pt174.2 hd29.1 (by norm_num)) (imul_nx (-5724389/1000000000) (5724389/1000000000) pt174.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-9993234383/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9988148981/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (186107671/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (486710173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-211558313/1250000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-5217179/31250000) := imul_px (-211558313/1250000000) (-5217179/31250000) hp29 hc29 (by norm_num)
  have hi29 : (62214981/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (20607459/2500000000) := imul_nn (62214981/10000000000) (20607459/2500000000) hp29 hs29 (by norm_num)
  have hS29 : (-750254729/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (84896677/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (4145719107/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (4972851093/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (-8025389/2000000000) (354612587/10000000000) hM hS29 (by norm_num)
  have e2 := imul_nn (57958084283/10000000000) (34768982621/5000000000) hT hI29 (by norm_num)
  have e3 := icmul (-6135191077/1250000000) (-151298191/31250000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (4418214361/5000000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (21477156709/10000000000) := iadd (4418214361/5000000000) (21477156709/10000000000) (iadd (28958978669/5000000000) (69892577829/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1049120239/1000000000) (148394303/1250000000) hT hS29 (by norm_num)
  have f2 := imul_py (-47008983/200000000) (-1943305831/10000000000) hM hI29 (by norm_num)
  have f3 := icmul (1804234449/10000000000) (597616311/2500000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (-10938361803/10000000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (13866953/80000000) := isub (-10938361803/10000000000) (13866953/80000000) (isub (-8547896559/10000000000) (1768801787/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (135/256) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (7/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (15651537/200000000) (99994359/1250000000) hM hr29 (by norm_num)
  have u2 := imul_nn (54361213/625000000) (1152659303/10000000000) hT hi29 (by norm_num)
  have hY := iadd (826178129/5000000000) (78104567/400000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5916660017/2500000000) (-23339946959/10000000000) hT hr29 (by norm_num)
  have v2 := imul_py (-19480489/5000000000) (-3645409/1250000000) hM hi29 (by norm_num)
  have hYI := isub (-5909369199/2500000000) (-23300985981/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2510986329/10000000000) (-617980957/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-978949722127/5000000000) (-1956938725113/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (7645435333/10000000000) (4369850159/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (32671038787/1000000000) (331367922761/10000000000) hw hr29 (by norm_num)
  have g2 := imul_nn (47566061/10000000000) (72041207/10000000000) hwi hi29 (by norm_num)
  have hZ := iadd (326757953931/10000000000) (5178749437/156250000) g1 g2 (by norm_num)
  have g3 := imul_px (-295833001/2000000000) (-1276403349/10000000000) hwi hr29 (by norm_num)
  have g4 := imul_py (-1613893301/1000000000) (-19023579/15625000) hw hi29 (by norm_num)
  have hZI := isub (2139185111/2000000000) (14862529661/10000000000) g3 g4 (by norm_num)
  have hPR2 : (8799081271/10000000000) ≤ PRe2 29 σ t ∧ PRe2 29 σ t ≤ (2160339227/1000000000) := PRe2_encl 29 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (148573321/2000000000) ≤ PIm2 29 σ t ∧ PIm2 29 σ t ≤ (6797407971/5000000000) := PIm2_encl 29 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8799081271/10000000000)^2 ≤ PRe2 29 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (148573321/2000000000)^2 ≤ PIm2 29 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 29 σ t (135/256) (17/32) (114553/8192) (1420705/8388608) (8799081271/10000000000) (148573321/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

end RB2_H_c56
end EM

#print axioms EM.RB2_H_c56.tile0
#print axioms EM.RB2_H_c56.tile1
#print axioms EM.RB2_H_c56.tile2
#print axioms EM.RB2_H_c56.tile3
#print axioms EM.RB2_H_c56.tile4
#print axioms EM.RB2_H_c56.tile5
#print axioms EM.RB2_H_c56.tile6
#print axioms EM.RB2_H_c56.tile7
#print axioms EM.RB2_H_c56.tile8
#print axioms EM.RB2_H_c56.tile9
