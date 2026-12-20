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
namespace RB2_H_c6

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

theorem pt0 : ((-4885577977/5000000000) ≤ Real.cos (5995/2048) ∧ Real.cos (5995/2048) ≤ (-9771155953/10000000000)) ∧ ((2127089871/10000000000) ≤ Real.sin (5995/2048) ∧ Real.sin (5995/2048) ≤ (132943117/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-1113073047/2500000000) ≤ Real.cos (2081/1024) ∧ Real.cos (2081/1024) ≤ (-4452292187/10000000000)) ∧ ((2238541577/2500000000) ≤ Real.sin (2081/1024) ∧ Real.sin (2081/1024) ≤ (8954166309/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((181942527/200000000) ≤ Real.cos (11991/2048) ∧ Real.cos (11991/2048) ≤ (9097126351/10000000000)) ∧ ((-4152383913/10000000000) ≤ Real.sin (11991/2048) ∧ Real.sin (11991/2048) ≤ (-519047989/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-822518273/1000000000) ≤ Real.cos (5195/2048) ∧ Real.cos (5195/2048) ≤ (-8225182729/10000000000)) ∧ ((5687386839/10000000000) ≤ Real.sin (5195/2048) ∧ Real.sin (5195/2048) ≤ (142184671/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 18 32 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 17 32 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((489154497/2000000000) ≤ Real.cos (10157/2048) ∧ Real.cos (10157/2048) ≤ (1222886243/5000000000)) ∧ ((-4848149053/5000000000) ≤ Real.sin (10157/2048) ∧ Real.sin (10157/2048) ≤ (-1939259621/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 18 32 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 17 32 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((7487584021/10000000000) ≤ Real.cos (371/512) ∧ Real.cos (371/512) ≤ (3743792011/5000000000)) ∧ ((3314215047/5000000000) ≤ Real.sin (371/512) ∧ Real.sin (371/512) ≤ (1325686019/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 18 32 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 17 32 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-4002793941/5000000000) ≤ Real.cos (2559/1024) ∧ Real.cos (2559/1024) ≤ (-8005587881/10000000000)) ∧ ((2996271127/5000000000) ≤ Real.sin (2559/1024) ∧ Real.sin (2559/1024) ≤ (1198508451/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 18 32 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 17 32 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-1509827839/2500000000) ≤ Real.cos (8323/2048) ∧ Real.cos (8323/2048) ≤ (-1207862271/2000000000)) ∧ ((-498147813/625000000) ≤ Real.sin (8323/2048) ∧ Real.sin (8323/2048) ≤ (-7970365007/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 18 32 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 17 32 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-2460620891/2500000000) ≤ Real.cos (3035/1024) ∧ Real.cos (3035/1024) ≤ (-9842483563/10000000000)) ∧ ((110494579/625000000) ≤ Real.sin (3035/1024) ∧ Real.sin (3035/1024) ≤ (353582653/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 17 32 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 16 32 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-2480266241/5000000000) ≤ Real.cos (535/256) ∧ Real.cos (535/256) ≤ (-4960532481/10000000000)) ∧ ((8682921023/10000000000) ≤ Real.sin (535/256) ∧ Real.sin (535/256) ≤ (135670641/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 17 32 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 16 32 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((4687448269/5000000000) ≤ Real.cos (3035/512) ∧ Real.cos (3035/512) ≤ (9374896539/10000000000)) ∧ ((-3480131449/10000000000) ≤ Real.sin (3035/512) ∧ Real.sin (3035/512) ≤ (-435016431/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 17 32 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 16 32 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-1084767377/1250000000) ≤ Real.cos (5369/2048) ∧ Real.cos (5369/2048) ≤ (-1735627803/2000000000)) ∧ ((124222339/250000000) ≤ Real.sin (5369/2048) ∧ Real.sin (5369/2048) ≤ (4968893561/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 17 32 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 16 32 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((1675965777/5000000000) ≤ Real.cos (10351/2048) ∧ Real.cos (10351/2048) ≤ (670386311/2000000000)) ∧ ((-9421494301/10000000000) ≤ Real.sin (10351/2048) ∧ Real.sin (10351/2048) ≤ (-94214943/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 17 32 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 16 32 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((1692443177/2500000000) ≤ Real.cos (847/1024) ∧ Real.cos (847/1024) ≤ (6769772709/10000000000)) ∧ ((736003923/1000000000) ≤ Real.sin (847/1024) ∧ Real.sin (847/1024) ≤ (7360039231/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 17 32 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 16 32 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-2153589933/2500000000) ≤ Real.cos (5343/2048) ∧ Real.cos (5343/2048) ≤ (-8614359731/10000000000)) ∧ ((317416367/625000000) ≤ Real.sin (5343/2048) ∧ Real.sin (5343/2048) ≤ (5078661873/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 17 32 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 16 32 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-2537208327/5000000000) ≤ Real.cos (8561/2048) ∧ Real.cos (8561/2048) ≤ (-5074416653/10000000000)) ∧ ((-2154215281/2500000000) ≤ Real.sin (8561/2048) ∧ Real.sin (8561/2048) ≤ (-8616861123/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 17 32 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 16 32 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((3831493389/5000000000) ≤ Real.cos (11439/2048) ∧ Real.cos (11439/2048) ≤ (7662986779/10000000000)) ∧ ((-1606211257/2500000000) ≤ Real.sin (11439/2048) ∧ Real.sin (11439/2048) ≤ (-6424845027/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 17 32 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 16 32 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((2099705103/2500000000) ≤ Real.cos (1175/2048) ∧ Real.cos (1175/2048) ≤ (8398820413/10000000000)) ∧ ((2713844859/5000000000) ≤ Real.sin (1175/2048) ∧ Real.sin (1175/2048) ≤ (5427689719/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 17 32 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 16 32 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-102082429/625000000) ≤ Real.cos (3553/2048) ∧ Real.cos (3553/2048) ≤ (-1633318863/10000000000)) ∧ ((154151747/156250000) ≤ Real.sin (3553/2048) ∧ Real.sin (3553/2048) ≤ (9865711809/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 17 32 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 16 32 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 18 32 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 17 32 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 10 16 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 9 16 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 10 16 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 9 16 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 10 16 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 9 16 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 10 16 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 9 16 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 10 16 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 9 16 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 10 16 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 9 16 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((6830762987/10000000000) ≤ Real.cos (11191/2048) ∧ Real.cos (11191/2048) ≤ (1707690747/2500000000)) ∧ ((-7303470203/10000000000) ≤ Real.sin (11191/2048) ∧ Real.sin (11191/2048) ≤ (-3651735101/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 10 16 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 9 16 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((1802843607/2000000000) ≤ Real.cos (917/2048) ∧ Real.cos (917/2048) ≤ (2253554509/2500000000)) ∧ ((8658839/20000000) ≤ Real.sin (917/2048) ∧ Real.sin (917/2048) ≤ (4329419501/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 10 16 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 9 16 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 19 32 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 18 32 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 19 32 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 18 32 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 19 32 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 18 32 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 19 32 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 18 32 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 19 32 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 18 32 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 19 32 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 18 32 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 19 32 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 18 32 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 19 32 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 18 32 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 20 32 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 19 32 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 20 32 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 19 32 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 20 32 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 19 32 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 20 32 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 19 32 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 20 32 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 19 32 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 20 32 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 19 32 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 20 32 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 19 32 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-1918137949/2000000000) ≤ Real.cos (2923/1024) ∧ Real.cos (2923/1024) ≤ (-599418109/625000000)) ∧ ((2831725663/10000000000) ≤ Real.sin (2923/1024) ∧ Real.sin (2923/1024) ≤ (88491427/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 11 16 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 10 16 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((-3384030453/10000000000) ≤ Real.cos (981/512) ∧ Real.cos (981/512) ≤ (-846007613/2500000000)) ∧ ((58812579/62500000) ≤ Real.sin (981/512) ∧ Real.sin (981/512) ≤ (9410012641/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 11 16 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 10 16 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((524600799/625000000) ≤ Real.cos (11691/2048) ∧ Real.cos (11691/2048) ≤ (1678722557/2000000000)) ∧ ((-1358934887/2500000000) ≤ Real.sin (11691/2048) ∧ Real.sin (11691/2048) ≤ (-5435739547/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 11 16 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 10 16 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-7148371313/10000000000) ≤ Real.cos (303/128) ∧ Real.cos (303/128) ≤ (-446773207/625000000)) ∧ ((6992909807/10000000000) ≤ Real.sin (303/128) ∧ Real.sin (303/128) ≤ (437056863/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (11/16) 11 16 (5548529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 10 16 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((290430593/5000000000) ≤ Real.cos (4885/1024) ∧ Real.cos (4885/1024) ≤ (580861187/10000000000)) ∧ ((-9983115761/10000000000) ≤ Real.sin (4885/1024) ∧ Real.sin (4885/1024) ≤ (-124788947/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (11/16) 11 16 (4894865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 10 16 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((271266249/312500000) ≤ Real.cos (133/256) ∧ Real.cos (133/256) ≤ (8680519969/10000000000)) ∧ ((496473293/1000000000) ≤ Real.sin (133/256) ∧ Real.sin (133/256) ≤ (4964732931/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (11/16) 11 16 (137583/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 10 16 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((-2421681417/2500000000) ≤ Real.cos (185/64) ∧ Real.cos (185/64) ≤ (-9686725667/10000000000)) ∧ ((620853537/2500000000) ≤ Real.sin (185/64) ∧ Real.sin (185/64) ≤ (2483414149/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((-156991399/400000000) ≤ Real.cos (4043/2048) ∧ Real.cos (4043/2048) ≤ (-1962392487/5000000000)) ∧ ((2299402951/2500000000) ≤ Real.sin (4043/2048) ∧ Real.sin (4043/2048) ≤ (1839522361/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((8768879021/10000000000) ≤ Real.cos (11841/2048) ∧ Real.cos (11841/2048) ≤ (4384439511/5000000000)) ∧ ((-480694921/1000000000) ≤ Real.sin (11841/2048) ∧ Real.sin (11841/2048) ≤ (-4806949209/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt132 : ((-771599673/1000000000) ≤ Real.cos (2511/1024) ∧ Real.cos (2511/1024) ≤ (-7715996729/10000000000)) ∧ ((3180542189/5000000000) ≤ Real.sin (2511/1024) ∧ Real.sin (2511/1024) ≤ (6361084379/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt133 : ((380627419/2500000000) ≤ Real.cos (2491/512) ∧ Real.cos (2491/512) ≤ (1522509677/10000000000)) ∧ ((-4941709327/5000000000) ≤ Real.sin (2491/512) ∧ Real.sin (2491/512) ≤ (-9883418653/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((8126737889/10000000000) ≤ Real.cos (637/1024) ∧ Real.cos (637/1024) ≤ (812673789/1000000000)) ∧ ((728398621/1250000000) ≤ Real.sin (637/1024) ∧ Real.sin (637/1024) ≤ (5827188969/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt135 : ((-4820140467/5000000000) ≤ Real.cos (5883/2048) ∧ Real.cos (5883/2048) ≤ (-9640280933/10000000000)) ∧ ((2658003673/10000000000) ≤ Real.sin (5883/2048) ∧ Real.sin (5883/2048) ≤ (1329001837/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 12 16 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 11 16 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((-1829111409/5000000000) ≤ Real.cos (249/128) ∧ Real.cos (249/128) ≤ (-3658222817/10000000000)) ∧ ((4653423627/5000000000) ≤ Real.sin (249/128) ∧ Real.sin (249/128) ≤ (1861369451/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 12 16 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((3:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (7883139/16777216) :=
  rpow_hi 3 (by norm_num) (11/16) 11 16 (7883139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((8587003293/10000000000) ≤ Real.cos (5883/1024) ∧ Real.cos (5883/1024) ≤ (4293501647/5000000000)) ∧ ((-1281195107/2500000000) ≤ Real.sin (5883/1024) ∧ Real.sin (5883/1024) ≤ (-5124780427/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 12 16 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((4:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (808563/2097152) :=
  rpow_hi 4 (by norm_num) (11/16) 11 16 (808563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((-7438895091/10000000000) ≤ Real.cos (4935/2048) ∧ Real.cos (4935/2048) ≤ (-743889509/1000000000)) ∧ ((835378281/1250000000) ≤ Real.sin (4935/2048) ∧ Real.sin (4935/2048) ≤ (6683026249/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 12 16 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((5:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2774267/8388608) :=
  rpow_hi 5 (by norm_num) (11/16) 11 16 (2774267/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((1052866147/10000000000) ≤ Real.cos (9867/2048) ∧ Real.cos (9867/2048) ≤ (263216537/2500000000)) ∧ ((-9944419183/10000000000) ≤ Real.sin (9867/2048) ∧ Real.sin (9867/2048) ≤ (-4972209591/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 12 16 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((6:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2447435/8388608) :=
  rpow_hi 6 (by norm_num) (11/16) 11 16 (2447435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((420734289/500000000) ≤ Real.cos (1169/2048) ∧ Real.cos (1169/2048) ≤ (8414685781/10000000000)) ∧ ((5403060541/10000000000) ≤ Real.sin (1169/2048) ∧ Real.sin (1169/2048) ≤ (2701530271/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp151 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 12 16 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((7:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (4402661/16777216) :=
  rpow_hi 7 (by norm_num) (11/16) 11 16 (4402661/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (11/16) 11 16 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 10 16 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (3395/256) ≤ t) (h4 : t ≤ (6817/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3395/256) ≤ t ∧ t ≤ (6817/512) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (235323467799785253/25600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2362592164941602689/256000000000000000) := imul_nn (235323467799785253/25600000000000000) (2362592164941602689/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1525049/524288) (1544391/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (5995/2048) (9671/524288) (by norm_num) hx2
  have hc2r : (-2452598047/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4865128691/5000000000) := cos_encl2 _ (5995/2048) (isub (-2452598047/2500000000) (-4865128691/5000000000) (imul_py (-4885577977/5000000000) (-610593351/625000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-19618117/5000000000) (19618117/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (973244779/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (2307328309/10000000000) := sin_encl2 _ (5995/2048) (iadd (973244779/5000000000) (2307328309/10000000000) (imul_nn (425345599/2000000000) (132943117/625000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-180238437/10000000000) (180238437/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2452598047/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4865128691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (973244779/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2307328309/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3394175403/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-263545033/400000000) := imul_px (-3394175403/5000000000) (-263545033/400000000) hp2 hc2 (by norm_num)
  have hi2 : (659010901/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1596567567/10000000000) := imul_nn (659010901/5000000000) (1596567567/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1605824597/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (136454967/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (659010901/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1596567567/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (372978872002506931/25600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7489239971856566183/512000000000000000) := imul_nn (372978872002506931/25600000000000000) (7489239971856566183/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1050209/524288) (1080735/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2081/1024) (15263/524288) (by norm_num) hx3
  have hc3r : (-1178241161/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4189733071/10000000000) := cos_encl2 _ (2081/1024) (isub (-1178241161/2500000000) (-4189733071/10000000000) (imul_py (-1113073047/2500000000) (-4450405527/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-32584057/1250000000) (32584057/1250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (441037873/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4541890413/5000000000) := sin_encl2 _ (2081/1024) (iadd (441037873/500000000) (4541890413/5000000000) (imul_nn (8950371977/10000000000) (8954166309/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-129614517/10000000000) (129614517/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1178241161/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4189733071/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (441037873/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4541890413/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2629200099/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1129212173/5000000000) := imul_px (-2629200099/10000000000) (-1129212173/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2377360689/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1266881849/2500000000) := imul_nn (2377360689/5000000000) (1266881849/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (116489819/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1152949829/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (303637159/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6664094963/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (470646935599886241/25600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (472518432988017863/25600000000000000) := imul_nn (470646935599886241/25600000000000000) (472518432988017863/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (3050451/524288) (3088941/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (11991/2048) (19245/524288) (by norm_num) hx4
  have hc4r : (446928819/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4624773797/5000000000) := cos_encl2 _ (11991/2048) (isub (446928819/500000000) (4624773797/5000000000) (imul_nn (9090997623/10000000000) (9097126351/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-152421243/10000000000) (152421243/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-4486311443/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-953914731/2500000000) := sin_encl2 _ (11991/2048) (iadd (-4486311443/10000000000) (-953914731/2500000000) (imul_py (-4152383913/10000000000) (-2074793227/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-33392753/1000000000) (33392753/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (446928819/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4624773797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-4486311443/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-953914731/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4098354033/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4428699917/10000000000) := imul_nn (4098354033/10000000000) (4428699917/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-134253371/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-437371693/2500000000) := imul_px (-134253371/625000000) (-437371693/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (585100391/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2790824873/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (981172311/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4914608191/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (1092808342542120393/51200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1097153824906932683/51200000000000000) := imul_nn (1092808342542120393/51200000000000000) (1097153824906932683/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2615157/1048576) (2704523/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (5195/2048) (44683/1048576) (by norm_num) hx5
  have hc5r : (-4233769757/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1993839503/2500000000) := cos_encl2 _ (5195/2048) (isub (-4233769757/5000000000) (-1993839503/2500000000) (imul_py (-822518273/1000000000) (-2054428699/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-15147299/625000000) (15147299/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1066344621/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1207577359/2000000000) := sin_encl2 _ (5195/2048) (iadd (1066344621/2000000000) (1207577359/2000000000) (imul_nn (284111153/500000000) (142184671/250000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-70099991/2000000000) (70099991/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4233769757/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1993839503/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1066344621/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1207577359/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-360105329/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1612684381/5000000000) := imul_px (-360105329/1000000000) (-1612684381/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (1078119197/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (256777687/1000000000) := imul_nn (1078119197/5000000000) (256777687/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (539874919/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (294535123/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3040463819/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (7482385061/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (1216604679605215159/51200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2442884860346743613/102400000000000000) := imul_nn (1216604679605215159/51200000000000000) (2442884860346743613/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2575407/524288) (2624977/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (10157/2048) (24785/524288) (by norm_num) hx6
  have hc6r : (496165079/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (363018969/1250000000) := cos_encl2 _ (10157/2048) (isub (496165079/2500000000) (363018969/1250000000) (imul_nn (1221519791/5000000000) (1222886243/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-229189633/5000000000) (229189633/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1226489833/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9569842919/10000000000) := sin_encl2 _ (10157/2048) (iadd (-1226489833/1250000000) (-9569842919/10000000000) (imul_py (-4848149053/5000000000) (-9685463477/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-57810279/5000000000) (57810279/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (496165079/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (363018969/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1226489833/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9569842919/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (724395829/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1121054269/10000000000) := imul_nn (724395829/10000000000) (1121054269/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-3787575251/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1746483829/5000000000) := imul_px (-3787575251/10000000000) (-1746483829/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1804145667/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3477335253/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2293352387/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (3989417403/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (1321272991207923341/51200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3316317371529035667/128000000000000000) := imul_nn (1321272991207923341/51200000000000000) (3316317371529035667/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (705927/1048576) (813689/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (371/512) (53881/1048576) (by norm_num) hx7
  have hc7r : (7137097483/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7828185411/10000000000) := cos_encl2 _ (371/512) (isub (7137097483/10000000000) (7828185411/10000000000) (imul_nn (934712359/1250000000) (3743792011/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-340601389/10000000000) (340601389/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1246986051/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1402635809/2000000000) := sin_encl2 _ (371/512) (iadd (1246986051/2000000000) (1402635809/2000000000) (imul_nn (1323935841/2000000000) (1325686019/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-7694979/200000000) (7694979/200000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (7137097483/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (7828185411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1246986051/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1402635809/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (2388657121/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (174013499/625000000) := imul_nn (2388657121/10000000000) (174013499/625000000) hp7 hc7 (by norm_num)
  have hi7 : (521679527/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (498869257/2000000000) := imul_nn (521679527/2500000000) (498869257/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1048200697/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6261551237/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (876014099/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (810470461/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (1411940806799973779/51200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14175552989637515959/512000000000000000) := imul_nn (1411940806799973779/51200000000000000) (14175552989637515959/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2562883/1048576) (2677949/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2559/1024) (57533/1048576) (by norm_num) hx8
  have hc8r : (-208359629/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3832370157/5000000000) := cos_encl2 _ (2559/1024) (isub (-208359629/250000000) (-3832370157/5000000000) (imul_py (-4002793941/5000000000) (-999192199/1250000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-164398639/5000000000) (164398639/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (69303419/125000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3215895403/5000000000) := sin_encl2 _ (2559/1024) (iadd (69303419/125000000) (3215895403/5000000000) (imul_nn (5983522071/10000000000) (1198508451/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-439248551/10000000000) (439248551/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-208359629/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3832370157/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (69303419/125000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3215895403/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-690314867/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2379628409/10000000000) := imul_px (-690314867/2500000000) (-2379628409/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (860649561/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2130912229/10000000000) := imul_nn (860649561/5000000000) (2130912229/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (35788583/250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (970480707/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (6101369617/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (8614675917/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (372978872002664459/12800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (14978479943707085687/512000000000000000) := imul_nn (372978872002664459/12800000000000000) (14978479943707085687/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (525051/131072) (540293/131072) hx9r (by norm_num)
  have hd9 := dtrig _ (8323/2048) (7621/131072) (by norm_num) hx9
  have hc9r : (-6502737197/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-173927407/312500000) := cos_encl2 _ (8323/2048) (isub (-6502737197/10000000000) (-173927407/312500000) (imul_py (-1509827839/2500000000) (-1205820573/2000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-463425841/10000000000) (463425841/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8321512407/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7605744981/10000000000) := sin_encl2 _ (8323/2048) (iadd (-8321512407/10000000000) (-7605744981/10000000000) (imul_py (-498147813/625000000) (-397844619/500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-351147399/10000000000) (351147399/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-6502737197/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-173927407/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8321512407/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7605744981/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1011870749/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-404293111/2500000000) := imul_px (-1011870749/5000000000) (-404293111/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-2589769427/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2209938009/10000000000) := imul_px (-2589769427/10000000000) (-2209938009/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-296099089/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (141546899/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (351160019/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1601184477/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_nx (-1061601743/10000000000) (4337389/156250000) hM hS9 (by norm_num)
  have e2 := imul_nn (23284927041/5000000000) (42637791327/5000000000) hT hI9 (by norm_num)
  have e3 := icmul (-9106836741/5000000000) (-3638637999/2500000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (27294578857/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (35499311777/5000000000) := iadd (27294578857/10000000000) (35499311777/5000000000) (iadd (45508252339/10000000000) (1711063511/200000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3942397441/5000000000) (7538478207/2500000000) hT hS9 (by norm_num)
  have f2 := imul_py (-600444179/2000000000) (-1536325083/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (-23307924843/10000000000) (-19889442081/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (6770486141/5000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (28232029283/5000000000) := isub (6770486141/5000000000) (28232029283/5000000000) (isub (-6348469799/10000000000) (33156133723/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (44219559/625000000) (237157207/2500000000) hM hr9 (by norm_num)
  have u2 := imul_px (-34481363641/10000000000) (-2930757633/1000000000) hT hi9 (by norm_num)
  have hY := iadd (-33773850697/10000000000) (-14179473751/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-26945011313/10000000000) (-10723243061/5000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (483423939/5000000000) (1213954419/10000000000) hM hi9 (by norm_num)
  have hYI := isub (-7039741433/2500000000) (-11206667/5000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1775383338929/10000000000) (-1761056060791/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4144287109/5000000000) (16643066407/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (56958626677/2000000000) (71858338757/2000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-538771307/1250000000) (-715517/3906250) hwi hi9 (by norm_num)
  have hZ := iadd (280482962929/10000000000) (71491994053/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-673625283/2000000000) (-670202691/5000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (48647809059/1250000000) (459783349237/10000000000) hw hi9 (by norm_num)
  have hZI := isub (-115787868913/2500000000) (-195261438927/5000000000) g3 g4 (by norm_num)
  have hPR2 : (44071117079/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (91195363443/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5114799923/2500000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (3346379443/500000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (44071117079/10000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5114799923/2500000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (17/32) (9/16) (6817/512) (5221301/16777216) (44071117079/10000000000) (5114799923/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (6817/512) ≤ t) (h4 : t ≤ (1711/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6817/512) ≤ t ∧ t ≤ (1711/128) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp25 rp26 h1 h2
  have hx2r : (2362592164935399219/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (592987412969793487/64000000000000000) := imul_nn (2362592164935399219/256000000000000000) (592987412969793487/64000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1544285/524288) (1563555/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3035/1024) (9635/524288) (by norm_num) hx2
  have hc2r : (-2468743261/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1961666411/2000000000) := cos_encl2 _ (3035/1024) (isub (-2468743261/2500000000) (-1961666411/2000000000) (imul_py (-2460620891/2500000000) (-1968164307/2000000000) pt24.1 hd2.1 (by norm_num)) (imul_px (-812237/250000000) (812237/250000000) pt24.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (317347283/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1948791579/10000000000) := sin_encl2 _ (3035/1024) (iadd (317347283/2000000000) (1948791579/10000000000) (imul_nn (1767614729/10000000000) (353582653/2000000000) pt24.2 hd2.1 (by norm_num)) (imul_nx (-90439157/5000000000) (90439157/5000000000) pt24.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2468743261/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1961666411/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (317347283/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1948791579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-139653241/200000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3393461181/5000000000) := imul_px (-139653241/200000000) (-3393461181/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (219589973/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (689002033/5000000000) := imul_nn (219589973/2000000000) (689002033/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (60346759/200000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1606538819/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (219589973/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (689002033/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp28 rp29 h1 h2
  have hx3r : (3744619985922076213/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1879725625912657289/128000000000000000) := imul_nn (3744619985922076213/256000000000000000) (1879725625912657289/128000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2160799/1048576) (2221921/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (535/256) (30561/1048576) (by norm_num) hx3
  have hc3r : (-2606799153/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4705359807/10000000000) := cos_encl2 _ (535/256) (isub (-2606799153/5000000000) (-4705359807/10000000000) (imul_py (-2480266241/5000000000) (-4958425631/10000000000) pt27.1 hd3.1 (by norm_num)) (imul_px (-7908307/312500000) (7908307/312500000) pt27.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2133664319/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4413748469/5000000000) := sin_encl2 _ (535/256) (iadd (2133664319/2500000000) (4413748469/5000000000) (imul_nn (867923319/1000000000) (135670641/156250000) pt27.2 hd3.1 (by norm_num)) (imul_nx (-72287957/5000000000) (72287957/5000000000) pt27.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2606799153/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4705359807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2133664319/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4413748469/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-188129579/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-131247811/500000000) := imul_px (-188129579/625000000) (-131247811/500000000) hp3 hc3 (by norm_num)
  have hi3 : (23805939/50000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5096559221/10000000000) := imul_nn (23805939/50000000) (5096559221/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3632343/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (294060709/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1171827533/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6474563287/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4r : (4725184329873968343/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (118597482593882729/6400000000000000) := imul_nn (4725184329873968343/256000000000000000) (118597482593882729/6400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (1544285/262144) (1563555/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (3035/512) (9635/262144) (by norm_num) hx4
  have hc4r : (924065339/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9502807407/10000000000) := cos_encl2 _ (3035/512) (isub (924065339/1000000000) (9502807407/10000000000) (imul_nn (4684282129/5000000000) (9374896539/10000000000) pt30.1 hd4.1 (by norm_num)) (imul_nx (-31977717/2500000000) (31977717/2500000000) pt30.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1912351049/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1566605071/5000000000) := sin_encl2 _ (3035/512) (iadd (-1912351049/5000000000) (-1566605071/5000000000) (imul_py (-3480131449/10000000000) (-3477780791/10000000000) pt30.2 hd4.1 (by norm_num)) (imul_px (-344570649/10000000000) (344570649/10000000000) pt30.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (924065339/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9502807407/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1912351049/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1566605071/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4424438601/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4751404837/10000000000) := imul_nn (4424438601/10000000000) (4751404837/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-382470301/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-18752321/125000000) := imul_px (-382470301/2000000000) (-18752321/125000000) hp4 hs4 (by norm_num)
  have hS4 : (4431703287/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1067905251/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (49334827/125000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4974377607/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp34 rp35 h1 h2
  have hx5r : (10971538249056899439/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (275374826817626789/12800000000000000) := imul_nn (10971538249056899439/512000000000000000) (275374826817626789/12800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1352169/524288) (1396759/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (5369/2048) (22295/524288) (by norm_num) hx5
  have hc5r : (-355577517/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4229496841/5000000000) := cos_encl2 _ (5369/2048) (isub (-355577517/400000000) (-4229496841/5000000000) (imul_py (-1084767377/1250000000) (-8670292591/10000000000) pt33.1 hd5.1 (by norm_num)) (imul_px (-211298909/10000000000) (211298909/10000000000) pt33.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (4595368771/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1334481419/2500000000) := sin_encl2 _ (5369/2048) (iadd (4595368771/10000000000) (1334481419/2500000000) (imul_nn (2482200443/5000000000) (4968893561/10000000000) pt33.2 hd5.1 (by norm_num)) (imul_nx (-73806423/2000000000) (73806423/2000000000) pt33.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-355577517/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4229496841/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (4595368771/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1334481419/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3975479039/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3597416419/10000000000) := imul_px (-3975479039/10000000000) (-3597416419/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (122144073/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (119359693/500000000) := imul_nn (122144073/625000000) (119359693/500000000) hp5 hs5 (by norm_num)
  have hS5 : (57028031/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (435527459/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (11525569/19531250) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (7361571467/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp37 rp38 h1 h2
  have hx6r : (12214424301721283857/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (613140090370144979/25600000000000000) := imul_nn (12214424301721283857/512000000000000000) (613140090370144979/25600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2624973/524288) (2674739/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (10351/2048) (24883/524288) (by norm_num) hx6
  have hc6r : (1450503537/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1899540457/5000000000) := cos_encl2 _ (10351/2048) (isub (1450503537/5000000000) (1899540457/5000000000) (imul_nn (3348156433/10000000000) (670386311/2000000000) pt36.1 hd6.1 (by norm_num)) (imul_nx (-447149359/10000000000) (447149359/10000000000) pt36.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9580578837/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1850359757/2000000000) := sin_encl2 _ (10351/2048) (iadd (-9580578837/10000000000) (-1850359757/2000000000) (imul_py (-9421494301/10000000000) (-9410883321/10000000000) pt36.2 hd6.1 (by norm_num)) (imul_px (-19885567/1250000000) (19885567/1250000000) pt36.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1450503537/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1899540457/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9580578837/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1850359757/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (559919751/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (775484399/5000000000) := imul_nn (559919751/5000000000) (775484399/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-3911256217/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-571417/1600000) := imul_px (-3911256217/10000000000) (-571417/1600000) hp6 hs6 (by norm_num)
  have hS6 : (1260851/8000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1646539317/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1989835111/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (3790215217/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp40 rp41 h1 h2
  have hx7r : (13265269486103701643/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (832363066258791261/32000000000000000) := imul_nn (13265269486103701643/512000000000000000) (832363066258791261/32000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (406683/524288) (460645/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (847/1024) (26981/524288) (by norm_num) hx7
  have hc7r : (638204471/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (285941453/400000000) := cos_encl2 _ (847/1024) (isub (638204471/1000000000) (285941453/400000000) (imul_nn (3380404163/5000000000) (6769772709/10000000000) pt39.1 hd7.1 (by norm_num)) (imul_px (-11836363/312500000) (11836363/312500000) pt39.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1750476503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7708426449/10000000000) := sin_encl2 _ (847/1024) (iadd (1750476503/2500000000) (7708426449/10000000000) (imul_nn (735029323/1000000000) (7360039231/10000000000) pt39.2 hd7.1 (by norm_num)) (imul_px (-174193609/5000000000) (174193609/5000000000) pt39.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (638204471/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (285941453/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1750476503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7708426449/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (141866977/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1350946893/5000000000) := imul_nn (141866977/625000000) (1350946893/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2490334767/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1456756221/5000000000) := imul_nn (2490334767/10000000000) (1456756221/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1922967691/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (299748621/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2240084939/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6703727659/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp43 rp44 h1 h2
  have hx8r : (14175552989625068117/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (3557924477815723897/128000000000000000) := imul_nn (14175552989625068117/512000000000000000) (3557924477815723897/128000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (669485/262144) (698323/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (5343/2048) (14419/262144) (by norm_num) hx8
  have hc8r : (-8893707059/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-520123827/625000000) := cos_encl2 _ (5343/2048) (isub (-8893707059/10000000000) (-520123827/625000000) (imul_py (-2153589933/2500000000) (-8601328559/10000000000) pt42.1 hd8.1 (by norm_num)) (imul_px (-279347327/10000000000) (279347327/10000000000) pt42.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (4597153969/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5552487149/10000000000) := sin_encl2 _ (5343/2048) (iadd (4597153969/10000000000) (5552487149/10000000000) (imul_nn (1014195849/2000000000) (5078661873/10000000000) pt42.2 hd8.1 (by norm_num)) (imul_nx (-118456319/2500000000) (118456319/2500000000) pt42.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8893707059/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-520123827/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (4597153969/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (5552487149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1572200779/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-55142949/200000000) := imul_px (-1572200779/5000000000) (-55142949/200000000) hp8 hc8 (by norm_num)
  have hi8 : (761539289/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (490775363/2500000000) := imul_nn (761539289/5000000000) (490775363/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (5480733/78125000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (323782497/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (750406057/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (8666829111/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp46 rp47 h1 h2
  have hx9r : (3744619985923657757/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (3759451251823796921/128000000000000000) := imul_nn (3744619985923657757/128000000000000000) (3759451251823796921/128000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2161167/524288) (2222065/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (8561/2048) (30449/524288) (by norm_num) hx9
  have hc9r : (-5574856879/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4565418623/10000000000) := cos_encl2 _ (8561/2048) (isub (-5574856879/10000000000) (-4565418623/10000000000) (imul_py (-2537208327/5000000000) (-158308089/312500000) pt45.1 hd9.1 (by norm_num)) (imul_nx (-20017609/400000000) (20017609/400000000) pt45.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8911567303/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1661524589/2000000000) := sin_encl2 _ (8561/2048) (iadd (-8911567303/10000000000) (-1661524589/2000000000) (imul_py (-2154215281/2500000000) (-2150582281/2500000000) pt45.2 hd9.1 (by norm_num)) (imul_nx (-294706179/10000000000) (294706179/10000000000) pt45.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-5574856879/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4565418623/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8911567303/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1661524589/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1858286513/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-710409939/5000000000) := imul_px (-1858286513/10000000000) (-710409939/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2970523851/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1292722179/5000000000) := imul_px (-2970523851/10000000000) (-1292722179/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (-1156752689/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (454251273/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (606544921/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6081384753/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp49 rp50 h1 h2
  have hx10r : (1569672257893403087/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1969861547057169459/64000000000000000) := imul_nn (1569672257893403087/51200000000000000) (1969861547057169459/64000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (1448227/262144) (1480157/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (11439/2048) (15965/262144) (by norm_num) hx10
  have hc10r : (7257492119/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (805427039/1000000000) := cos_encl2 _ (11439/2048) (isub (7257492119/10000000000) (805427039/1000000000) (imul_nn (764877573/1000000000) (7662986779/10000000000) pt48.1 hd10.1 (by norm_num)) (imul_nx (-391283611/10000000000) (391283611/10000000000) pt48.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1378306701/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2973120821/5000000000) := sin_encl2 _ (11439/2048) (iadd (-1378306701/2000000000) (-2973120821/5000000000) (imul_py (-1606211257/2500000000) (-6412930119/10000000000) pt48.2 hd10.1 (by norm_num)) (imul_px (-466688477/10000000000) (466688477/10000000000) pt48.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7257492119/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (805427039/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1378306701/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2973120821/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1067840327/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (636746279/2500000000) := imul_nn (1067840327/5000000000) (636746279/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (-2179295257/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-1749815643/10000000000) := imul_px (-2179295257/10000000000) (-1749815643/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (195785593/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (68187347/156250000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (213357337/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (433156911/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp52 rp53 h1 h2
  have hx11r : (8173226037330053789/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (4102798811759538993/128000000000000000) := imul_nn (8173226037330053789/256000000000000000) (4102798811759538993/128000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (535051/1048576) (668149/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1175/2048) (66549/1048576) (by norm_num) hx11
  have hc11r : (4018715641/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (54645591/62500000) := cos_encl2 _ (1175/2048) (isub (4018715641/5000000000) (54645591/62500000) (imul_nn (8381905429/10000000000) (8398820413/10000000000) pt51.1 hd11.1 (by norm_num)) (imul_px (-344474147/10000000000) (344474147/10000000000) pt51.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (976743673/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5960729861/10000000000) := sin_encl2 _ (1175/2048) (iadd (976743673/2000000000) (5960729861/10000000000) (imul_nn (5416758507/10000000000) (5427689719/10000000000) pt51.2 hd11.1 (by norm_num)) (imul_px (-266520071/5000000000) (266520071/5000000000) pt51.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (4018715641/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (54645591/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (976743673/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5960729861/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (2248418619/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (527240713/2000000000) := imul_nn (2248418619/10000000000) (527240713/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (1366188141/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (898614201/5000000000) := imul_nn (1366188141/10000000000) (898614201/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (403418323/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (7000193773/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2219617489/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (766099689/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp55 rp56 h1 h2
  have hx12r : (16939608631598408471/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (4251675277788795923/128000000000000000) := imul_nn (16939608631598408471/512000000000000000) (4251675277788795923/128000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (218791/131072) (235993/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (3553/2048) (8601/131072) (by norm_num) hx12
  have hc12r : (-3563611/15625000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-491205059/5000000000) := cos_encl2 _ (3553/2048) (isub (-3563611/15625000) (-491205059/5000000000) (imul_py (-102082429/625000000) (-814901147/5000000000) pt54.1 hd12.1 (by norm_num)) (imul_px (-40462011/625000000) (40462011/625000000) pt54.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (9737291659/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9972890883/10000000000) := sin_encl2 _ (3553/2048) (iadd (9737291659/10000000000) (9972890883/10000000000) (imul_nn (9844470733/10000000000) (9865711809/10000000000) pt54.2 hd12.1 (by norm_num)) (imul_nx (-53589537/5000000000) (53589537/5000000000) pt54.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-3563611/15625000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-491205059/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (9737291659/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (9972890883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-658384963/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-262408277/10000000000) := imul_px (-658384963/10000000000) (-262408277/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (2600895377/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (57578547/200000000) := imul_nn (2600895377/10000000000) (57578547/200000000) hp12 hs12 (by norm_num)
  have hS12 : (2568961621/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (842223187/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2410256433/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4503862431/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-842223187/2500000000) (-1204200759/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (4011405787/625000000) (120407947179/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-1975154889/2500000000) (-787224831/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (826765317/156250000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (14506855887/1250000000) := iadd (826765317/156250000) (14506855887/1250000000) (iadd (15203399961/2500000000) (5960187321/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17102159541/5000000000) (4503262103/500000000) hT hS12 (by norm_num)
  have f2 := imul_py (-4503862431/10000000000) (-451923081/2000000000) hM hI12 (by norm_num)
  have f3 := icmul (7802686131/2500000000) (172735641/50000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (1916806287/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (63358359967/10000000000) := isub (1916806287/10000000000) (63358359967/10000000000) (isub (36463934487/10000000000) (94569104491/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (123003879/10000000000) (164596241/5000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (1731474979/500000000) (38483161687/10000000000) hT hi12 (by norm_num)
  have hY := iadd (34752503459/10000000000) (38812354169/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-550047203/625000000) (-3493822703/10000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-57578547/400000000) (-1219169707/10000000000) hM hi12 (by norm_num)
  have hYI := isub (-7581585541/10000000000) (-513589757/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-894736633301/5000000000) (-887545185089/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (2088623047/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (9315968111/2000000000) (117816229043/10000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (0) (1202598803/5000000000) hwi hi12 (by norm_num)
  have hZ := iadd (9315968111/2000000000) (120221426649/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-137511801/2500000000) (0) hwi hr12 (by norm_num)
  have g4 := imul_py (-128794088233/2500000000) (-92336486751/2000000000) hw hi12 (by norm_num)
  have hZI := isub (461132386551/10000000000) (128794088233/2500000000) g3 g4 (by norm_num)
  have hPR2 : (33830274317/10000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (49756733193/5000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (153657351/250000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (70726766301/10000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (33830274317/10000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (153657351/250000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (1/2) (17/32) (1711/128) (151349/524288) (33830274317/10000000000) (153657351/250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (6817/512) ≤ t) (h4 : t ≤ (1711/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6817/512) ≤ t ∧ t ≤ (1711/128) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (2362592164935399219/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (592987412969793487/64000000000000000) := imul_nn (2362592164935399219/256000000000000000) (592987412969793487/64000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1544285/524288) (1563555/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3035/1024) (9635/524288) (by norm_num) hx2
  have hc2r : (-2468743261/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1961666411/2000000000) := cos_encl2 _ (3035/1024) (isub (-2468743261/2500000000) (-1961666411/2000000000) (imul_py (-2460620891/2500000000) (-1968164307/2000000000) pt24.1 hd2.1 (by norm_num)) (imul_px (-812237/250000000) (812237/250000000) pt24.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (317347283/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1948791579/10000000000) := sin_encl2 _ (3035/1024) (iadd (317347283/2000000000) (1948791579/10000000000) (imul_nn (1767614729/10000000000) (353582653/2000000000) pt24.2 hd2.1 (by norm_num)) (imul_nx (-90439157/5000000000) (90439157/5000000000) pt24.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2468743261/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1961666411/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (317347283/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1948791579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3416518929/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6641492341/10000000000) := imul_px (-3416518929/5000000000) (-6641492341/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (53721151/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (337119063/2500000000) := imul_nn (53721151/500000000) (337119063/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1583481071/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3358507659/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (53721151/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (337119063/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3744619985922076213/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1879725625912657289/128000000000000000) := imul_nn (3744619985922076213/256000000000000000) (1879725625912657289/128000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2160799/1048576) (2221921/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (535/256) (30561/1048576) (by norm_num) hx3
  have hc3r : (-2606799153/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4705359807/10000000000) := cos_encl2 _ (535/256) (isub (-2606799153/5000000000) (-4705359807/10000000000) (imul_py (-2480266241/5000000000) (-4958425631/10000000000) pt27.1 hd3.1 (by norm_num)) (imul_px (-7908307/312500000) (7908307/312500000) pt27.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2133664319/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4413748469/5000000000) := sin_encl2 _ (535/256) (iadd (2133664319/2500000000) (4413748469/5000000000) (imul_nn (867923319/1000000000) (135670641/156250000) pt27.2 hd3.1 (by norm_num)) (imul_nx (-72287957/5000000000) (72287957/5000000000) pt27.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2606799153/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4705359807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2133664319/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4413748469/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1454243159/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2536366629/10000000000) := imul_px (-1454243159/5000000000) (-2536366629/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (184020103/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4924555471/10000000000) := imul_nn (184020103/400000000) (4924555471/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16154739/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (82214103/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1134985119/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6273031723/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (4725184329873968343/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (118597482593882729/6400000000000000) := imul_nn (4725184329873968343/256000000000000000) (118597482593882729/6400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (1544285/262144) (1563555/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (3035/512) (9635/262144) (by norm_num) hx4
  have hc4r : (924065339/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9502807407/10000000000) := cos_encl2 _ (3035/512) (isub (924065339/1000000000) (9502807407/10000000000) (imul_nn (4684282129/5000000000) (9374896539/10000000000) pt30.1 hd4.1 (by norm_num)) (imul_nx (-31977717/2500000000) (31977717/2500000000) pt30.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1912351049/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1566605071/5000000000) := sin_encl2 _ (3035/512) (iadd (-1912351049/5000000000) (-1566605071/5000000000) (imul_py (-3480131449/10000000000) (-3477780791/10000000000) pt30.2 hd4.1 (by norm_num)) (imul_px (-344570649/10000000000) (344570649/10000000000) pt30.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (924065339/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9502807407/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1912351049/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1566605071/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4236856909/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (284372573/625000000) := imul_nn (4236856909/10000000000) (284372573/625000000) hp4 hc4 (by norm_num)
  have hi4 : (-1831274199/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-718291363/5000000000) := imul_px (-1831274199/10000000000) (-718291363/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (4495332733/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2686051099/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (960912849/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4836448997/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (10971538249056899439/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (275374826817626789/12800000000000000) := imul_nn (10971538249056899439/512000000000000000) (275374826817626789/12800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1352169/524288) (1396759/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (5369/2048) (22295/524288) (by norm_num) hx5
  have hc5r : (-355577517/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4229496841/5000000000) := cos_encl2 _ (5369/2048) (isub (-355577517/400000000) (-4229496841/5000000000) (imul_py (-1084767377/1250000000) (-8670292591/10000000000) pt33.1 hd5.1 (by norm_num)) (imul_px (-211298909/10000000000) (211298909/10000000000) pt33.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (4595368771/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1334481419/2500000000) := sin_encl2 _ (5369/2048) (iadd (4595368771/10000000000) (1334481419/2500000000) (imul_nn (2482200443/5000000000) (4968893561/10000000000) pt33.2 hd5.1 (by norm_num)) (imul_nx (-73806423/2000000000) (73806423/2000000000) pt33.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-355577517/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4229496841/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (4595368771/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1334481419/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-756095431/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-213809947/625000000) := imul_px (-756095431/2000000000) (-213809947/625000000) hp5 hc5 (by norm_num)
  have hi5 : (1858444331/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2270099217/10000000000) := imul_nn (1858444331/10000000000) (2270099217/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (357427789/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (975571523/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (5702095727/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3553274107/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (12214424301721283857/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (613140090370144979/25600000000000000) := imul_nn (12214424301721283857/512000000000000000) (613140090370144979/25600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2624973/524288) (2674739/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (10351/2048) (24883/524288) (by norm_num) hx6
  have hc6r : (1450503537/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1899540457/5000000000) := cos_encl2 _ (10351/2048) (isub (1450503537/5000000000) (1899540457/5000000000) (imul_nn (3348156433/10000000000) (670386311/2000000000) pt36.1 hd6.1 (by norm_num)) (imul_nx (-447149359/10000000000) (447149359/10000000000) pt36.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9580578837/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1850359757/2000000000) := sin_encl2 _ (10351/2048) (iadd (-9580578837/10000000000) (-1850359757/2000000000) (imul_py (-9421494301/10000000000) (-9410883321/10000000000) pt36.2 hd6.1 (by norm_num)) (imul_px (-19885567/1250000000) (19885567/1250000000) pt36.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1450503537/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1899540457/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9580578837/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1850359757/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1058860001/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (293302571/2000000000) := imul_nn (1058860001/10000000000) (293302571/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-92456849/250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-168844119/500000000) := imul_px (-92456849/250000000) (-168844119/500000000) hp6 hs6 (by norm_num)
  have hS6 : (1773715579/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3417655901/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2003821767/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1864832917/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (13265269486103701643/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (832363066258791261/32000000000000000) := imul_nn (13265269486103701643/512000000000000000) (832363066258791261/32000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (406683/524288) (460645/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (847/1024) (26981/524288) (by norm_num) hx7
  have hc7r : (638204471/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (285941453/400000000) := cos_encl2 _ (847/1024) (isub (638204471/1000000000) (285941453/400000000) (imul_nn (3380404163/5000000000) (6769772709/10000000000) pt39.1 hd7.1 (by norm_num)) (imul_px (-11836363/312500000) (11836363/312500000) pt39.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1750476503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7708426449/10000000000) := sin_encl2 _ (847/1024) (iadd (1750476503/2500000000) (7708426449/10000000000) (imul_nn (735029323/1000000000) (7360039231/10000000000) pt39.2 hd7.1 (by norm_num)) (imul_px (-174193609/5000000000) (174193609/5000000000) pt39.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (638204471/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (285941453/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1750476503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7708426449/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (266994331/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (158905513/625000000) := imul_nn (266994331/1250000000) (158905513/625000000) hp7 hc7 (by norm_num)
  have hi7 : (2343410987/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (548324369/2000000000) := imul_nn (2343410987/10000000000) (548324369/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (3909670227/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5960144109/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2173616377/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6471287679/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (14175552989625068117/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (3557924477815723897/128000000000000000) := imul_nn (14175552989625068117/512000000000000000) (3557924477815723897/128000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (669485/262144) (698323/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (5343/2048) (14419/262144) (by norm_num) hx8
  have hc8r : (-8893707059/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-520123827/625000000) := cos_encl2 _ (5343/2048) (isub (-8893707059/10000000000) (-520123827/625000000) (imul_py (-2153589933/2500000000) (-8601328559/10000000000) pt42.1 hd8.1 (by norm_num)) (imul_px (-279347327/10000000000) (279347327/10000000000) pt42.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (4597153969/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5552487149/10000000000) := sin_encl2 _ (5343/2048) (iadd (4597153969/10000000000) (5552487149/10000000000) (imul_nn (1014195849/2000000000) (5078661873/10000000000) pt42.2 hd8.1 (by norm_num)) (imul_nx (-118456319/2500000000) (118456319/2500000000) pt42.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8893707059/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-520123827/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (4597153969/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (5552487149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1473284013/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-516735653/2000000000) := imul_px (-1473284013/5000000000) (-516735653/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (356813073/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (919795367/5000000000) := imul_nn (356813073/2500000000) (919795367/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (963102201/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (844116461/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2887242523/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (8310878413/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3744619985923657757/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (3759451251823796921/128000000000000000) := imul_nn (3744619985923657757/128000000000000000) (3759451251823796921/128000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2161167/524288) (2222065/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (8561/2048) (30449/524288) (by norm_num) hx9
  have hc9r : (-5574856879/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4565418623/10000000000) := cos_encl2 _ (8561/2048) (isub (-5574856879/10000000000) (-4565418623/10000000000) (imul_py (-2537208327/5000000000) (-158308089/312500000) pt45.1 hd9.1 (by norm_num)) (imul_nx (-20017609/400000000) (20017609/400000000) pt45.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8911567303/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1661524589/2000000000) := sin_encl2 _ (8561/2048) (iadd (-8911567303/10000000000) (-1661524589/2000000000) (imul_py (-2154215281/2500000000) (-2150582281/2500000000) pt45.2 hd9.1 (by norm_num)) (imul_nx (-294706179/10000000000) (294706179/10000000000) pt45.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-5574856879/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4565418623/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8911567303/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1661524589/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-867486173/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-663267843/5000000000) := imul_px (-867486173/5000000000) (-663267843/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-346675331/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1206938423/5000000000) := imul_px (-346675331/1250000000) (-1206938423/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (-154374029/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1024965079/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1500541199/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (5897001567/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp57 rp58 h1 h2
  have hx10r : (1569672257893403087/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1969861547057169459/64000000000000000) := imul_nn (1569672257893403087/51200000000000000) (1969861547057169459/64000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (1448227/262144) (1480157/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (11439/2048) (15965/262144) (by norm_num) hx10
  have hc10r : (7257492119/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (805427039/1000000000) := cos_encl2 _ (11439/2048) (isub (7257492119/10000000000) (805427039/1000000000) (imul_nn (764877573/1000000000) (7662986779/10000000000) pt48.1 hd10.1 (by norm_num)) (imul_nx (-391283611/10000000000) (391283611/10000000000) pt48.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1378306701/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2973120821/5000000000) := sin_encl2 _ (11439/2048) (iadd (-1378306701/2000000000) (-2973120821/5000000000) (imul_py (-1606211257/2500000000) (-6412930119/10000000000) pt48.2 hd10.1 (by norm_num)) (imul_px (-466688477/10000000000) (466688477/10000000000) pt48.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7257492119/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (805427039/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1378306701/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2973120821/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1987404693/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1185076511/5000000000) := imul_nn (1987404693/10000000000) (1185076511/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (-2027991137/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-50885297/312500000) := imul_px (-2027991137/10000000000) (-50885297/312500000) hp10 hs10 (by norm_num)
  have hS10 : (303883637/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (221004159/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (973091261/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (4268672063/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-2071913991/10000000000) (-132949091/2500000000) hM hS10 (by norm_num)
  have e2 := imul_nn (647808899/500000000) (57060139843/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (1987404693/1000000000) (1185076511/500000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (30758310919/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (80229873699/10000000000) := iadd (30758310919/10000000000) (80229873699/10000000000) (iadd (10884263989/10000000000) (56528343479/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16184177761/10000000000) (59084080633/10000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-200094003/1000000000) (-212863713/5000000000) hM hI10 (by norm_num)
  have f3 := icmul (-2027991137/1000000000) (-50885297/31250000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (32893200227/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (81364932033/10000000000) := isub (32893200227/10000000000) (81364932033/10000000000) (isub (16609905187/10000000000) (61085020663/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-111100923/1000000000) (-869489553/10000000000) hM hr10 (by norm_num)
  have u2 := imul_px (-27108537777/10000000000) (-21680316853/10000000000) hT hi10 (by norm_num)
  have hY := iadd (-28219547007/10000000000) (-11274903203/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (211689653/80000000) (31682279849/10000000000) hT hr10 (by norm_num)
  have v2 := imul_nx (356197079/5000000000) (475310423/5000000000) hM hi10 (by norm_num)
  have hYI := isub (25510585779/10000000000) (30969885691/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-223681716919/1250000000) (-110941927433/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (8321533203/10000000000) (1711/1024) hT h2s (by norm_num)
  have g1 := imul_py (-212063958929/5000000000) (-352778411569/10000000000) hw hr10 (by norm_num)
  have g2 := imul_px (-3388567223/10000000000) (-1355019803/10000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-427516485081/10000000000) (-88533357843/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (826912707/5000000000) (1980142491/5000000000) hwi hr10 (by norm_num)
  have g4 := imul_nx (289040021871/10000000000) (362899631537/10000000000) hw hi10 (by norm_num)
  have hZI := isub (-361245806123/10000000000) (-285079736889/10000000000) g3 g4 (by norm_num)
  have hPR2 : (19235288373/5000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (3655541411/400000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (14397875663/10000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (6623397467/1000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (19235288373/5000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (14397875663/10000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (17/32) (9/16) (1711/128) (4937079/16777216) (19235288373/5000000000) (14397875663/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3395/256) ≤ t) (h4 : t ≤ (6817/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3395/256) ≤ t ∧ t ≤ (6817/512) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp59 rp60 h1 h2
  have hx2r : (235323467799785253/25600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2362592164941602689/256000000000000000) := imul_nn (235323467799785253/25600000000000000) (2362592164941602689/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1525049/524288) (1544391/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (5995/2048) (9671/524288) (by norm_num) hx2
  have hc2r : (-2452598047/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4865128691/5000000000) := cos_encl2 _ (5995/2048) (isub (-2452598047/2500000000) (-4865128691/5000000000) (imul_py (-4885577977/5000000000) (-610593351/625000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-19618117/5000000000) (19618117/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (973244779/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (2307328309/10000000000) := sin_encl2 _ (5995/2048) (iadd (973244779/5000000000) (2307328309/10000000000) (imul_nn (425345599/2000000000) (132943117/625000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-180238437/10000000000) (180238437/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2452598047/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4865128691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (973244779/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2307328309/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6642890239/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-315464489/500000000) := imul_px (-6642890239/10000000000) (-315464489/500000000) hp2 hc2 (by norm_num)
  have hi2 : (19720969/156250000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (97647273/625000000) := imul_nn (19720969/156250000) (97647273/625000000) hp2 hs2 (by norm_num)
  have hS2 : (3357109761/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (184535511/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (19720969/156250000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (97647273/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp61 rp62 h1 h2
  have hx3r : (372978872002506931/25600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7489239971856566183/512000000000000000) := imul_nn (372978872002506931/25600000000000000) (7489239971856566183/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1050209/524288) (1080735/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2081/1024) (15263/524288) (by norm_num) hx3
  have hc3r : (-1178241161/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4189733071/10000000000) := cos_encl2 _ (2081/1024) (isub (-1178241161/2500000000) (-4189733071/10000000000) (imul_py (-1113073047/2500000000) (-4450405527/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-32584057/1250000000) (32584057/1250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (441037873/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4541890413/5000000000) := sin_encl2 _ (2081/1024) (iadd (441037873/500000000) (4541890413/5000000000) (imul_nn (8950371977/10000000000) (8954166309/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-129614517/10000000000) (129614517/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1178241161/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4189733071/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (441037873/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4541890413/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2540467329/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2108557349/10000000000) := imul_px (-2540467329/10000000000) (-2108557349/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4439202367/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4896503613/10000000000) := imul_nn (4439202367/10000000000) (4896503613/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (6380019/78125000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1582152871/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5701344383/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6458859981/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp63 rp64 h1 h2
  have hx4r : (470646935599886241/25600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (472518432988017863/25600000000000000) := imul_nn (470646935599886241/25600000000000000) (472518432988017863/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (3050451/524288) (3088941/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (11991/2048) (19245/524288) (by norm_num) hx4
  have hc4r : (446928819/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4624773797/5000000000) := cos_encl2 _ (11991/2048) (isub (446928819/500000000) (4624773797/5000000000) (imul_nn (9090997623/10000000000) (9097126351/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-152421243/10000000000) (152421243/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-4486311443/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-953914731/2500000000) := sin_encl2 _ (11991/2048) (iadd (-4486311443/10000000000) (-953914731/2500000000) (imul_py (-4152383913/10000000000) (-2074793227/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-33392753/1000000000) (33392753/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (446928819/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4624773797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-4486311443/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-953914731/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3758207141/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1060234419/2500000000) := imul_nn (3758207141/10000000000) (1060234419/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-514245887/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-160428641/1000000000) := imul_px (-514245887/2500000000) (-160428641/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (4574849573/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5823090547/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (728872167/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4854573571/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp65 rp66 h1 h2
  have hx5r : (1092808342542120393/51200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1097153824906932683/51200000000000000) := imul_nn (1092808342542120393/51200000000000000) (1097153824906932683/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2615157/1048576) (2704523/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (5195/2048) (44683/1048576) (by norm_num) hx5
  have hc5r : (-4233769757/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1993839503/2500000000) := cos_encl2 _ (5195/2048) (isub (-4233769757/5000000000) (-1993839503/2500000000) (imul_py (-822518273/1000000000) (-2054428699/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-15147299/625000000) (15147299/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1066344621/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1207577359/2000000000) := sin_encl2 _ (5195/2048) (iadd (1066344621/2000000000) (1207577359/2000000000) (imul_nn (284111153/500000000) (142184671/250000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-70099991/2000000000) (70099991/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4233769757/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1993839503/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1066344621/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1207577359/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1712208877/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1458356749/5000000000) := imul_px (-1712208877/5000000000) (-1458356749/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (974947377/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1220912327/5000000000) := imul_nn (974947377/5000000000) (1220912327/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (1150431819/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2906377049/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (5594255589/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (291855929/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp67 rp68 h1 h2
  have hx6r : (1216604679605215159/51200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2442884860346743613/102400000000000000) := imul_nn (1216604679605215159/51200000000000000) (2442884860346743613/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2575407/524288) (2624977/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (10157/2048) (24785/524288) (by norm_num) hx6
  have hc6r : (496165079/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (363018969/1250000000) := cos_encl2 _ (10157/2048) (isub (496165079/2500000000) (363018969/1250000000) (imul_nn (1221519791/5000000000) (1222886243/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-229189633/5000000000) (229189633/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1226489833/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9569842919/10000000000) := sin_encl2 _ (10157/2048) (iadd (-1226489833/1250000000) (-9569842919/10000000000) (imul_py (-4848149053/5000000000) (-9685463477/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-57810279/5000000000) (57810279/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (496165079/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (363018969/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1226489833/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9569842919/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (64765161/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1060008667/10000000000) := imul_nn (64765161/1000000000) (1060008667/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1790663799/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-3122914349/10000000000) := imul_px (-1790663799/5000000000) (-3122914349/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1798083429/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (991596429/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2012927991/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1043370969/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp69 rp70 h1 h2
  have hx7r : (1321272991207923341/51200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3316317371529035667/128000000000000000) := imul_nn (1321272991207923341/51200000000000000) (3316317371529035667/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (705927/1048576) (813689/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (371/512) (53881/1048576) (by norm_num) hx7
  have hc7r : (7137097483/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7828185411/10000000000) := cos_encl2 _ (371/512) (isub (7137097483/10000000000) (7828185411/10000000000) (imul_nn (934712359/1250000000) (3743792011/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-340601389/10000000000) (340601389/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1246986051/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1402635809/2000000000) := sin_encl2 _ (371/512) (iadd (1246986051/2000000000) (1402635809/2000000000) (imul_nn (1323935841/2000000000) (1325686019/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-7694979/200000000) (7694979/200000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (7137097483/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (7828185411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1246986051/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1402635809/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (423024109/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1309977027/5000000000) := imul_nn (423024109/2000000000) (1309977027/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (369551603/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1173592979/5000000000) := imul_nn (369551603/2000000000) (1173592979/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1956601987/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (658633977/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1930343003/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3260334917/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp71 rp72 h1 h2
  have hx8r : (1411940806799973779/51200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14175552989637515959/512000000000000000) := imul_nn (1411940806799973779/51200000000000000) (14175552989637515959/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2562883/1048576) (2677949/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2559/1024) (57533/1048576) (by norm_num) hx8
  have hc8r : (-208359629/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3832370157/5000000000) := cos_encl2 _ (2559/1024) (isub (-208359629/250000000) (-3832370157/5000000000) (imul_py (-4002793941/5000000000) (-999192199/1250000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-164398639/5000000000) (164398639/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (69303419/125000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3215895403/5000000000) := sin_encl2 _ (2559/1024) (iadd (69303419/125000000) (3215895403/5000000000) (imul_nn (5983522071/10000000000) (1198508451/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-439248551/10000000000) (439248551/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-208359629/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3832370157/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (69303419/125000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3215895403/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2587531727/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2089613299/10000000000) := imul_px (-2587531727/10000000000) (-2089613299/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1511517313/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1996843493/10000000000) := imul_nn (1511517313/10000000000) (1996843493/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1325672247/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4496726471/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5372203319/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (8517513327/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp73 rp74 h1 h2
  have hx9r : (372978872002664459/12800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (14978479943707085687/512000000000000000) := imul_nn (372978872002664459/12800000000000000) (14978479943707085687/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (525051/131072) (540293/131072) hx9r (by norm_num)
  have hd9 := dtrig _ (8323/2048) (7621/131072) (by norm_num) hx9
  have hc9r : (-6502737197/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-173927407/312500000) := cos_encl2 _ (8323/2048) (isub (-6502737197/10000000000) (-173927407/312500000) (imul_py (-1509827839/2500000000) (-1205820573/2000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-463425841/10000000000) (463425841/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8321512407/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7605744981/10000000000) := sin_encl2 _ (8323/2048) (iadd (-8321512407/10000000000) (-7605744981/10000000000) (imul_py (-498147813/625000000) (-397844619/500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-351147399/10000000000) (351147399/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-6502737197/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-173927407/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8321512407/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7605744981/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1889448157/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-704832981/5000000000) := imul_px (-1889448157/10000000000) (-704832981/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2417915073/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-96318559/500000000) := imul_px (-2417915073/10000000000) (-96318559/500000000) hp9 hs9 (by norm_num)
  have hS9 : (-56377591/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3087060509/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1477144123/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6591142147/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp76 rp77 h1 h2
  have hx10r : (156345527814232169/5120000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (7848361289473246173/256000000000000000) := imul_nn (156345527814232169/5120000000000000) (7848361289473246173/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (5665971/1048576) (5793613/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (11191/2048) (63821/1048576) (by norm_num) hx10
  have hc10r : (6373589083/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (291011387/400000000) := cos_encl2 _ (11191/2048) (isub (6373589083/10000000000) (291011387/400000000) (imul_nn (681811077/1000000000) (1707690747/2500000000) pt75.1 hd10.1 (by norm_num)) (imul_nx (-444521687/10000000000) (444521687/10000000000) pt75.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-3859610413/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1374838359/2000000000) := sin_encl2 _ (11191/2048) (iadd (-3859610413/5000000000) (-1374838359/2000000000) (imul_py (-7303470203/10000000000) (-3644971209/5000000000) pt75.2 hd10.1 (by norm_num)) (imul_px (-415750623/10000000000) (415750623/10000000000) pt75.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6373589083/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (291011387/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-3859610413/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1374838359/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1511415059/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1992279207/10000000000) := imul_nn (1511415059/10000000000) (1992279207/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-1056923807/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-1630126583/10000000000) := imul_px (-1056923807/5000000000) (-1630126583/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (947639149/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1269834929/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (105055079/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1240253891/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp79 rp80 h1 h2
  have hx11r : (814085445114728843/25600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16346452074672575871/512000000000000000) := imul_nn (814085445114728843/25600000000000000) (16346452074672575871/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (402949/1048576) (536059/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (917/2048) (66555/1048576) (by norm_num) hx11
  have hc11r : (4360632181/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (464450703/500000000) := cos_encl2 _ (917/2048) (isub (4360632181/5000000000) (464450703/500000000) (imul_nn (4498030193/5000000000) (2253554509/2500000000) pt78.1 hd11.1 (by norm_num)) (imul_px (-34349503/1250000000) (34349503/1250000000) pt78.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (3748550009/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4901568093/10000000000) := sin_encl2 _ (917/2048) (iadd (3748550009/10000000000) (4901568093/10000000000) (imul_nn (4320698601/10000000000) (4329419501/10000000000) pt78.2 hd11.1 (by norm_num)) (imul_px (-35759287/625000000) (35759287/625000000) pt78.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (4360632181/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (464450703/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (3748550009/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4901568093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (1948537321/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (2410940671/10000000000) := imul_nn (1948537321/10000000000) (2410940671/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (167502997/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (12721899/100000000) := imul_nn (167502997/2000000000) (12721899/100000000) hp11 hs11 (by norm_num)
  have hS11 : (289617647/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (7490280387/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1677955617/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (779150683/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-327699767/1000000000) (-2121223/19531250) hM hS11 (by norm_num)
  have e2 := imul_nn (22252575467/10000000000) (82991721969/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (21433910531/10000000000) (26520347381/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (5051186041/1250000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (54213001587/5000000000) := iadd (5051186041/1250000000) (54213001587/5000000000) (iadd (18975577797/10000000000) (81905655793/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7681655559/2000000000) (49864493553/5000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-2727027391/10000000000) (-157308339/2500000000) hM hI11 (by norm_num)
  have f3 := icmul (1842532967/2000000000) (139940889/100000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (25043422251/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (46621674831/5000000000) := isub (25043422251/10000000000) (46621674831/5000000000) (isub (39037511151/10000000000) (102456014497/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-65924159/625000000) (-146140299/2000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (11106888179/10000000000) (1693851279/1000000000) hT hi11 (by norm_num)
  have hY := iadd (2010420327/2000000000) (3241562259/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (6460238481/2500000000) (4012544569/1250000000) hT hr11 (by norm_num)
  have v2 := imul_py (-278291541/5000000000) (-314068119/10000000000) hM hi11 (by norm_num)
  have hYI := isub (26155022043/10000000000) (16328469817/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1775480995179/10000000000) (-1760841217041/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (16577148437/10000000000) (33286132813/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-428057934187/10000000000) (-13724259311/400000000) hw hr11 (by norm_num)
  have g2 := imul_nn (694180511/5000000000) (2117314099/5000000000) hwi hi11 (by norm_num)
  have hZ := iadd (-85333914633/2000000000) (-338871854577/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (80752981/250000000) (4012544569/5000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-225874898971/10000000000) (-147473090547/10000000000) hw hi11 (by norm_num)
  have hZI := isub (150703209787/10000000000) (233899988109/10000000000) g3 g4 (by norm_num)
  have hPR2 : (7268309357/2500000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (50416370669/5000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9856643417/10000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (10242226031/1250000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7268309357/2500000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (9856643417/10000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (9/16) (5/8) (6817/512) (4354485/16777216) (7268309357/2500000000) (9856643417/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (6817/512) ≤ t) (h4 : t ≤ (1711/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6817/512) ≤ t ∧ t ≤ (1711/128) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp81 rp82 h1 h2
  have hx2r : (2362592164935399219/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (592987412969793487/64000000000000000) := imul_nn (2362592164935399219/256000000000000000) (592987412969793487/64000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1544285/524288) (1563555/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3035/1024) (9635/524288) (by norm_num) hx2
  have hc2r : (-2468743261/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1961666411/2000000000) := cos_encl2 _ (3035/1024) (isub (-2468743261/2500000000) (-1961666411/2000000000) (imul_py (-2460620891/2500000000) (-1968164307/2000000000) pt24.1 hd2.1 (by norm_num)) (imul_px (-812237/250000000) (812237/250000000) pt24.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (317347283/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1948791579/10000000000) := sin_encl2 _ (3035/1024) (iadd (317347283/2000000000) (1948791579/10000000000) (imul_nn (1767614729/10000000000) (353582653/2000000000) pt24.2 hd2.1 (by norm_num)) (imul_nx (-90439157/5000000000) (90439157/5000000000) pt24.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2468743261/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1961666411/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (317347283/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1948791579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3343309869/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6499178941/10000000000) := imul_px (-3343309869/5000000000) (-6499178941/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (262850091/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (659790573/5000000000) := imul_nn (262850091/2500000000) (659790573/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1656690131/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3500821059/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (262850091/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (659790573/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp83 rp84 h1 h2
  have hx3r : (3744619985922076213/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1879725625912657289/128000000000000000) := imul_nn (3744619985922076213/256000000000000000) (1879725625912657289/128000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2160799/1048576) (2221921/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (535/256) (30561/1048576) (by norm_num) hx3
  have hc3r : (-2606799153/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4705359807/10000000000) := cos_encl2 _ (535/256) (isub (-2606799153/5000000000) (-4705359807/10000000000) (imul_py (-2480266241/5000000000) (-4958425631/10000000000) pt27.1 hd3.1 (by norm_num)) (imul_px (-7908307/312500000) (7908307/312500000) pt27.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2133664319/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4413748469/5000000000) := sin_encl2 _ (535/256) (iadd (2133664319/2500000000) (4413748469/5000000000) (imul_nn (867923319/1000000000) (135670641/156250000) pt27.2 hd3.1 (by norm_num)) (imul_nx (-72287957/5000000000) (72287957/5000000000) pt27.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2606799153/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4705359807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2133664319/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4413748469/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-351290991/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-490153351/2000000000) := imul_px (-351290991/1250000000) (-490153351/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (4445240147/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4758356843/10000000000) := imul_nn (4445240147/10000000000) (4758356843/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (251526167/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (32814197/312500000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5496640511/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6077937989/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp85 rp86 h1 h2
  have hx4r : (4725184329873968343/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (118597482593882729/6400000000000000) := imul_nn (4725184329873968343/256000000000000000) (118597482593882729/6400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (1544285/262144) (1563555/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (3035/512) (9635/262144) (by norm_num) hx4
  have hc4r : (924065339/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9502807407/10000000000) := cos_encl2 _ (3035/512) (isub (924065339/1000000000) (9502807407/10000000000) (imul_nn (4684282129/5000000000) (9374896539/10000000000) pt30.1 hd4.1 (by norm_num)) (imul_nx (-31977717/2500000000) (31977717/2500000000) pt30.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1912351049/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1566605071/5000000000) := sin_encl2 _ (3035/512) (iadd (-1912351049/5000000000) (-1566605071/5000000000) (imul_py (-3480131449/10000000000) (-3477780791/10000000000) pt30.2 hd4.1 (by norm_num)) (imul_px (-344570649/10000000000) (344570649/10000000000) pt30.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (924065339/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9502807407/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1912351049/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1566605071/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2028614007/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (87141157/200000000) := imul_nn (2028614007/5000000000) (87141157/200000000) hp4 hc4 (by norm_num)
  have hi4 : (-70145369/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-137567631/1000000000) := imul_px (-70145369/400000000) (-137567631/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (1140070087/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2703556077/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1871503143/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4702261679/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp87 rp88 h1 h2
  have hx5r : (10971538249056899439/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (275374826817626789/12800000000000000) := imul_nn (10971538249056899439/512000000000000000) (275374826817626789/12800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1352169/524288) (1396759/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (5369/2048) (22295/524288) (by norm_num) hx5
  have hc5r : (-355577517/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4229496841/5000000000) := cos_encl2 _ (5369/2048) (isub (-355577517/400000000) (-4229496841/5000000000) (imul_py (-1084767377/1250000000) (-8670292591/10000000000) pt33.1 hd5.1 (by norm_num)) (imul_px (-211298909/10000000000) (211298909/10000000000) pt33.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (4595368771/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1334481419/2500000000) := sin_encl2 _ (5369/2048) (iadd (4595368771/10000000000) (1334481419/2500000000) (imul_nn (2482200443/5000000000) (4968893561/10000000000) pt33.2 hd5.1 (by norm_num)) (imul_nx (-73806423/2000000000) (73806423/2000000000) pt33.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-355577517/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4229496841/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (4595368771/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1334481419/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-719008137/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-650631481/2000000000) := imul_px (-719008137/2000000000) (-650631481/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (883642813/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2158748409/10000000000) := imul_nn (883642813/5000000000) (2158748409/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (965239663/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2153954749/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (688786489/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (857626261/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp89 rp90 h1 h2
  have hx6r : (12214424301721283857/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (613140090370144979/25600000000000000) := imul_nn (12214424301721283857/512000000000000000) (613140090370144979/25600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2624973/524288) (2674739/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (10351/2048) (24883/524288) (by norm_num) hx6
  have hc6r : (1450503537/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1899540457/5000000000) := cos_encl2 _ (10351/2048) (isub (1450503537/5000000000) (1899540457/5000000000) (imul_nn (3348156433/10000000000) (670386311/2000000000) pt36.1 hd6.1 (by norm_num)) (imul_nx (-447149359/10000000000) (447149359/10000000000) pt36.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9580578837/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1850359757/2000000000) := sin_encl2 _ (10351/2048) (iadd (-9580578837/10000000000) (-1850359757/2000000000) (imul_py (-9421494301/10000000000) (-9410883321/10000000000) pt36.2 hd6.1 (by norm_num)) (imul_px (-19885567/1250000000) (19885567/1250000000) pt36.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1450503537/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1899540457/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9580578837/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1850359757/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1001201131/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1386655739/10000000000) := imul_nn (1001201131/10000000000) (1386655739/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-3496889097/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-3192998561/10000000000) := imul_px (-3496889097/10000000000) (-3192998561/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (983220397/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (442576311/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (402680563/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (3668011527/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp91 rp92 h1 h2
  have hx7r : (13265269486103701643/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (832363066258791261/32000000000000000) := imul_nn (13265269486103701643/512000000000000000) (832363066258791261/32000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (406683/524288) (460645/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (847/1024) (26981/524288) (by norm_num) hx7
  have hc7r : (638204471/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (285941453/400000000) := cos_encl2 _ (847/1024) (isub (638204471/1000000000) (285941453/400000000) (imul_nn (3380404163/5000000000) (6769772709/10000000000) pt39.1 hd7.1 (by norm_num)) (imul_px (-11836363/312500000) (11836363/312500000) pt39.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1750476503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7708426449/10000000000) := sin_encl2 _ (847/1024) (iadd (1750476503/2500000000) (7708426449/10000000000) (imul_nn (735029323/1000000000) (7360039231/10000000000) pt39.2 hd7.1 (by norm_num)) (imul_px (-174193609/5000000000) (174193609/5000000000) pt39.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (638204471/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (285941453/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1750476503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7708426449/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1004969091/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1196243813/5000000000) := imul_nn (1004969091/5000000000) (1196243813/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (551288767/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (515974573/2000000000) := imul_nn (551288767/2500000000) (515974573/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (124261843/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2966549057/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4218557883/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (780985549/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp93 rp94 h1 h2
  have hx8r : (14175552989625068117/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (3557924477815723897/128000000000000000) := imul_nn (14175552989625068117/512000000000000000) (3557924477815723897/128000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (669485/262144) (698323/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (5343/2048) (14419/262144) (by norm_num) hx8
  have hc8r : (-8893707059/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-520123827/625000000) := cos_encl2 _ (5343/2048) (isub (-8893707059/10000000000) (-520123827/625000000) (imul_py (-2153589933/2500000000) (-8601328559/10000000000) pt42.1 hd8.1 (by norm_num)) (imul_px (-279347327/10000000000) (279347327/10000000000) pt42.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (4597153969/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5552487149/10000000000) := sin_encl2 _ (5343/2048) (iadd (4597153969/10000000000) (5552487149/10000000000) (imul_nn (1014195849/2000000000) (5078661873/10000000000) pt42.2 hd8.1 (by norm_num)) (imul_nx (-118456319/2500000000) (118456319/2500000000) pt42.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8893707059/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-520123827/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (4597153969/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (5552487149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-690295347/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-151320169/625000000) := imul_px (-690295347/2500000000) (-151320169/625000000) hp8 hc8 (by norm_num)
  have hi8 : (334363703/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1723850817/10000000000) := imul_nn (334363703/2500000000) (1723850817/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (303799397/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (351197541/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1111202539/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7971735209/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp95 rp96 h1 h2
  have hx9r : (3744619985923657757/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (3759451251823796921/128000000000000000) := imul_nn (3744619985923657757/128000000000000000) (3759451251823796921/128000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2161167/524288) (2222065/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (8561/2048) (30449/524288) (by norm_num) hx9
  have hc9r : (-5574856879/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4565418623/10000000000) := cos_encl2 _ (8561/2048) (isub (-5574856879/10000000000) (-4565418623/10000000000) (imul_py (-2537208327/5000000000) (-158308089/312500000) pt45.1 hd9.1 (by norm_num)) (imul_nx (-20017609/400000000) (20017609/400000000) pt45.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8911567303/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1661524589/2000000000) := sin_encl2 _ (8561/2048) (iadd (-8911567303/10000000000) (-1661524589/2000000000) (imul_py (-2154215281/2500000000) (-2150582281/2500000000) pt45.2 hd9.1 (by norm_num)) (imul_nx (-294706179/10000000000) (294706179/10000000000) pt45.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-5574856879/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4565418623/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8911567303/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1661524589/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-80992071/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-619254041/5000000000) := imul_px (-80992071/500000000) (-619254041/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-647340647/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-45073887/200000000) := imul_px (-647340647/2500000000) (-45073887/200000000) hp9 hs9 (by norm_num)
  have hS9 : (-50580479/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (35522927/156250000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (2966650107/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (5718040859/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_nx (-248660489/2500000000) (177031677/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (39499323787/10000000000) (15286824859/2000000000) hT hI9 (by norm_num)
  have e3 := icmul (-728928639/500000000) (-5573286369/5000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (23926109051/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (32732291617/5000000000) := iadd (23926109051/10000000000) (32732291617/5000000000) (iadd (38504681831/10000000000) (19152788993/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2704474987/5000000000) (30389864049/10000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-625410719/2500000000) (-241040321/2000000000) hM hI9 (by norm_num)
  have f3 := icmul (-5826065823/2500000000) (-405664983/200000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (16079500781/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (56195770217/10000000000) := isub (16079500781/10000000000) (56195770217/10000000000) (isub (-4203748369/10000000000) (1315660277/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (125785977/2500000000) (354340311/5000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-1730624761/500000000) (-30006707781/10000000000) hT hi9 (by norm_num)
  have hY := iadd (-2131834457/625000000) (-29298027159/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-10826361991/5000000000) (-8245028901/5000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (915563329/10000000000) (1132846133/10000000000) hM hi9 (by norm_num)
  have hYI := isub (-4557114023/2000000000) (-17405621131/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-133/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-447353668213/2500000000) (-443757944107/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (8321533203/5000000000) (25063476563/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (219839120091/10000000000) (57971360093/2000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-3244921427/5000000000) (-468854809/1250000000) hwi hi9 (by norm_num)
  have hZ := iadd (213349277237/10000000000) (286105961993/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-4059885747/10000000000) (-82450289/400000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (5000473857/125000000) (463344340831/10000000000) hw hi9 (by norm_num)
  have hZI := isub (-233702113289/5000000000) (-80419833157/2000000000) g3 g4 (by norm_num)
  have hPR2 : (405505789/100000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (10646048521/1250000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (20454494433/10000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (15966353713/2500000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (405505789/100000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (20454494433/10000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (9/16) (19/32) (1711/128) (4874821/16777216) (405505789/100000000) (20454494433/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (6817/512) ≤ t) (h4 : t ≤ (1711/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6817/512) ≤ t ∧ t ≤ (1711/128) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp97 rp98 h1 h2
  have hx2r : (2362592164935399219/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (592987412969793487/64000000000000000) := imul_nn (2362592164935399219/256000000000000000) (592987412969793487/64000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1544285/524288) (1563555/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3035/1024) (9635/524288) (by norm_num) hx2
  have hc2r : (-2468743261/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1961666411/2000000000) := cos_encl2 _ (3035/1024) (isub (-2468743261/2500000000) (-1961666411/2000000000) (imul_py (-2460620891/2500000000) (-1968164307/2000000000) pt24.1 hd2.1 (by norm_num)) (imul_px (-812237/250000000) (812237/250000000) pt24.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (317347283/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1948791579/10000000000) := sin_encl2 _ (3035/1024) (iadd (317347283/2000000000) (1948791579/10000000000) (imul_nn (1767614729/10000000000) (353582653/2000000000) pt24.2 hd2.1 (by norm_num)) (imul_nx (-90439157/5000000000) (90439157/5000000000) pt24.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2468743261/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1961666411/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (317347283/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1948791579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3271669707/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-635991493/1000000000) := imul_px (-3271669707/5000000000) (-635991493/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (1028871021/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (161413159/1250000000) := imul_nn (1028871021/10000000000) (161413159/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (1728330293/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (364008507/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1028871021/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (161413159/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp99 rp100 h1 h2
  have hx3r : (3744619985922076213/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1879725625912657289/128000000000000000) := imul_nn (3744619985922076213/256000000000000000) (1879725625912657289/128000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2160799/1048576) (2221921/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (535/256) (30561/1048576) (by norm_num) hx3
  have hc3r : (-2606799153/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4705359807/10000000000) := cos_encl2 _ (535/256) (isub (-2606799153/5000000000) (-4705359807/10000000000) (imul_py (-2480266241/5000000000) (-4958425631/10000000000) pt27.1 hd3.1 (by norm_num)) (imul_px (-7908307/312500000) (7908307/312500000) pt27.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2133664319/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4413748469/5000000000) := sin_encl2 _ (535/256) (iadd (2133664319/2500000000) (4413748469/5000000000) (imul_nn (867923319/1000000000) (135670641/156250000) pt27.2 hd3.1 (by norm_num)) (imul_nx (-72287957/5000000000) (72287957/5000000000) pt27.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2606799153/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4705359807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2133664319/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4413748469/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2715482183/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2368055633/10000000000) := imul_px (-2715482183/10000000000) (-2368055633/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (536902173/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4597767079/10000000000) := imul_nn (536902173/1250000000) (4597767079/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (741178403/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1272029437/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1064817681/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5889072351/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp101 rp102 h1 h2
  have hx4r : (4725184329873968343/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (118597482593882729/6400000000000000) := imul_nn (4725184329873968343/256000000000000000) (118597482593882729/6400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (1544285/262144) (1563555/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (3035/512) (9635/262144) (by norm_num) hx4
  have hc4r : (924065339/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9502807407/10000000000) := cos_encl2 _ (3035/512) (isub (924065339/1000000000) (9502807407/10000000000) (imul_nn (4684282129/5000000000) (9374896539/10000000000) pt30.1 hd4.1 (by norm_num)) (imul_nx (-31977717/2500000000) (31977717/2500000000) pt30.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1912351049/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1566605071/5000000000) := sin_encl2 _ (3035/512) (iadd (-1912351049/5000000000) (-1566605071/5000000000) (imul_py (-3480131449/10000000000) (-3477780791/10000000000) pt30.2 hd4.1 (by norm_num)) (imul_px (-344570649/10000000000) (344570649/10000000000) pt30.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (924065339/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9502807407/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1912351049/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1566605071/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (777042967/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1043083237/2500000000) := imul_nn (777042967/2000000000) (1043083237/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-167928591/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-65867607/500000000) := imul_px (-167928591/1000000000) (-65867607/500000000) hp4 hs4 (by norm_num)
  have hS4 : (2313196619/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1088872477/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (728960499/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4571720211/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp103 rp104 h1 h2
  have hx5r : (10971538249056899439/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (275374826817626789/12800000000000000) := imul_nn (10971538249056899439/512000000000000000) (275374826817626789/12800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1352169/524288) (1396759/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (5369/2048) (22295/524288) (by norm_num) hx5
  have hc5r : (-355577517/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4229496841/5000000000) := cos_encl2 _ (5369/2048) (isub (-355577517/400000000) (-4229496841/5000000000) (imul_py (-1084767377/1250000000) (-8670292591/10000000000) pt33.1 hd5.1 (by norm_num)) (imul_px (-211298909/10000000000) (211298909/10000000000) pt33.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (4595368771/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1334481419/2500000000) := sin_encl2 _ (5369/2048) (iadd (4595368771/10000000000) (1334481419/2500000000) (imul_nn (2482200443/5000000000) (4968893561/10000000000) pt33.2 hd5.1 (by norm_num)) (imul_nx (-73806423/2000000000) (73806423/2000000000) pt33.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-355577517/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4229496841/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (4595368771/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1334481419/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3418700181/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3093586647/10000000000) := imul_px (-3418700181/10000000000) (-3093586647/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (840299213/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2052859543/10000000000) := imul_nn (840299213/5000000000) (2052859543/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1207693057/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1175387869/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (5325400921/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3312289877/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp105 rp106 h1 h2
  have hx6r : (12214424301721283857/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (613140090370144979/25600000000000000) := imul_nn (12214424301721283857/512000000000000000) (613140090370144979/25600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2624973/524288) (2674739/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (10351/2048) (24883/524288) (by norm_num) hx6
  have hc6r : (1450503537/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1899540457/5000000000) := cos_encl2 _ (10351/2048) (isub (1450503537/5000000000) (1899540457/5000000000) (imul_nn (3348156433/10000000000) (670386311/2000000000) pt36.1 hd6.1 (by norm_num)) (imul_nx (-447149359/10000000000) (447149359/10000000000) pt36.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9580578837/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1850359757/2000000000) := sin_encl2 _ (10351/2048) (iadd (-9580578837/10000000000) (-1850359757/2000000000) (imul_py (-9421494301/10000000000) (-9410883321/10000000000) pt36.2 hd6.1 (by norm_num)) (imul_px (-19885567/1250000000) (19885567/1250000000) pt36.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1450503537/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1899540457/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9580578837/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1850359757/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (236670463/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (40973351/312500000) := imul_nn (236670463/2500000000) (40973351/312500000) hp6 hc6 (by norm_num)
  have hi6 : (-165323531/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1509563711/5000000000) := imul_px (-165323531/500000000) (-1509563711/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2154374909/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (366192297/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2018930301/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (901363083/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp107 rp108 h1 h2
  have hx7r : (13265269486103701643/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (832363066258791261/32000000000000000) := imul_nn (13265269486103701643/512000000000000000) (832363066258791261/32000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (406683/524288) (460645/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (847/1024) (26981/524288) (by norm_num) hx7
  have hc7r : (638204471/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (285941453/400000000) := cos_encl2 _ (847/1024) (isub (638204471/1000000000) (285941453/400000000) (imul_nn (3380404163/5000000000) (6769772709/10000000000) pt39.1 hd7.1 (by norm_num)) (imul_px (-11836363/312500000) (11836363/312500000) pt39.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1750476503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7708426449/10000000000) := sin_encl2 _ (847/1024) (iadd (1750476503/2500000000) (7708426449/10000000000) (imul_nn (735029323/1000000000) (7360039231/10000000000) pt39.2 hd7.1 (by norm_num)) (imul_px (-174193609/5000000000) (174193609/5000000000) pt39.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (638204471/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (285941453/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1750476503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7708426449/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1891356243/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (2251336423/10000000000) := imul_nn (1891356243/10000000000) (2251336423/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1037527881/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2427666369/10000000000) := imul_nn (1037527881/5000000000) (2427666369/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (252858197/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5913259393/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4093986063/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6033118701/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp109 rp110 h1 h2
  have hx8r : (14175552989625068117/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (3557924477815723897/128000000000000000) := imul_nn (14175552989625068117/512000000000000000) (3557924477815723897/128000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (669485/262144) (698323/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (5343/2048) (14419/262144) (by norm_num) hx8
  have hc8r : (-8893707059/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-520123827/625000000) := cos_encl2 _ (5343/2048) (isub (-8893707059/10000000000) (-520123827/625000000) (imul_py (-2153589933/2500000000) (-8601328559/10000000000) pt42.1 hd8.1 (by norm_num)) (imul_px (-279347327/10000000000) (279347327/10000000000) pt42.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (4597153969/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5552487149/10000000000) := sin_encl2 _ (5343/2048) (iadd (4597153969/10000000000) (5552487149/10000000000) (imul_nn (1014195849/2000000000) (5078661873/10000000000) pt42.2 hd8.1 (by norm_num)) (imul_nx (-118456319/2500000000) (118456319/2500000000) pt42.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8893707059/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-520123827/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (4597153969/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (5552487149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2587458149/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-56719869/250000000) := imul_px (-2587458149/10000000000) (-56719869/250000000) hp8 hc8 (by norm_num)
  have hi8 : (62665359/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1615392549/10000000000) := imul_nn (62665359/500000000) (1615392549/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1458273003/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3644464633/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5347293243/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6118809/8000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-740281879/5000000000) (-68356547/1250000000) hM hS8 (by norm_num)
  have e2 := imul_nn (71196285229/10000000000) (4089563359/400000000) hT hI8 (by norm_num)
  have e3 := icmul (-2587458149/1250000000) (-56719869/31250000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (49016056279/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (83541873519/10000000000) := iadd (49016056279/10000000000) (83541873519/10000000000) (iadd (69715721471/10000000000) (101692231599/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (19416107541/10000000000) (48716242087/10000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-194200481/625000000) (-1002617483/5000000000) hM hI8 (by norm_num)
  have f3 := icmul (62665359/62500000) (1615392549/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (1699640423/2000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (41796992343/10000000000) := isub (1699640423/2000000000) (41796992343/10000000000) (isub (21421342507/10000000000) (51823449783/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (170159607/2000000000) (525577437/5000000000) hM hr8 (by norm_num)
  have u2 := imul_nn (16687099699/10000000000) (21593255089/10000000000) hT hi8 (by norm_num)
  have hY := iadd (8768948867/5000000000) (22644409963/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-34587038227/10000000000) (-15103880741/5000000000) hT hr8 (by norm_num)
  have v2 := imul_py (-82031653/1250000000) (-29374387/625000000) hM hi8 (by norm_num)
  have hYI := isub (-6823409607/2000000000) (-14775754129/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-57/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-894678039551/5000000000) (-887486591339/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (24964599609/10000000000) (1711/512) hT h2s (by norm_num)
  have g1 := imul_nx (31461327/781250) (231494198417/5000000000) hw hr8 (by norm_num)
  have g2 := imul_nn (3128831193/10000000000) (5398313773/10000000000) hwi hi8 (by norm_num)
  have hZ := iadd (405833816793/10000000000) (468386710607/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-8646759557/10000000000) (-5663955277/10000000000) hwi hr8 (by norm_num)
  have g4 := imul_py (-289051247769/10000000000) (-44491732683/2000000000) hw hi8 (by norm_num)
  have hZI := isub (106905951929/5000000000) (70846823123/2500000000) g3 g4 (by norm_num)
  have hPR2 : (5240160861/1250000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (9956494111/1250000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1020046543/400000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (2472298693/400000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5240160861/1250000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1020046543/400000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (19/32) (5/8) (1711/128) (2440509/8388608) (5240160861/1250000000) (1020046543/400000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (421/32) ≤ t) (h4 : t ≤ (6763/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (421/32) ≤ t ∧ t ≤ (6763/512) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp112 rp113 h1 h2
  have hx2r : (145907481507672447/16000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2343877191066460171/256000000000000000) := imul_nn (145907481507672447/16000000000000000) (2343877191066460171/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1486897/524288) (1506255/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (2923/1024) (9679/524288) (by norm_num) hx2
  have hc2r : (-9642966877/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9536778277/10000000000) := cos_encl2 _ (2923/1024) (isub (-9642966877/10000000000) (-9536778277/10000000000) (imul_py (-1918137949/2000000000) (-9589055409/10000000000) pt111.1 hd2.1 (by norm_num)) (imul_px (-13069283/2500000000) (13069283/2500000000) pt111.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (2654187207/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (3008781569/10000000000) := sin_encl2 _ (2923/1024) (iadd (2654187207/10000000000) (3008781569/10000000000) (imul_nn (353905389/1250000000) (88491427/312500000) pt111.2 hd2.1 (by norm_num)) (imul_nx (-35411181/2000000000) (35411181/2000000000) pt111.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9642966877/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9536778277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (2654187207/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3008781569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6252691779/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5921659951/10000000000) := imul_px (-6252691779/10000000000) (-5921659951/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (824030591/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (390190779/2000000000) := imul_nn (824030591/5000000000) (390190779/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3747308221/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4078340049/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (824030591/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (390190779/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp115 rp116 h1 h2
  have hx3r : (231257886764440969/16000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7429914908268440237/512000000000000000) := imul_nn (231257886764440969/16000000000000000) (7429914908268440237/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (989251/524288) (1019837/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (981/512) (15293/524288) (by norm_num) hx3
  have hc3r : (-365851189/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-777027347/2500000000) := cos_encl2 _ (981/512) (isub (-365851189/1000000000) (-777027347/2500000000) (imul_py (-3384030453/10000000000) (-135303633/400000000) pt114.1 hd3.1 (by norm_num)) (imul_px (-274481437/10000000000) (274481437/10000000000) pt114.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (930730039/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1901744341/2000000000) := sin_encl2 _ (981/512) (iadd (930730039/1000000000) (1901744341/2000000000) (imul_nn (4703004727/5000000000) (9410012641/10000000000) pt114.2 hd3.1 (by norm_num)) (imul_nx (-12338633/1250000000) (12338633/1250000000) pt114.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-365851189/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-777027347/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (930730039/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1901744341/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-73648479/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-292082343/2000000000) := imul_px (-73648479/400000000) (-292082343/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (4373234281/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1196358847/2500000000) := imul_nn (4373234281/10000000000) (1196358847/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (953048123/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1308964167/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6021295463/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6736389283/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp118 rp119 h1 h2
  have hx4r : (291814963015540659/16000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (468775438212991757/25600000000000000) := imul_nn (291814963015540659/16000000000000000) (468775438212991757/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (5947333/1048576) (6024251/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (11691/2048) (38459/1048576) (by norm_num) hx4
  have hc4r : (8188598539/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1718596273/2000000000) := cos_encl2 _ (11691/2048) (isub (8188598539/10000000000) (1718596273/2000000000) (imul_nn (8387967119/10000000000) (1678722557/2000000000) pt117.1 hd4.1 (by norm_num)) (imul_nx (-9968429/500000000) (9968429/500000000) pt117.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-5743595111/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5124227827/10000000000) := sin_encl2 _ (11691/2048) (iadd (-5743595111/10000000000) (-5124227827/10000000000) (imul_py (-1358934887/2500000000) (-543208339/1000000000) pt117.2 hd4.1 (by norm_num)) (imul_px (-307855563/10000000000) (307855563/10000000000) pt117.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8188598539/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1718596273/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-5743595111/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-5124227827/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (631427067/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3612904947/10000000000) := imul_nn (631427067/2000000000) (3612904947/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1207442581/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-395131857/2000000000) := imul_px (-1207442581/5000000000) (-395131857/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (5063231581/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6230833281/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3606410301/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2380364999/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp121 rp122 h1 h2
  have hx5r : (677573361134363307/32000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1088462860179783737/51200000000000000) := imul_nn (677573361134363307/32000000000000000) (1088462860179783737/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2437529/1048576) (2526823/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (303/128) (44647/1048576) (by norm_num) hx5
  have hc5r : (-7446120303/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3422071259/5000000000) := cos_encl2 _ (303/128) (isub (-7446120303/10000000000) (-3422071259/5000000000) (imul_py (-7148371313/10000000000) (-1785472877/2500000000) pt120.1 hd5.1 (by norm_num)) (imul_px (-29774899/1000000000) (29774899/1000000000) pt120.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (3341101293/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3648639073/5000000000) := sin_encl2 _ (303/128) (iadd (3341101293/5000000000) (3648639073/5000000000) (imul_nn (1746642731/2500000000) (437056863/625000000) pt120.2 hd5.1 (by norm_num)) (imul_nx (-152184169/5000000000) (152184169/5000000000) pt120.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-7446120303/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3422071259/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (3341101293/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (3648639073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-680791297/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-226348181/1000000000) := imul_px (-680791297/2500000000) (-226348181/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (2209925343/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2668731233/10000000000) := imul_nn (2209925343/10000000000) (2668731233/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2340066393/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3967351471/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1454083911/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (7429461231/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp124 rp125 h1 h2
  have hx6r : (754330736544617941/32000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2423533858079071007/102400000000000000) := imul_nn (754330736544617941/32000000000000000) (2423533858079071007/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (4952681/1048576) (5051799/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (4885/1024) (49559/1048576) (by norm_num) hx6
  have hc6r : (108378967/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (13158683/125000000) := cos_encl2 _ (4885/1024) (isub (108378967/10000000000) (13158683/125000000) (imul_nn (29010621/500000000) (580861187/10000000000) pt123.1 hd6.1 (by norm_num)) (imul_nx (-471833453/10000000000) (471833453/10000000000) pt123.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-78207571/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4972256133/5000000000) := sin_encl2 _ (4885/1024) (iadd (-78207571/78125000) (-4972256133/5000000000) (imul_py (-9983115761/10000000000) (-9971965593/10000000000) pt123.2 hd6.1 (by norm_num)) (imul_px (-27453327/10000000000) (27453327/10000000000) pt123.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (108378967/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (13158683/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-78207571/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4972256133/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (494067/156250000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (171762391/5000000000) := imul_nn (494067/156250000) (171762391/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-3266738929/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2901377977/10000000000) := imul_px (-3266738929/10000000000) (-2901377977/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2371686681/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4310876253/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (509919343/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2264041627/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp127 rp128 h1 h2
  have hx7r : (819228172751893559/32000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3290047584516776913/128000000000000000) := imul_nn (819228172751893559/32000000000000000) (3290047584516776913/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (122719/262144) (149665/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (133/256) (13473/262144) (by norm_num) hx7
  have hc7r : (8413890703/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1787136897/2000000000) := cos_encl2 _ (133/256) (isub (8413890703/10000000000) (1787136897/2000000000) (imul_nn (8669055219/10000000000) (8680519969/10000000000) pt126.1 hd7.1 (by norm_num)) (imul_px (-63791129/2500000000) (63791129/2500000000) pt126.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (282002303/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5410871869/10000000000) := sin_encl2 _ (133/256) (iadd (282002303/625000000) (5410871869/10000000000) (imul_nn (2479087893/5000000000) (4964732931/10000000000) pt126.2 hd7.1 (by norm_num)) (imul_px (-223069469/5000000000) (223069469/5000000000) pt126.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (8413890703/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1787136897/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (282002303/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (5410871869/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (441592531/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (2648144977/10000000000) := imul_nn (441592531/2000000000) (2648144977/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (236808611/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (160354511/1000000000) := imul_nn (236808611/2000000000) (160354511/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (572456167/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (695902123/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (373363977/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1532907091/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-1304816481/5000000000) (-1431140417/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (3070043639/625000000) (40496291627/5000000000) hT hI7 (by norm_num)
  have e3 := icmul (3091147717/2000000000) (18537014839/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (61966803847/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (24524614419/2500000000) := iadd (61966803847/10000000000) (24524614419/2500000000) (iadd (23255532631/5000000000) (79561442837/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7531376447/1250000000) (91921602693/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-2299360637/10000000000) (-291690607/2500000000) hM hI7 (by norm_num)
  have f3 := icmul (1657660277/2000000000) (1122481577/1000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (25096479117/5000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (17186532389/2000000000) := isub (25096479117/5000000000) (17186532389/2000000000) (isub (15354443501/2500000000) (9422096333/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-993054367/10000000000) (-689988329/10000000000) hM hr7 (by norm_num)
  have u2 := imul_nn (7788783221/5000000000) (21181202303/10000000000) hT hi7 (by norm_num)
  have hY := iadd (583380483/400000000) (10245606987/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (29048508679/10000000000) (4372413203/1250000000) hT hr7 (by norm_num)
  have v2 := imul_py (-601329417/10000000000) (-185006727/5000000000) hM hi7 (by norm_num)
  have hYI := isub (29418522133/10000000000) (35580635041/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-25/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-174735080719/1000000000) (-177441/1024) hm hsq (by norm_num)
  have hwi := imul_nn (421/128) (49533691407/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-57840478289/1250000000) (-15304027401/400000000) hw hr7 (by norm_num)
  have g2 := imul_nn (389439161/1000000000) (496434429/625000000) hwi hi7 (by norm_num)
  have hZ := iadd (-229414717351/5000000000) (-374657734161/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (7262127169/10000000000) (1311723961/1000000000) hwi hr7 (by norm_num)
  have g4 := imul_py (-280195584233/10000000000) (-51293404229/2500000000) hw hi7 (by norm_num)
  have hZI := isub (42487148817/2000000000) (293312823843/10000000000) g3 g4 (by norm_num)
  have hPR2 : (11564735421/2500000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (86345990519/10000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (17465818833/5000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (74715220211/10000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11564735421/2500000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (17465818833/5000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (5/8) (11/16) (6763/512) (4972031/16777216) (11564735421/2500000000) (17465818833/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (6763/512) ≤ t) (h4 : t ≤ (3395/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6763/512) ≤ t ∧ t ≤ (3395/256) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp112 rp113 h1 h2
  have hx2r : (2343877191060305841/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (235323467800403143/25600000000000000) := imul_nn (2343877191060305841/256000000000000000) (235323467800403143/25600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1505813/524288) (1525227/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (185/64) (9707/524288) (by norm_num) hx2
  have hc2r : (-973270517/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-96390859/100000000) := cos_encl2 _ (185/64) (isub (-973270517/1000000000) (-96390859/100000000) (imul_py (-2421681417/2500000000) (-4842532701/5000000000) pt129.1 hd2.1 (by norm_num)) (imul_px (-22989751/5000000000) (22989751/5000000000) pt129.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (287955291/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1331380161/5000000000) := sin_encl2 _ (185/64) (iadd (287955291/1250000000) (1331380161/5000000000) (imul_nn (2482988501/10000000000) (2483414149/10000000000) pt129.2 hd2.1 (by norm_num)) (imul_nx (-179346173/10000000000) (179346173/10000000000) pt129.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-973270517/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-96390859/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (287955291/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1331380161/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-50487039/80000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5985185697/10000000000) := imul_px (-50487039/80000000) (-5985185697/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (178799723/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (863293413/5000000000) := imul_nn (178799723/1250000000) (863293413/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (29512961/80000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4014814303/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (178799723/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (863293413/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp115 rp116 h1 h2
  have hx3r : (3714957454128062407/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (745957744006250321/51200000000000000) := imul_nn (3714957454128062407/256000000000000000) (745957744006250321/51200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2039609/1048576) (2100423/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4043/2048) (30407/1048576) (by norm_num) hx3
  have hc3r : (-4191500771/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-365641899/1000000000) := cos_encl2 _ (4043/2048) (isub (-4191500771/10000000000) (-365641899/1000000000) (imul_py (-156991399/400000000) (-1961567393/5000000000) pt130.1 hd3.1 (by norm_num)) (imul_px (-66678949/2500000000) (66678949/2500000000) pt130.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4539966127/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (145491003/156250000) := sin_encl2 _ (4043/2048) (iadd (4539966127/5000000000) (145491003/156250000) (imul_nn (9193744641/10000000000) (1839522361/2000000000) pt130.2 hd3.1 (by norm_num)) (imul_nx (-113812387/10000000000) (113812387/10000000000) pt130.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4191500771/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-365641899/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4539966127/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (145491003/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-84377929/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-429511679/2500000000) := imul_px (-84377929/400000000) (-429511679/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (266650031/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4686141863/10000000000) := imul_nn (266650031/625000000) (4686141863/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (15796719/100000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2296767587/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (142419957/250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6412728689/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp118 rp119 h1 h2
  have hx4r : (4687754382123756477/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (47064693560050481/2560000000000000) := imul_nn (4687754382123756477/256000000000000000) (47064693560050481/2560000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6024245/1048576) (6100939/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (11841/2048) (38347/1048576) (by norm_num) hx4
  have hc4r : (8587222477/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4472335897/5000000000) := cos_encl2 _ (11841/2048) (isub (8587222477/10000000000) (4472335897/5000000000) (imul_nn (8763015249/10000000000) (4384439511/5000000000) pt131.1 hd4.1 (by norm_num)) (imul_nx (-43948193/2500000000) (43948193/2500000000) pt131.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-5127631931/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1120763017/2500000000) := sin_encl2 _ (11841/2048) (iadd (-5127631931/10000000000) (-1120763017/2500000000) (imul_py (-480694921/1000000000) (-4803734789/10000000000) pt131.2 hd4.1 (by norm_num)) (imul_px (-320682721/10000000000) (320682721/10000000000) pt131.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8587222477/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4472335897/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-5127631931/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1120763017/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (132433033/400000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (940193153/2500000000) := imul_nn (132433033/400000000) (940193153/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-2155904451/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-864226157/5000000000) := imul_px (-2155904451/10000000000) (-864226157/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (195619909/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6057540199/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3540893829/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (37474211/80000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp121 rp122 h1 h2
  have hx5r : (10884628601785508421/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (109280834254335821/5120000000000000) := imul_nn (10884628601785508421/512000000000000000) (109280834254335821/5120000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2526525/1048576) (2616003/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2511/1024) (44739/1048576) (by norm_num) hx5
  have hc5r : (-319496061/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3718784369/5000000000) := cos_encl2 _ (2511/1024) (isub (-319496061/400000000) (-3718784369/5000000000) (imul_py (-771599673/1000000000) (-7708973533/10000000000) pt132.1 hd5.1 (by norm_num)) (imul_px (-54280959/2000000000) (54280959/2000000000) pt132.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1205216073/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3345149227/5000000000) := sin_encl2 _ (2511/1024) (iadd (1205216073/2000000000) (3345149227/5000000000) (imul_nn (158882361/250000000) (6361084379/10000000000) pt132.2 hd5.1 (by norm_num)) (imul_nx (-13168563/400000000) (13168563/400000000) pt132.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-319496061/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3718784369/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1205216073/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (3345149227/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2921120381/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1229869301/5000000000) := imul_px (-2921120381/10000000000) (-1229869301/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (1992933849/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (122337453/500000000) := imul_nn (1992933849/10000000000) (122337453/500000000) hp5 hs5 (by norm_num)
  have hS5 : (30771521/156250000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3597801597/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2766913839/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1426205087/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp124 rp125 h1 h2
  have hx6r : (12117669290383019323/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (243320935921290731/10240000000000000) := imul_nn (12117669290383019323/512000000000000000) (243320935921290731/10240000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (315737/65536) (321959/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (2491/512) (3111/65536) (by norm_num) hx6
  have hc6r : (210325491/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (995838239/5000000000) := cos_encl2 _ (2491/512) (isub (210325491/2000000000) (995838239/5000000000) (imul_nn (95049641/625000000) (1522509677/10000000000) pt133.1 hd6.1 (by norm_num)) (imul_nx (-469166801/10000000000) (469166801/10000000000) pt133.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-995569233/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9800009281/10000000000) := sin_encl2 _ (2491/512) (iadd (-995569233/1000000000) (-9800009281/10000000000) (imul_py (-4941709327/5000000000) (-9872282957/10000000000) pt133.2 hd6.1 (by norm_num)) (imul_px (-18068419/2500000000) (18068419/2500000000) pt133.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (210325491/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (995838239/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-995569233/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9800009281/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (19176209/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (32497089/500000000) := imul_nn (19176209/625000000) (32497089/500000000) hp6 hc6 (by norm_num)
  have hi6 : (-812207763/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-571843653/2000000000) := imul_px (-812207763/2500000000) (-571843653/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (142262293/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4247743377/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1142498313/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (427180717/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp127 rp128 h1 h2
  have hx7r : (13160190338054765177/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (330318247802290629/12800000000000000) := imul_nn (13160190338054765177/512000000000000000) (330318247802290629/12800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (598477/1048576) (706099/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (637/1024) (53811/1048576) (by norm_num) hx7
  have hc7r : (3908498059/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8425778557/10000000000) := cos_encl2 _ (637/1024) (isub (3908498059/5000000000) (8425778557/10000000000) (imul_nn (1623207357/2000000000) (812673789/1000000000) pt134.1 hd7.1 (by norm_num)) (imul_px (-299040667/10000000000) (299040667/10000000000) pt134.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (675308319/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (249769531/400000000) := sin_encl2 _ (637/1024) (iadd (675308319/1250000000) (249769531/400000000) (imul_nn (2909757929/5000000000) (5827188969/10000000000) pt134.2 hd7.1 (by norm_num)) (imul_px (-208524653/5000000000) (208524653/5000000000) pt134.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (3908498059/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (8425778557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (675308319/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (249769531/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1025663163/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (2497031223/10000000000) := imul_nn (1025663163/5000000000) (2497031223/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1417708503/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1850518363/10000000000) := imul_nn (1417708503/10000000000) (1850518363/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2163761507/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (33723873/50000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3702705129/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6122325533/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-101171619/400000000) (-1352350941/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (24454487097/5000000000) (16238511863/2000000000) hT hI7 (by norm_num)
  have e3 := icmul (7179642141/5000000000) (17479218561/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (60738968001/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (19463885387/2000000000) := iadd (60738968001/10000000000) (19463885387/2000000000) (iadd (46379683719/10000000000) (39920104187/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (28581091937/5000000000) (44723651889/5000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-91834883/400000000) (-144636919/1250000000) hM hI7 (by norm_num)
  have f3 := icmul (9923959521/10000000000) (12953628541/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (9073130137/2000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (20454804083/2500000000) := isub (9073130137/2000000000) (20454804083/2500000000) (isub (29159639613/5000000000) (91743175853/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-936386709/10000000000) (-160259869/2500000000) hM hr7 (by norm_num)
  have u2 := imul_nn (2340811183/1250000000) (3067631759/1250000000) hT hi7 (by norm_num)
  have hY := iadd (3558020551/2000000000) (5975003649/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (6773984347/2500000000) (3311492579/1000000000) hT hr7 (by norm_num)
  have v2 := imul_py (-693944387/10000000000) (-443033907/10000000000) hM hi7 (by norm_num)
  have hYI := isub (5507794259/2000000000) (33808870177/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-25/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-880654983521/5000000000) (-1746725807189/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (33022460937/10000000000) (49731445313/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-439804598109/10000000000) (-358310463259/10000000000) hw hr7 (by norm_num)
  have g2 := imul_nn (2340811183/5000000000) (4601447639/5000000000) hwi hi7 (by norm_num)
  have hZ := iadd (-435122975743/10000000000) (-349107567981/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3386992173/5000000000) (3104524293/2500000000) hwi hr7 (by norm_num)
  have g4 := imul_py (-65186728739/2000000000) (-123817401463/5000000000) hw hi7 (by norm_num)
  have hZI := isub (31801098409/1250000000) (338351740867/10000000000) g3 g4 (by norm_num)
  have hPR2 : (43608925277/10000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (84268333083/10000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (15744945817/5000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (72077727601/10000000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (43608925277/10000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (15744945817/5000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (5/8) (11/16) (3395/256) (4972031/16777216) (43608925277/10000000000) (15744945817/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (421/32) ≤ t) (h4 : t ≤ (3395/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (421/32) ≤ t ∧ t ≤ (3395/256) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp136 rp137 h1 h2
  have hx2r : (145907481507672447/16000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (235323467800403143/25600000000000000) := imul_nn (145907481507672447/16000000000000000) (235323467800403143/25600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1486869/524288) (1525227/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (5883/2048) (19179/524288) (by norm_num) hx2
  have hc2r : (-19018581/19531250) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1907319643/2000000000) := cos_encl2 _ (5883/2048) (isub (-19018581/19531250) (-1907319643/2000000000) (imul_py (-4820140467/5000000000) (-9633830753/10000000000) pt135.1 hd2.1 (by norm_num)) (imul_px (-48616269/5000000000) (48616269/5000000000) pt135.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1151786871/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (3010655171/10000000000) := sin_encl2 _ (5883/2048) (iadd (1151786871/5000000000) (3010655171/10000000000) (imul_nn (2656225239/10000000000) (1329001837/5000000000) pt135.2 hd2.1 (by norm_num)) (imul_nx (-352651497/10000000000) (352651497/10000000000) pt135.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-19018581/19531250) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1907319643/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1151786871/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3010655171/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-604630511/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5670493907/10000000000) := imul_px (-604630511/1000000000) (-5670493907/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1369712823/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1869403293/10000000000) := imul_nn (1369712823/10000000000) (1869403293/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (395369489/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4329506093/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1369712823/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1869403293/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp139 rp140 h1 h2
  have hx3r : (231257886764440969/16000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (745957744006250321/51200000000000000) := imul_nn (231257886764440969/16000000000000000) (745957744006250321/51200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (247365/131072) (262587/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (249/128) (7611/131072) (by norm_num) hx3
  have hc3r : (-4198646513/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1555815849/5000000000) := cos_encl2 _ (249/128) (isub (-4198646513/10000000000) (-1555815849/5000000000) (imul_py (-1829111409/5000000000) (-3652055393/10000000000) pt138.1 hd3.1 (by norm_num)) (imul_px (-108084739/2000000000) (108084739/2000000000) pt138.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (9078733573/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9519270457/10000000000) := sin_encl2 _ (249/128) (iadd (9078733573/10000000000) (9519270457/10000000000) (imul_nn (371646271/400000000) (1861369451/2000000000) pt138.2 hd3.1 (by norm_num)) (imul_nx (-106211601/5000000000) (106211601/5000000000) pt138.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4198646513/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1555815849/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (9078733573/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9519270457/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-986412587/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1365045439/10000000000) := imul_px (-986412587/5000000000) (-1365045439/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1991380257/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4472835791/10000000000) := imul_nn (1991380257/5000000000) (4472835791/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (495217429/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1482230327/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5352473337/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1585559771/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp142 rp143 h1 h2
  have hx4r : (291814963015540659/16000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (47064693560050481/2560000000000000) := imul_nn (291814963015540659/16000000000000000) (47064693560050481/2560000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (5947477/1048576) (6100907/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (5883/1024) (76715/1048576) (by norm_num) hx4
  have hc4r : (4094543703/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (8961937997/10000000000) := cos_encl2 _ (5883/1024) (isub (4094543703/5000000000) (8961937997/10000000000) (imul_nn (8564022109/10000000000) (4293501647/5000000000) pt141.1 hd4.1 (by norm_num)) (imul_nx (-374934703/10000000000) (374934703/10000000000) pt141.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-5753015251/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4482830281/10000000000) := sin_encl2 _ (5883/1024) (iadd (-5753015251/10000000000) (-4482830281/10000000000) (imul_py (-1281195107/2500000000) (-319441569/625000000) pt141.2 hd4.1 (by norm_num)) (imul_px (-628234823/10000000000) (628234823/10000000000) pt141.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4094543703/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8961937997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-5753015251/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-4482830281/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (723819587/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1727650517/5000000000) := imul_nn (723819587/2500000000) (1727650517/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-2218091617/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-31698383/200000000) := imul_px (-2218091617/10000000000) (-31698383/200000000) hp4 hs4 (by norm_num)
  have hS4 : (152379627/312500000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (802470211/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (78359543/250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2378659967/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp145 rp146 h1 h2
  have hx5r : (677573361134363307/32000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (109280834254335821/5120000000000000) := imul_nn (677573361134363307/32000000000000000) (109280834254335821/5120000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2437529/1048576) (2615911/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (4935/2048) (89191/1048576) (by norm_num) hx5
  have hc5r : (-800734773/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3421766009/5000000000) := cos_encl2 _ (4935/2048) (isub (-800734773/1000000000) (-3421766009/5000000000) (imul_py (-7438895091/10000000000) (-7411984657/10000000000) pt144.1 hd5.1 (by norm_num)) (imul_px (-568452639/10000000000) (568452639/10000000000) pt144.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (6026103981/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3657886231/5000000000) := sin_encl2 _ (4935/2048) (iadd (6026103981/10000000000) (3657886231/5000000000) (imul_nn (3329425097/5000000000) (6683026249/10000000000) pt144.2 hd5.1 (by norm_num)) (imul_nx (-632746213/10000000000) (632746213/10000000000) pt144.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-800734773/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3421766009/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (6026103981/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (3657886231/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-529635443/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2046692269/10000000000) := imul_px (-529635443/2000000000) (-2046692269/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1802224407/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (48389211/200000000) := imul_nn (1802224407/10000000000) (48389211/200000000) hp5 hs5 (by norm_num)
  have hS5 : (2227970849/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4373069419/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4936606127/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1794195121/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp148 rp149 h1 h2
  have hx6r : (754330736544617941/32000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (243320935921290731/10240000000000000) := imul_nn (754330736544617941/32000000000000000) (243320935921290731/10240000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (4952715/1048576) (5151093/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (9867/2048) (99189/1048576) (by norm_num) hx6
  have hc6r : (26868301/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (996774277/5000000000) := cos_encl2 _ (9867/2048) (isub (26868301/2500000000) (996774277/5000000000) (imul_nn (104815561/1000000000) (263216537/2500000000) pt147.1 hd6.1 (by norm_num)) (imul_nx (-470341203/5000000000) (470341203/5000000000) pt147.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-5022007003/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4900166451/5000000000) := sin_encl2 _ (9867/2048) (iadd (-5022007003/5000000000) (-4900166451/5000000000) (imul_py (-9944419183/10000000000) (-395997109/400000000) pt147.2 hd6.1 (by norm_num)) (imul_px (-99594823/10000000000) (99594823/10000000000) pt147.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (26868301/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (996774277/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-5022007003/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4900166451/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (28034091/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (581631721/10000000000) := imul_nn (28034091/10000000000) (581631721/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-293041127/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2556390087/10000000000) := imul_px (-293041127/1000000000) (-2556390087/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (112800247/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (247735057/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2006194857/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4620390397/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp151 rp152 h1 h2
  have hx7r : (819228172751893559/32000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (330318247802290629/12800000000000000) := imul_nn (819228172751893559/32000000000000000) (330318247802290629/12800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (122719/262144) (176545/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (1169/2048) (26913/262144) (by norm_num) hx7
  have hc7r : (3907817537/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2242347677/2500000000) := cos_encl2 _ (1169/2048) (isub (3907817537/5000000000) (2242347677/2500000000) (imul_nn (8370340001/10000000000) (8414685781/10000000000) pt150.1 hd7.1 (by norm_num)) (imul_px (-554704927/10000000000) (554704927/10000000000) pt150.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4510692889/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6266953817/10000000000) := sin_encl2 _ (1169/2048) (iadd (4510692889/10000000000) (6266953817/10000000000) (imul_nn (1343646541/2500000000) (2701530271/5000000000) pt150.2 hd7.1 (by norm_num)) (imul_px (-34555731/400000000) (34555731/400000000) pt150.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (3907817537/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2242347677/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4510692889/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (6266953817/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (363220593/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (36777171/156250000) := imul_nn (363220593/2000000000) (36777171/156250000) hp7 hc7 (by norm_num)
  have hi7 : (524070191/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (411142009/2500000000) := imul_nn (524070191/5000000000) (411142009/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (814421581/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1827110021/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3054335239/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6264958433/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-2283887527/10000000000) (-31813343/312500000) hM hS7 (by norm_num)
  have e2 := imul_nn (10045899497/2500000000) (83084116719/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (2542544151/2000000000) (257440197/156250000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (3163276951/625000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (98542262351/10000000000) := iadd (3163276951/625000000) (98542262351/10000000000) (iadd (37899710461/10000000000) (82066089743/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (428589357/80000000) (3028827403/312500000) hT hS7 (by norm_num)
  have f2 := imul_py (-1957799511/10000000000) (-763583809/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (3668491337/5000000000) (2877994063/2500000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (21412638591/5000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (91543293733/10000000000) := isub (21412638591/5000000000) (91543293733/10000000000) (isub (27168626717/5000000000) (98880276407/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-36777171/500000000) (-454025741/10000000000) hM hr7 (by norm_num)
  have u2 := imul_nn (137895969/100000000) (21809798759/10000000000) hT hi7 (by norm_num)
  have hY := iadd (326351337/250000000) (10677886509/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (23893104633/10000000000) (31214623887/10000000000) hT hr7 (by norm_num)
  have v2 := imul_py (-64240939/1250000000) (-52407019/2000000000) hM hi7 (by norm_num)
  have hYI := isub (1509696233/625000000) (31728551399/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-15/64) (-11/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-880537796021/5000000000) (-177417/1024) hm hsq (by norm_num)
  have hwi := imul_nn (1263/256) (3395/512) hT h2s (by norm_num)
  have g1 := imul_py (-25906951277/625000000) (-19665987533/625000000) hw hr7 (by norm_num)
  have g2 := imul_nn (5171098837/10000000000) (545244969/500000000) hwi hi7 (by norm_num)
  have hZ := iadd (-81868024319/2000000000) (-75937725287/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (8959914237/10000000000) (1950913993/1250000000) hwi hr7 (by norm_num)
  have g4 := imul_py (-144810431383/5000000000) (-22699941669/1250000000) hw hi7 (by norm_num)
  have hZI := isub (190559447589/10000000000) (30522817471/1000000000) g3 g4 (by norm_num)
  have hPR2 : (35061448021/10000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (17679830691/2000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (14614783167/5000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (10387424077/1250000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (35061448021/10000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (14614783167/5000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (11/16) (3/4) (3395/256) (4402661/16777216) (35061448021/10000000000) (14614783167/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (3395/256) ≤ t) (h4 : t ≤ (6817/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3395/256) ≤ t ∧ t ≤ (6817/512) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp112 rp113 h1 h2
  have hx2r : (235323467799785253/25600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2362592164941602689/256000000000000000) := imul_nn (235323467799785253/25600000000000000) (2362592164941602689/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1525049/524288) (1544391/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (5995/2048) (9671/524288) (by norm_num) hx2
  have hc2r : (-2452598047/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4865128691/5000000000) := cos_encl2 _ (5995/2048) (isub (-2452598047/2500000000) (-4865128691/5000000000) (imul_py (-4885577977/5000000000) (-610593351/625000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-19618117/5000000000) (19618117/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (973244779/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (2307328309/10000000000) := sin_encl2 _ (5995/2048) (iadd (973244779/5000000000) (2307328309/10000000000) (imul_nn (425345599/2000000000) (132943117/625000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-180238437/10000000000) (180238437/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2452598047/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4865128691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (973244779/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2307328309/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1272250737/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1510449173/2500000000) := imul_px (-1272250737/2000000000) (-1510449173/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (302157839/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (149611763/1000000000) := imul_nn (302157839/2500000000) (149611763/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (727749263/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (989550827/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (302157839/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (149611763/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp115 rp116 h1 h2
  have hx3r : (372978872002506931/25600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7489239971856566183/512000000000000000) := imul_nn (372978872002506931/25600000000000000) (7489239971856566183/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1050209/524288) (1080735/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2081/1024) (15263/524288) (by norm_num) hx3
  have hc3r : (-1178241161/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4189733071/10000000000) := cos_encl2 _ (2081/1024) (isub (-1178241161/2500000000) (-4189733071/10000000000) (imul_py (-1113073047/2500000000) (-4450405527/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-32584057/1250000000) (32584057/1250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (441037873/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4541890413/5000000000) := sin_encl2 _ (2081/1024) (iadd (441037873/500000000) (4541890413/5000000000) (imul_nn (8950371977/10000000000) (8954166309/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-129614517/10000000000) (129614517/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1178241161/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4189733071/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (441037873/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4541890413/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2371884307/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1968635751/10000000000) := imul_px (-2371884307/10000000000) (-1968635751/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (518077709/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4571576241/10000000000) := imul_nn (518077709/1250000000) (4571576241/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (158357751/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1989567557/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1338313257/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6067693871/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp118 rp119 h1 h2
  have hx4r : (470646935599886241/25600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (472518432988017863/25600000000000000) := imul_nn (470646935599886241/25600000000000000) (472518432988017863/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (3050451/524288) (3088941/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (11991/2048) (19245/524288) (by norm_num) hx4
  have hc4r : (446928819/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4624773797/5000000000) := cos_encl2 _ (11991/2048) (isub (446928819/500000000) (4624773797/5000000000) (imul_nn (9090997623/10000000000) (9097126351/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-152421243/10000000000) (152421243/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-4486311443/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-953914731/2500000000) := sin_encl2 _ (11991/2048) (iadd (-4486311443/10000000000) (-953914731/2500000000) (imul_py (-4152383913/10000000000) (-2074793227/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-33392753/1000000000) (33392753/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (446928819/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4624773797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-4486311443/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-953914731/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (344629123/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3888957143/10000000000) := imul_nn (344629123/1000000000) (3888957143/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-943131151/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-735568581/5000000000) := imul_px (-943131151/5000000000) (-735568581/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2356576619/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (58785247/100000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1733495363/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4596556709/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp121 rp122 h1 h2
  have hx5r : (1092808342542120393/51200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1097153824906932683/51200000000000000) := imul_nn (1092808342542120393/51200000000000000) (1097153824906932683/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2615157/1048576) (2704523/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (5195/2048) (44683/1048576) (by norm_num) hx5
  have hc5r : (-4233769757/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1993839503/2500000000) := cos_encl2 _ (5195/2048) (isub (-4233769757/5000000000) (-1993839503/2500000000) (imul_py (-822518273/1000000000) (-2054428699/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-15147299/625000000) (15147299/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1066344621/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1207577359/2000000000) := sin_encl2 _ (5195/2048) (iadd (1066344621/2000000000) (1207577359/2000000000) (imul_nn (284111153/500000000) (142184671/250000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-70099991/2000000000) (70099991/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4233769757/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1993839503/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1066344621/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1207577359/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3096714517/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2637595249/10000000000) := imul_px (-3096714517/10000000000) (-2637595249/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (352659467/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (220815169/1000000000) := imul_nn (352659467/2000000000) (220815169/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (1616438721/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3240929451/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (5230288061/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (6804708399/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp124 rp125 h1 h2
  have hx6r : (1216604679605215159/51200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2442884860346743613/102400000000000000) := imul_nn (1216604679605215159/51200000000000000) (2442884860346743613/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2575407/524288) (2624977/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (10157/2048) (24785/524288) (by norm_num) hx6
  have hc6r : (496165079/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (363018969/1250000000) := cos_encl2 _ (10157/2048) (isub (496165079/2500000000) (363018969/1250000000) (imul_nn (1221519791/5000000000) (1222886243/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-229189633/5000000000) (229189633/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1226489833/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9569842919/10000000000) := sin_encl2 _ (10157/2048) (iadd (-1226489833/1250000000) (-9569842919/10000000000) (imul_py (-4848149053/5000000000) (-9685463477/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-57810279/5000000000) (57810279/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (496165079/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (363018969/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1226489833/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9569842919/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (579037923/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (947708917/10000000000) := imul_nn (579037923/10000000000) (947708917/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-50029899/156250000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2792065689/10000000000) := imul_px (-50029899/156250000) (-2792065689/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (548869161/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (130894949/312500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (81134981/400000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (401264271/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp127 rp128 h1 h2
  have hx7r : (1321272991207923341/51200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3316317371529035667/128000000000000000) := imul_nn (1321272991207923341/51200000000000000) (3316317371529035667/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (705927/1048576) (813689/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (371/512) (53881/1048576) (by norm_num) hx7
  have hc7r : (7137097483/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7828185411/10000000000) := cos_encl2 _ (371/512) (isub (7137097483/10000000000) (7828185411/10000000000) (imul_nn (934712359/1250000000) (3743792011/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-340601389/10000000000) (340601389/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1246986051/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1402635809/2000000000) := sin_encl2 _ (371/512) (iadd (1246986051/2000000000) (1402635809/2000000000) (imul_nn (1323935841/2000000000) (1325686019/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-7694979/200000000) (7694979/200000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (7137097483/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (7828185411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1246986051/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1402635809/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (936454089/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (289991353/1250000000) := imul_nn (936454089/5000000000) (289991353/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (204520323/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1039199341/5000000000) := imul_nn (204520323/1250000000) (1039199341/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2034192411/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (813571149/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3664537109/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (380690087/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp153 rp154 h1 h2
  have hx8r : (1411940806799973779/51200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14175552989637515959/512000000000000000) := imul_nn (1411940806799973779/51200000000000000) (14175552989637515959/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2562883/1048576) (2677949/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2559/1024) (57533/1048576) (by norm_num) hx8
  have hc8r : (-208359629/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3832370157/5000000000) := cos_encl2 _ (2559/1024) (isub (-208359629/250000000) (-3832370157/5000000000) (imul_py (-4002793941/5000000000) (-999192199/1250000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-164398639/5000000000) (164398639/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (69303419/125000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3215895403/5000000000) := sin_encl2 _ (2559/1024) (iadd (69303419/125000000) (3215895403/5000000000) (imul_nn (5983522071/10000000000) (1198508451/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-439248551/10000000000) (439248551/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-208359629/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3832370157/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (69303419/125000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3215895403/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2272178887/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-22936801/125000000) := imul_px (-2272178887/10000000000) (-22936801/125000000) hp8 hc8 (by norm_num)
  have hi8 : (1327302877/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (175348019/1000000000) := imul_nn (1327302877/10000000000) (175348019/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (359241187/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (584203139/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2495919993/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3922260791/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-1752609417/10000000000) (-280657177/5000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (66200377939/10000000000) (26111378723/2500000000) hT hI8 (by norm_num)
  have e3 := icmul (-2272178887/1250000000) (-22936801/15625000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (23135168713/5000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (44602323949/5000000000) := iadd (23135168713/5000000000) (44602323949/5000000000) (iadd (32223884261/5000000000) (51942100269/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (23820777927/10000000000) (31113381239/5000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-1470847797/5000000000) (-311989999/2000000000) hM hI8 (by norm_num)
  have f3 := icmul (1327302877/1250000000) (175348019/125000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (5676443201/5000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (3409377191/625000000) := isub (5676443201/5000000000) (3409377191/625000000) (isub (12690363961/5000000000) (8146057259/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (22936801/400000000) (852067083/10000000000) hM hr8 (by norm_num)
  have u2 := imul_nn (352046349/200000000) (5836657449/2500000000) hT hi8 (by norm_num)
  have hY := iadd (727029499/400000000) (24198696879/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-30252819283/10000000000) (-2433451231/1000000000) hT hr8 (by norm_num)
  have v2 := imul_py (-5137149/78125000) (-414782149/10000000000) hM hi8 (by norm_num)
  have hYI := isub (-14919018567/5000000000) (-11838478619/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-25/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1775324745179/10000000000) (-1760684967041/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3395/1024) (49929199219/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (323075845701/10000000000) (403385540357/10000000000) hw hr8 (by norm_num)
  have g2 := imul_nn (2200289681/5000000000) (4377493087/5000000000) hwi hi8 (by norm_num)
  have hZ := iadd (327476425063/10000000000) (412140526531/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-177262613/156250000) (-6083628077/10000000000) hwi hr8 (by norm_num)
  have g4 := imul_py (-311299677149/10000000000) (-14606013889/625000000) hw hi8 (by norm_num)
  have hZI := isub (13896963437/625000000) (19076003067/625000000) g3 g4 (by norm_num)
  have hPR2 : (37582201747/10000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (42204954823/5000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (25507525593/10000000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (18162096867/2500000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (37582201747/10000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (25507525593/10000000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (5/8) (11/16) (6817/512) (4573923/16777216) (37582201747/10000000000) (25507525593/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

end RB2_H_c6
end EM

#print axioms EM.RB2_H_c6.tile0
#print axioms EM.RB2_H_c6.tile1
#print axioms EM.RB2_H_c6.tile2
#print axioms EM.RB2_H_c6.tile3
#print axioms EM.RB2_H_c6.tile4
#print axioms EM.RB2_H_c6.tile5
#print axioms EM.RB2_H_c6.tile6
#print axioms EM.RB2_H_c6.tile7
#print axioms EM.RB2_H_c6.tile8
#print axioms EM.RB2_H_c6.tile9
