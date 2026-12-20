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
namespace RB2_H_c60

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

theorem pt0 : ((-969030909/1000000000) ≤ Real.cos (6945/2048) ∧ Real.cos (6945/2048) ≤ (-9690309089/10000000000)) ∧ ((-2469394611/10000000000) ≤ Real.sin (6945/2048) ∧ Real.sin (6945/2048) ≤ (-246939461/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11515159/16777216) ≤ (((2:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (139/256) 139 256 (11515159/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (721649/1048576) :=
  rpow_hi 2 (by norm_num) (69/128) 138 256 (721649/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-465344807/500000000) ≤ Real.cos (5667/2048) ∧ Real.cos (5667/2048) ≤ (-9306896139/10000000000)) ∧ ((1829049223/5000000000) ≤ Real.sin (5667/2048) ∧ Real.sin (5667/2048) ≤ (3658098447/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (2309925/4194304) ≤ (((3:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (139/256) 139 256 (2309925/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (9279441/16777216) :=
  rpow_hi 3 (by norm_num) (69/128) 138 256 (9279441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((8780503323/10000000000) ≤ Real.cos (511/1024) ∧ Real.cos (511/1024) ≤ (2195125831/2500000000)) ∧ ((4785682959/10000000000) ≤ Real.sin (511/1024) ∧ Real.sin (511/1024) ≤ (59821037/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3951755/8388608) ≤ (((4:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (139/256) 139 256 (3951755/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3973215/8388608) :=
  rpow_hi 4 (by norm_num) (69/128) 138 256 (3973215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1781160597/2000000000) ≤ Real.cos (7401/2048) ∧ Real.cos (7401/2048) ≤ (-1113225373/1250000000)) ∧ ((-4548260459/10000000000) ≤ Real.sin (7401/2048) ∧ Real.sin (7401/2048) ≤ (-2274130229/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3500829/8388608) ≤ (((5:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (139/256) 139 256 (3500829/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1761455/4194304) :=
  rpow_hi 5 (by norm_num) (69/128) 138 256 (1761455/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((1984399777/2000000000) ≤ Real.cos (3153/512) ∧ Real.cos (3153/512) ≤ (4960999443/5000000000)) ∧ ((-623285273/5000000000) ≤ Real.sin (3153/512) ∧ Real.sin (3153/512) ≤ (-249314109/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (1585433/4194304) ≤ (((6:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (139/256) 139 256 (1585433/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (6386279/16777216) :=
  rpow_hi 6 (by norm_num) (69/128) 138 256 (6386279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-4404134531/10000000000) ≤ Real.cos (4151/2048) ∧ Real.cos (4151/2048) ≤ (-440413453/1000000000)) ∧ ((4488975357/5000000000) ≤ Real.sin (4151/2048) ∧ Real.sin (4151/2048) ≤ (1795590143/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2916271/8388608) ≤ (((7:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (139/256) 139 256 (2916271/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2938525/8388608) :=
  rpow_hi 7 (by norm_num) (69/128) 138 256 (2938525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-7326805147/10000000000) ≤ Real.cos (7967/2048) ∧ Real.cos (7967/2048) ≤ (-3663402573/5000000000)) ∧ ((-6805727467/10000000000) ≤ Real.sin (7967/2048) ∧ Real.sin (7967/2048) ≤ (-3402863733/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5424629/16777216) ≤ (((8:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (139/256) 139 256 (5424629/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5468877/16777216) :=
  rpow_hi 8 (by norm_num) (69/128) 138 256 (5468877/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((7323663151/10000000000) ≤ Real.cos (5667/1024) ∧ Real.cos (5667/1024) ≤ (457728947/625000000)) ∧ ((-3404554231/5000000000) ≤ Real.sin (5667/1024) ∧ Real.sin (5667/1024) ≤ (-6809108461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5088571/16777216) ≤ (((9:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (139/256) 139 256 (5088571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5132439/16777216) :=
  rpow_hi 9 (by norm_num) (69/128) 138 256 (5132439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((7506971089/10000000000) ≤ Real.cos (739/1024) ∧ Real.cos (739/1024) ≤ (750697109/1000000000)) ∧ ((3303232699/5000000000) ≤ Real.sin (739/1024) ∧ Real.sin (739/1024) ≤ (6606465399/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4805637/16777216) ≤ (((10:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (139/256) 139 256 (4805637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4849061/16777216) :=
  rpow_hi 10 (by norm_num) (69/128) 138 256 (4849061/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-92526359/200000000) ≤ Real.cos (2101/1024) ∧ Real.cos (2101/1024) ≤ (-4626317949/10000000000)) ∧ ((8865505187/10000000000) ≤ Real.sin (2101/1024) ∧ Real.sin (2101/1024) ≤ (2216376297/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1140817/4194304) ≤ (((11:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (139/256) 139 256 (1140817/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4606217/16777216) :=
  rpow_hi 11 (by norm_num) (69/128) 138 256 (4606217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9922573189/10000000000) ≤ Real.cos (6689/2048) ∧ Real.cos (6689/2048) ≤ (-2480643297/2500000000)) ∧ ((-124199087/1000000000) ≤ Real.sin (6689/2048) ∧ Real.sin (6689/2048) ≤ (-1241990869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (1088173/4194304) ≤ (((12:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (139/256) 139 256 (1088173/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4395153/16777216) :=
  rpow_hi 12 (by norm_num) (69/128) 138 256 (4395153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-807950729/2500000000) ≤ Real.cos (8977/2048) ∧ Real.cos (8977/2048) ≤ (-646360583/2000000000)) ∧ ((-946337413/1000000000) ≤ Real.sin (8977/2048) ∧ Real.sin (8977/2048) ≤ (-9463374129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4167573/16777216) ≤ (((13:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (139/256) 139 256 (4167573/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (526193/2097152) :=
  rpow_hi 13 (by norm_num) (69/128) 138 256 (526193/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((3242376399/5000000000) ≤ Real.cos (1387/256) ∧ Real.cos (1387/256) ≤ (6484752799/10000000000)) ∧ ((-1522471427/2000000000) ≤ Real.sin (1387/256) ∧ Real.sin (1387/256) ≤ (-3806178567/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2001603/8388608) ≤ (((14:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (139/256) 139 256 (2001603/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4044693/16777216) :=
  rpow_hi 14 (by norm_num) (69/128) 138 256 (4044693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((9952354167/10000000000) ≤ Real.cos (25/256) ∧ Real.cos (25/256) ≤ (1244044271/1250000000)) ∧ ((195002207/2000000000) ≤ Real.sin (25/256) ∧ Real.sin (25/256) ≤ (243752759/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (241001/1048576) ≤ (((15:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (139/256) 139 256 (241001/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (974257/4194304) :=
  rpow_hi 15 (by norm_num) (69/128) 138 256 (974257/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((1353835873/2500000000) ≤ Real.cos (2045/2048) ∧ Real.cos (2045/2048) ≤ (5415343493/10000000000)) ∧ ((4203393119/5000000000) ≤ Real.sin (2045/2048) ∧ Real.sin (2045/2048) ≤ (8406786239/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (116351/524288) ≤ (((16:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (139/256) 139 256 (116351/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (940945/4194304) :=
  rpow_hi 16 (by norm_num) (69/128) 138 256 (940945/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-2705172137/10000000000) ≤ Real.cos (1889/1024) ∧ Real.cos (1889/1024) ≤ (-338146517/1250000000)) ∧ ((481357569/500000000) ≤ Real.sin (1889/1024) ∧ Real.sin (1889/1024) ≤ (9627151381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (900667/4194304) ≤ (((17:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (139/256) 139 256 (900667/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1821383/8388608) :=
  rpow_hi 17 (by norm_num) (69/128) 138 256 (1821383/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-8778208191/10000000000) ≤ Real.cos (5411/2048) ∧ Real.cos (5411/2048) ≤ (-877820819/1000000000)) ∧ ((4789891539/10000000000) ≤ Real.sin (5411/2048) ∧ Real.sin (5411/2048) ≤ (239494577/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (109143/524288) ≤ (((18:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (139/256) 139 256 (109143/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3532237/16777216) :=
  rpow_hi 18 (by norm_num) (69/128) 138 256 (3532237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9675673719/10000000000) ≤ Real.cos (6957/2048) ∧ Real.cos (6957/2048) ≤ (-4837836859/5000000000)) ∧ ((-2526131051/10000000000) ≤ Real.sin (6957/2048) ∧ Real.sin (6957/2048) ≤ (-50522621/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3391535/16777216) ≤ (((19:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (139/256) 139 256 (3391535/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1715387/8388608) :=
  rpow_hi 19 (by norm_num) (69/128) 138 256 (1715387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-2821545007/5000000000) ≤ Real.cos (8423/2048) ∧ Real.cos (8423/2048) ≤ (-5643090013/10000000000)) ∧ ((-4127818283/5000000000) ≤ Real.sin (8423/2048) ∧ Real.sin (8423/2048) ≤ (-1651127313/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (1649191/8388608) ≤ (((20:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (139/256) 139 256 (1649191/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (834303/4194304) :=
  rpow_hi 20 (by norm_num) (69/128) 138 256 (834303/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((81465951/1000000000) ≤ Real.cos (4909/1024) ∧ Real.cos (4909/1024) ≤ (814659511/10000000000)) ∧ ((-4983380627/5000000000) ≤ Real.sin (4909/1024) ∧ Real.sin (4909/1024) ≤ (-9966761253/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (1606075/8388608) ≤ (((21:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (139/256) 139 256 (1606075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (406323/2097152) :=
  rpow_hi 21 (by norm_num) (69/128) 138 256 (406323/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((41701801/62500000) ≤ Real.cos (11147/2048) ∧ Real.cos (11147/2048) ≤ (6672288161/10000000000)) ∧ ((-744852809/1000000000) ≤ Real.sin (11147/2048) ∧ Real.sin (11147/2048) ≤ (-7448528089/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3132031/16777216) ≤ (((22:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (139/256) 139 256 (3132031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1585041/8388608) :=
  rpow_hi 22 (by norm_num) (69/128) 138 256 (1585041/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((2439902421/2500000000) ≤ Real.cos (6209/1024) ∧ Real.cos (6209/1024) ≤ (1951921937/2000000000)) ∧ ((-1089726893/5000000000) ≤ Real.sin (6209/1024) ∧ Real.sin (6209/1024) ≤ (-435890757/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3057341/16777216) ≤ (((23:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (139/256) 139 256 (3057341/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3095023/16777216) :=
  rpow_hi 23 (by norm_num) (69/128) 138 256 (3095023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((9306863549/10000000000) ≤ Real.cos (767/2048) ∧ Real.cos (767/2048) ≤ (186137271/200000000)) ∧ ((45727267/125000000) ≤ Real.sin (767/2048) ∧ Real.sin (767/2048) ≤ (3658181361/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (746875/4194304) ≤ (((24:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (139/256) 139 256 (746875/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (378103/2097152) :=
  rpow_hi 24 (by norm_num) (69/128) 138 256 (378103/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((5866764609/10000000000) ≤ Real.cos (1933/2048) ∧ Real.cos (1933/2048) ≤ (586676461/1000000000)) ∧ ((4049107093/5000000000) ≤ Real.sin (1933/2048) ∧ Real.sin (1933/2048) ≤ (8098214187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (2922011/16777216) ≤ (((25:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (139/256) 139 256 (2922011/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (739747/4194304) :=
  rpow_hi 25 (by norm_num) (69/128) 138 256 (739747/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((197536643/2500000000) ≤ Real.cos (3055/2048) ∧ Real.cos (3055/2048) ≤ (790146573/10000000000)) ∧ ((9968734543/10000000000) ≤ Real.sin (3055/2048) ∧ Real.sin (3055/2048) ≤ (623045909/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (1430221/8388608) ≤ (((26:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (139/256) 139 256 (1430221/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2897085/16777216) :=
  rpow_hi 26 (by norm_num) (69/128) 138 256 (2897085/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-2162528837/5000000000) ≤ Real.cos (4133/2048) ∧ Real.cos (4133/2048) ≤ (-4325057673/10000000000)) ∧ ((9016311669/10000000000) ≤ Real.sin (4133/2048) ∧ Real.sin (4133/2048) ≤ (901631167/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (2802423/16777216) ≤ (((27:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (139/256) 139 256 (2802423/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((27:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2838741/16777216) :=
  rpow_hi 27 (by norm_num) (69/128) 138 256 (2838741/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-8163614363/10000000000) ≤ Real.cos (5173/2048) ∧ Real.cos (5173/2048) ≤ (-4081807181/5000000000)) ∧ ((5775413451/10000000000) ≤ Real.sin (5173/2048) ∧ Real.sin (5173/2048) ≤ (1443853363/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (686907/4194304) ≤ (((28:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (139/256) 139 256 (686907/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((28:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2783631/16777216) :=
  rpow_hi 28 (by norm_num) (69/128) 138 256 (2783631/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-1240095701/1250000000) ≤ Real.cos (193/64) ∧ Real.cos (193/64) ≤ (-9920765607/10000000000)) ∧ ((251269557/2000000000) ≤ Real.sin (193/64) ∧ Real.sin (193/64) ≤ (628173893/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (673943/4194304) ≤ (((29:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (139/256) 139 256 (673943/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((29:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1365735/8388608) :=
  rpow_hi 29 (by norm_num) (69/128) 138 256 (1365735/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-9403370107/10000000000) ≤ Real.cos (7145/2048) ∧ Real.cos (7145/2048) ≤ (-4701685053/5000000000)) ∧ ((-680488961/2000000000) ≤ Real.sin (7145/2048) ∧ Real.sin (7145/2048) ≤ (-850611201/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (2646603/16777216) ≤ (((30:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (139/256) 139 256 (2646603/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((30:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2682005/16777216) :=
  rpow_hi 30 (by norm_num) (69/128) 138 256 (2682005/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-6933300409/10000000000) ≤ Real.cos (4041/1024) ∧ Real.cos (4041/1024) ≤ (-866662551/1250000000)) ∧ ((-3603100937/5000000000) ≤ Real.sin (4041/1024) ∧ Real.sin (4041/1024) ≤ (-7206201873/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (649975/4194304) ≤ (((31:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (139/256) 139 256 (649975/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((31:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2635015/16777216) :=
  rpow_hi 31 (by norm_num) (69/128) 138 256 (2635015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-634333593/2000000000) ≤ Real.cos (4495/1024) ∧ Real.cos (4495/1024) ≤ (-792916991/2500000000)) ∧ ((-4741848857/5000000000) ≤ Real.sin (4495/1024) ∧ Real.sin (4495/1024) ≤ (-9483697713/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (1277733/8388608) ≤ (((32:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 32 (by norm_num) (139/256) 139 256 (1277733/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((32:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1295151/8388608) :=
  rpow_hi 32 (by norm_num) (69/128) 138 256 (1295151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((1062576991/10000000000) ≤ Real.cos (9869/2048) ∧ Real.cos (9869/2048) ≤ (33205531/312500000)) ∧ ((-2485846563/2500000000) ≤ Real.sin (9869/2048) ∧ Real.sin (9869/2048) ≤ (-9943386251/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (628281/4194304) ≤ (((33:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 33 (by norm_num) (139/256) 139 256 (628281/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((33:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2547689/16777216) :=
  rpow_hi 33 (by norm_num) (69/128) 138 256 (2547689/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 140 256 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((2:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2878791/4194304) :=
  rpow_hi 2 (by norm_num) (139/256) 139 256 (2878791/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 140 256 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((3:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (9239705/16777216) :=
  rpow_hi 3 (by norm_num) (139/256) 139 256 (9239705/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 140 256 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((4:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (7903515/16777216) :=
  rpow_hi 4 (by norm_num) (139/256) 139 256 (7903515/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 140 256 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((5:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (7001663/16777216) :=
  rpow_hi 5 (by norm_num) (139/256) 139 256 (7001663/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 140 256 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((6:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (6341737/16777216) :=
  rpow_hi 6 (by norm_num) (139/256) 139 256 (6341737/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 140 256 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((7:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (5832547/16777216) :=
  rpow_hi 7 (by norm_num) (139/256) 139 256 (5832547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 140 256 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((8:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2712317/8388608) :=
  rpow_hi 8 (by norm_num) (139/256) 139 256 (2712317/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 140 256 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((9:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (79509/262144) :=
  rpow_hi 9 (by norm_num) (139/256) 139 256 (79509/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (35/64) 140 256 (2381303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((10:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2402821/8388608) :=
  rpow_hi 10 (by norm_num) (139/256) 139 256 (2402821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (35/64) 140 256 (1130181/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((11:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (4563273/16777216) :=
  rpow_hi 11 (by norm_num) (139/256) 139 256 (4563273/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (35/64) 140 256 (2155323/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((12:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (4352697/16777216) :=
  rpow_hi 12 (by norm_num) (139/256) 139 256 (4352697/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (35/64) 140 256 (4126025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((13:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2083789/8388608) :=
  rpow_hi 13 (by norm_num) (139/256) 139 256 (2083789/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (35/64) 140 256 (3962149/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((14:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (4003211/16777216) :=
  rpow_hi 14 (by norm_num) (139/256) 139 256 (4003211/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (35/64) 140 256 (3815441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((15:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (3856021/16777216) :=
  rpow_hi 15 (by norm_num) (139/256) 139 256 (3856021/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (35/64) 140 256 (3683125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((16:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (3723237/16777216) :=
  rpow_hi 16 (by norm_num) (139/256) 139 256 (3723237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (35/64) 140 256 (3563017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((17:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (3602673/16777216) :=
  rpow_hi 17 (by norm_num) (139/256) 139 256 (3602673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (35/64) 140 256 (3453365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((18:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (3492581/16777216) :=
  rpow_hi 18 (by norm_num) (139/256) 139 256 (3492581/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (35/64) 140 256 (1676375/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((19:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (847885/4194304) :=
  rpow_hi 19 (by norm_num) (139/256) 139 256 (847885/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (35/64) 140 256 (3260009/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((20:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (3298387/16777216) :=
  rpow_hi 20 (by norm_num) (139/256) 139 256 (3298387/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (35/64) 140 256 (3174175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((21:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (3212155/16777216) :=
  rpow_hi 21 (by norm_num) (139/256) 139 256 (3212155/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (3094441/16777216) ≤ (((22:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (35/64) 140 256 (3094441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((22:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (783009/4194304) :=
  rpow_hi 22 (by norm_num) (139/256) 139 256 (783009/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (3020123/16777216) ≤ (((23:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 23 (by norm_num) (35/64) 140 256 (3020123/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((23:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (1528673/8388608) :=
  rpow_hi 23 (by norm_num) (139/256) 139 256 (1528673/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (1475321/8388608) ≤ (((24:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 24 (by norm_num) (35/64) 140 256 (1475321/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((24:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2987505/16777216) :=
  rpow_hi 24 (by norm_num) (139/256) 139 256 (2987505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (721375/4194304) ≤ (((25:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 25 (by norm_num) (35/64) 140 256 (721375/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((25:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (91313/524288) :=
  rpow_hi 25 (by norm_num) (139/256) 139 256 (91313/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (706067/4194304) ≤ (((26:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 26 (by norm_num) (35/64) 140 256 (706067/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((26:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2860447/16777216) :=
  rpow_hi 26 (by norm_num) (139/256) 139 256 (2860447/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (2766575/16777216) ≤ (((27:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 27 (by norm_num) (35/64) 140 256 (2766575/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((27:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (700607/4194304) :=
  rpow_hi 27 (by norm_num) (139/256) 139 256 (700607/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (2712095/16777216) ≤ (((28:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 28 (by norm_num) (35/64) 140 256 (2712095/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((28:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2747633/16777216) :=
  rpow_hi 28 (by norm_num) (139/256) 139 256 (2747633/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (2660545/16777216) ≤ (((29:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 29 (by norm_num) (35/64) 140 256 (2660545/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((29:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2695777/16777216) :=
  rpow_hi 29 (by norm_num) (139/256) 139 256 (2695777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (2611673/16777216) ≤ (((30:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 30 (by norm_num) (35/64) 140 256 (2611673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((30:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (165413/1048576) :=
  rpow_hi 30 (by norm_num) (139/256) 139 256 (165413/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (1282629/8388608) ≤ (((31:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 31 (by norm_num) (35/64) 140 256 (1282629/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((31:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2599905/16777216) :=
  rpow_hi 31 (by norm_num) (139/256) 139 256 (2599905/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (2521103/16777216) ≤ (((32:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 32 (by norm_num) (35/64) 140 256 (2521103/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((32:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2555471/16777216) :=
  rpow_hi 32 (by norm_num) (139/256) 139 256 (2555471/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt158 : ((-968181219/1000000000) ≤ Real.cos (869/256) ∧ Real.cos (869/256) ≤ (-9681812189/10000000000)) ∧ ((-156406331/625000000) ≤ Real.sin (869/256) ∧ Real.sin (869/256) ≤ (-500500259/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp159 : (11577685/16777216) ≤ (((2:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (137/256) 137 256 (11577685/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 136 256 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt161 : ((-932640979/1000000000) ≤ Real.cos (2839/1024) ∧ Real.cos (2839/1024) ≤ (-9326409789/10000000000)) ∧ ((3608057709/10000000000) ≤ Real.sin (2839/1024) ∧ Real.sin (2839/1024) ≤ (360805771/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp162 : (582459/1048576) ≤ (((3:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (137/256) 137 256 (582459/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 136 256 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt164 : ((546723987/625000000) ≤ Real.cos (259/512) ∧ Real.cos (259/512) ≤ (8747583793/10000000000)) ∧ ((2422796823/5000000000) ≤ Real.sin (259/512) ∧ Real.sin (259/512) ≤ (4845593647/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp165 : (7989573/16777216) ≤ (((4:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (137/256) 137 256 (7989573/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 136 256 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt167 : ((-221749957/250000000) ≤ Real.cos (7417/2048) ∧ Real.cos (7417/2048) ≤ (-8869998279/10000000000)) ∧ ((-18037881/39062500) ≤ Real.sin (7417/2048) ∧ Real.sin (7417/2048) ≤ (-923539507/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp168 : (3545125/8388608) ≤ (((5:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (137/256) 137 256 (3545125/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 136 256 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt170 : ((9932571707/10000000000) ≤ Real.cos (6315/1024) ∧ Real.cos (6315/1024) ≤ (2483142927/2500000000)) ∧ ((-579659227/5000000000) ≤ Real.sin (6315/1024) ∧ Real.sin (6315/1024) ≤ (-1159318453/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp171 : (6431129/16777216) ≤ (((6:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (137/256) 137 256 (6431129/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 136 256 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt173 : ((-4487235343/10000000000) ≤ Real.cos (2085/1024) ∧ Real.cos (2085/1024) ≤ (-2243617671/5000000000)) ∧ ((8936706271/10000000000) ≤ Real.sin (2085/1024) ∧ Real.sin (2085/1024) ≤ (279272071/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp174 : (185059/524288) ≤ (((7:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (137/256) 137 256 (185059/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 136 256 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt176 : ((-3628317951/5000000000) ≤ Real.cos (1997/512) ∧ Real.cos (1997/512) ≤ (-7256635901/10000000000)) ∧ ((-6880496741/10000000000) ≤ Real.sin (1997/512) ∧ Real.sin (1997/512) ≤ (-344024837/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp177 : (5513475/16777216) ≤ (((8:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (137/256) 137 256 (5513475/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 136 256 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt179 : ((7396383913/10000000000) ≤ Real.cos (2839/512) ∧ Real.cos (2839/512) ≤ (3698191957/5000000000)) ∧ ((-6730044949/10000000000) ≤ Real.sin (2839/512) ∧ Real.sin (2839/512) ≤ (-1682511237/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp180 : (2588337/8388608) ≤ (((9:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (137/256) 137 256 (2588337/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 136 256 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt182 : ((1858076387/2500000000) ≤ Real.cos (1501/2048) ∧ Real.cos (1501/2048) ≤ (7432305549/10000000000)) ∧ ((334517691/500000000) ≤ Real.sin (1501/2048) ∧ Real.sin (1501/2048) ≤ (6690353821/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp183 : (4892867/16777216) ≤ (((10:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (137/256) 137 256 (4892867/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 136 256 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt185 : ((-4734192077/10000000000) ≤ Real.cos (4227/2048) ∧ Real.cos (4227/2048) ≤ (-1183548019/2500000000)) ∧ ((8808372459/10000000000) ≤ Real.sin (4227/2048) ∧ Real.sin (4227/2048) ≤ (440418623/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp186 : (581195/2097152) ≤ (((11:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (137/256) 137 256 (581195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 136 256 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt188 : ((-4953003273/5000000000) ≤ Real.cos (6715/2048) ∧ Real.cos (6715/2048) ≤ (-1981201309/2000000000)) ∧ ((-1367857569/10000000000) ≤ Real.sin (6715/2048) ∧ Real.sin (6715/2048) ≤ (-42745549/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp189 : (2219009/8388608) ≤ (((12:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (137/256) 137 256 (2219009/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 136 256 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt191 : ((-3111405219/10000000000) ≤ Real.cos (9003/2048) ∧ Real.cos (9003/2048) ≤ (-1555702609/5000000000)) ∧ ((-380145567/400000000) ≤ Real.sin (9003/2048) ∧ Real.sin (9003/2048) ≤ (-4751819587/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp192 : (531491/2097152) ≤ (((13:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (137/256) 137 256 (531491/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 136 256 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt194 : ((1316173777/2000000000) ≤ Real.cos (5561/1024) ∧ Real.cos (5561/1024) ≤ (3290434443/5000000000)) ∧ ((-3764709973/5000000000) ≤ Real.sin (5561/1024) ∧ Real.sin (5561/1024) ≤ (-1505883989/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp195 : (4086599/16777216) ≤ (((14:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (137/256) 137 256 (4086599/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((14:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2064475/8388608) :=
  rpow_hi 14 (by norm_num) (17/32) 136 256 (2064475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt197 : ((2484658877/2500000000) ≤ Real.cos (227/2048) ∧ Real.cos (227/2048) ≤ (9938635509/10000000000)) ∧ ((553065149/5000000000) ≤ Real.sin (227/2048) ∧ Real.sin (227/2048) ≤ (1106130299/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp198 : (3938465/16777216) ≤ (((15:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (137/256) 137 256 (3938465/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((15:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1990177/8388608) :=
  rpow_hi 15 (by norm_num) (17/32) 136 256 (1990177/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt200 : ((331244027/625000000) ≤ Real.cos (2073/2048) ∧ Real.cos (2073/2048) ≤ (5299904433/10000000000)) ∧ ((530002259/625000000) ≤ Real.sin (2073/2048) ∧ Real.sin (2073/2048) ≤ (1696007229/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp201 : (475595/2097152) ≤ (((16:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (137/256) 137 256 (475595/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((16:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (961549/4194304) :=
  rpow_hi 16 (by norm_num) (17/32) 136 256 (961549/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt203 : ((-113461457/400000000) ≤ Real.cos (1903/1024) ∧ Real.cos (1903/1024) ≤ (-354567053/1250000000)) ∧ ((9589268017/10000000000) ≤ Real.sin (1903/1024) ∧ Real.sin (1903/1024) ≤ (4794634009/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp204 : (3683301/16777216) ≤ (((17:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (137/256) 137 256 (3683301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((17:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (465537/2097152) :=
  rpow_hi 17 (by norm_num) (17/32) 136 256 (465537/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt206 : ((-4423714163/5000000000) ≤ Real.cos (5441/2048) ∧ Real.cos (5441/2048) ≤ (-353897133/400000000)) ∧ ((4660795213/10000000000) ≤ Real.sin (5441/2048) ∧ Real.sin (5441/2048) ≤ (2330397607/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp207 : (3572339/16777216) ≤ (((18:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (137/256) 137 256 (3572339/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (((18:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1806453/8388608) :=
  rpow_hi 18 (by norm_num) (17/32) 136 256 (1806453/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt209 : ((-9637633101/10000000000) ≤ Real.cos (6987/2048) ∧ Real.cos (6987/2048) ≤ (-96376331/100000000)) ∧ ((-166724279/625000000) ≤ Real.sin (6987/2048) ∧ Real.sin (6987/2048) ≤ (-2667588463/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp210 : (433807/2097152) ≤ (((19:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (137/256) 137 256 (433807/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((19:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (219413/1048576) :=
  rpow_hi 19 (by norm_num) (17/32) 136 256 (219413/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt212 : ((-1104311347/2000000000) ≤ Real.cos (8453/2048) ∧ Real.cos (8453/2048) ≤ (-2760778367/5000000000)) ∧ ((-8337410343/10000000000) ≤ Real.sin (8453/2048) ∧ Real.sin (8453/2048) ≤ (-4168705171/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp213 : (422061/2097152) ≤ (((20:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (137/256) 137 256 (422061/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (((20:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3416237/16777216) :=
  rpow_hi 20 (by norm_num) (17/32) 136 256 (3416237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt215 : ((480282183/5000000000) ≤ Real.cos (1231/256) ∧ Real.cos (1231/256) ≤ (960564367/10000000000)) ∧ ((-9953758893/10000000000) ≤ Real.sin (1231/256) ∧ Real.sin (1231/256) ≤ (-2488439723/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp216 : (822367/4194304) ≤ (((21:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (137/256) 137 256 (822367/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (((21:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3328827/16777216) :=
  rpow_hi 21 (by norm_num) (17/32) 136 256 (3328827/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt218 : ((1696963051/2500000000) ≤ Real.cos (11179/2048) ∧ Real.cos (11179/2048) ≤ (1357570441/2000000000)) ∧ ((-1835842151/2500000000) ≤ Real.sin (11179/2048) ∧ Real.sin (11179/2048) ≤ (-7343368603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp219 : (1604293/8388608) ≤ (((22:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (137/256) 137 256 (1604293/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (((22:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3247567/16777216) :=
  rpow_hi 22 (by norm_num) (17/32) 136 256 (3247567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt221 : ((979247093/1000000000) ≤ Real.cos (6225/1024) ∧ Real.cos (6225/1024) ≤ (9792470931/10000000000)) ∧ ((-126668753/625000000) ≤ Real.sin (6225/1024) ∧ Real.sin (6225/1024) ≤ (-2026700047/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp222 : (3133159/16777216) ≤ (((23:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (137/256) 137 256 (3133159/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (((23:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3171775/16777216) :=
  rpow_hi 23 (by norm_num) (17/32) 136 256 (3171775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt224 : ((9248570723/10000000000) ≤ Real.cos (799/2048) ∧ Real.cos (799/2048) ≤ (2312142681/2500000000)) ∧ ((3803148639/10000000000) ≤ Real.sin (799/2048) ∧ Real.sin (799/2048) ≤ (23769679/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp225 : (765651/4194304) ≤ (((24:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (137/256) 137 256 (765651/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (((24:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1550433/8388608) :=
  rpow_hi 24 (by norm_num) (17/32) 136 256 (1550433/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt227 : ((-373617303/400000000) ≤ Real.cos (2843/1024) ∧ Real.cos (2843/1024) ≤ (-4670216287/5000000000)) ∧ ((1785799493/5000000000) ≤ Real.sin (2843/1024) ∧ Real.sin (2843/1024) ≤ (3571598987/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt228 : ((4361909741/5000000000) ≤ Real.cos (523/1024) ∧ Real.cos (523/1024) ≤ (8723819483/10000000000)) ∧ ((1222062131/2500000000) ≤ Real.sin (523/1024) ∧ Real.sin (523/1024) ≤ (195529941/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt229 : ((-8845068369/10000000000) ≤ Real.cos (1857/512) ∧ Real.cos (1857/512) ≤ (-552816773/625000000)) ∧ ((-1166318073/2500000000) ≤ Real.sin (1857/512) ∧ Real.sin (1857/512) ≤ (-4665272291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt230 : ((4969597023/5000000000) ≤ Real.cos (6321/1024) ∧ Real.cos (6321/1024) ≤ (9939194047/10000000000)) ∧ ((-1101100223/10000000000) ≤ Real.sin (6321/1024) ∧ Real.sin (6321/1024) ≤ (-550550111/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt231 : ((-45438717/100000000) ≤ Real.cos (4183/2048) ∧ Real.cos (4183/2048) ≤ (-4543871699/10000000000)) ∧ ((8908042993/10000000000) ≤ Real.sin (4183/2048) ∧ Real.sin (4183/2048) ≤ (4454021497/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt232 : ((-1801511863/2500000000) ≤ Real.cos (8003/2048) ∧ Real.cos (8003/2048) ≤ (-7206047451/10000000000)) ∧ ((-3466730453/5000000000) ≤ Real.sin (8003/2048) ∧ Real.sin (8003/2048) ≤ (-1386692181/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt233 : ((232671169/312500000) ≤ Real.cos (11371/2048) ∧ Real.cos (11371/2048) ≤ (7445477409/10000000000)) ∧ ((-3337846093/5000000000) ≤ Real.sin (11371/2048) ∧ Real.sin (11371/2048) ≤ (-1335138437/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt234 : ((59038487/80000000) ≤ Real.cos (1517/2048) ∧ Real.cos (1517/2048) ≤ (1844952719/2500000000)) ∧ ((843526743/1250000000) ≤ Real.sin (1517/2048) ∧ Real.sin (1517/2048) ≤ (1349642789/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt235 : ((-600357789/1250000000) ≤ Real.cos (4243/2048) ∧ Real.cos (4243/2048) ≤ (-4802862311/10000000000)) ∧ ((175422363/200000000) ≤ Real.sin (4243/2048) ∧ Real.sin (4243/2048) ≤ (8771118151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt236 : ((-9895017961/10000000000) ≤ Real.cos (6731/2048) ∧ Real.cos (6731/2048) ≤ (-247375449/250000000)) ∧ ((-722602857/5000000000) ≤ Real.sin (6731/2048) ∧ Real.sin (6731/2048) ≤ (-1445205713/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt237 : ((-1513879021/5000000000) ≤ Real.cos (9021/2048) ∧ Real.cos (9021/2048) ≤ (-3027758041/10000000000)) ∧ ((-4765309047/5000000000) ≤ Real.sin (9021/2048) ∧ Real.sin (9021/2048) ≤ (-9530618093/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt238 : ((6646790399/10000000000) ≤ Real.cos (2785/512) ∧ Real.cos (2785/512) ≤ (1038561/1562500)) ∧ ((-747129021/1000000000) ≤ Real.sin (2785/512) ∧ Real.sin (2785/512) ≤ (-7471290209/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt239 : ((4963973001/5000000000) ≤ Real.cos (123/1024) ∧ Real.cos (123/1024) ≤ (9927946003/10000000000)) ∧ ((149785689/1250000000) ≤ Real.sin (123/1024) ∧ Real.sin (123/1024) ≤ (1198285513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt240 : ((2612584561/5000000000) ≤ Real.cos (2091/2048) ∧ Real.cos (2091/2048) ≤ (5225169123/10000000000)) ∧ ((4263144603/5000000000) ≤ Real.sin (2091/2048) ∧ Real.sin (2091/2048) ≤ (8526289207/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt241 : ((-2925376017/10000000000) ≤ Real.cos (3825/2048) ∧ Real.cos (3825/2048) ≤ (-182836001/625000000)) ∧ ((2390635051/2500000000) ≤ Real.sin (3825/2048) ∧ Real.sin (3825/2048) ≤ (1912508041/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt242 : ((-8890286763/10000000000) ≤ Real.cos (1365/512) ∧ Real.cos (1365/512) ≤ (-4445143381/5000000000)) ∧ ((4578515183/10000000000) ≤ Real.sin (1365/512) ∧ Real.sin (1365/512) ≤ (286157199/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt243 : ((-9612470573/10000000000) ≤ Real.cos (3503/1024) ∧ Real.cos (3503/1024) ≤ (-2403117643/2500000000)) ∧ ((-2756884019/10000000000) ≤ Real.sin (3503/1024) ∧ Real.sin (3503/1024) ≤ (-1378442009/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt244 : ((-5435776937/10000000000) ≤ Real.cos (4237/1024) ∧ Real.cos (4237/1024) ≤ (-679472117/1250000000)) ∧ ((-2098397143/2500000000) ≤ Real.sin (4237/1024) ∧ Real.sin (4237/1024) ≤ (-8393588571/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt245 : ((1372558451/2000000000) ≤ Real.cos (175/32) ∧ Real.cos (175/32) ≤ (107231129/156250000)) ∧ ((-7273381777/10000000000) ≤ Real.sin (175/32) ∧ Real.sin (175/32) ≤ (-454586361/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt246 : ((9812737359/10000000000) ≤ Real.cos (12471/2048) ∧ Real.cos (12471/2048) ≤ (122659217/125000000)) ∧ ((-1926184183/10000000000) ≤ Real.sin (12471/2048) ∧ Real.sin (12471/2048) ≤ (-963092091/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt247 : ((9209088071/10000000000) ≤ Real.cos (205/512) ∧ Real.cos (205/512) ≤ (1151136009/1250000000)) ∧ ((194889051/500000000) ≤ Real.sin (205/512) ∧ Real.sin (205/512) ≤ (3897781021/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp248 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (69/128) 138 256 (11546379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp249 : (((2:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (5788845/8388608) :=
  rpow_hi 2 (by norm_num) (137/256) 137 256 (5788845/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp250 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (69/128) 138 256 (2319859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp251 : (((3:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (9319349/16777216) :=
  rpow_hi 3 (by norm_num) (137/256) 137 256 (9319349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp252 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (69/128) 138 256 (7946425/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp253 : (((4:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (3994789/8388608) :=
  rpow_hi 4 (by norm_num) (137/256) 137 256 (3994789/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp254 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (69/128) 138 256 (7045815/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp255 : (((5:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (7090255/16777216) :=
  rpow_hi 5 (by norm_num) (137/256) 137 256 (7090255/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp256 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (69/128) 138 256 (3193137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp257 : (((6:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (3215567/8388608) :=
  rpow_hi 6 (by norm_num) (137/256) 137 256 (3215567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp258 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (69/128) 138 256 (5877045/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp259 : (((7:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (5921893/16777216) :=
  rpow_hi 7 (by norm_num) (137/256) 137 256 (5921893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp260 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (69/128) 138 256 (683609/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp261 : (((8:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (689185/2097152) :=
  rpow_hi 8 (by norm_num) (137/256) 137 256 (689185/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp262 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (69/128) 138 256 (2566217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp263 : (((9:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (5176679/16777216) :=
  rpow_hi 9 (by norm_num) (137/256) 137 256 (5176679/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp264 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (69/128) 138 256 (151533/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp265 : (((10:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (611609/2097152) :=
  rpow_hi 10 (by norm_num) (137/256) 137 256 (611609/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp266 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (69/128) 138 256 (1151553/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp267 : (((11:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (4649565/16777216) :=
  rpow_hi 11 (by norm_num) (137/256) 137 256 (4649565/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp268 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (69/128) 138 256 (1098787/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp269 : (((12:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (4438023/16777216) :=
  rpow_hi 12 (by norm_num) (137/256) 137 256 (4438023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp270 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (69/128) 138 256 (4209539/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp271 : (((13:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (4251933/16777216) :=
  rpow_hi 13 (by norm_num) (137/256) 137 256 (4251933/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp272 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (69/128) 138 256 (252793/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp273 : (((14:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (1021651/4194304) :=
  rpow_hi 14 (by norm_num) (137/256) 137 256 (1021651/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp274 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (69/128) 138 256 (3897023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp275 : (((15:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (1969235/8388608) :=
  rpow_hi 15 (by norm_num) (137/256) 137 256 (1969235/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp276 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (69/128) 138 256 (3763775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp277 : (((16:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (3804765/16777216) :=
  rpow_hi 16 (by norm_num) (137/256) 137 256 (3804765/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp278 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (69/128) 138 256 (3642761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp279 : (((17:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (1841653/8388608) :=
  rpow_hi 17 (by norm_num) (137/256) 137 256 (1841653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp280 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (69/128) 138 256 (441529/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp281 : (((18:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (446543/2097152) :=
  rpow_hi 18 (by norm_num) (137/256) 137 256 (446543/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp282 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (69/128) 138 256 (3430769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp283 : (((19:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (3470461/16777216) :=
  rpow_hi 19 (by norm_num) (137/256) 137 256 (3470461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp284 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (69/128) 138 256 (3337207/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp285 : (((20:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (3376493/16777216) :=
  rpow_hi 20 (by norm_num) (137/256) 137 256 (3376493/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp286 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (69/128) 138 256 (3250579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp287 : (((21:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (3289473/16777216) :=
  rpow_hi 21 (by norm_num) (137/256) 137 256 (3289473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp288 : (3170077/16777216) ≤ (((22:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (69/128) 138 256 (3170077/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp289 : (((22:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (3208591/16777216) :=
  rpow_hi 22 (by norm_num) (137/256) 137 256 (3208591/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp290 : (1547509/8388608) ≤ (((23:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (69/128) 138 256 (1547509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp291 : (((23:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (783291/4194304) :=
  rpow_hi 23 (by norm_num) (137/256) 137 256 (783291/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp292 : (3024819/16777216) ≤ (((24:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (69/128) 138 256 (3024819/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp293 : (((24:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (3062609/16777216) :=
  rpow_hi 24 (by norm_num) (137/256) 137 256 (3062609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt294 : ((-4834738789/5000000000) ≤ Real.cos (3481/1024) ∧ Real.cos (3481/1024) ≤ (-9669477577/10000000000)) ∧ ((-2549745749/10000000000) ≤ Real.sin (3481/1024) ∧ Real.sin (3481/1024) ≤ (-637436437/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt295 : ((-1870517121/2000000000) ≤ Real.cos (5693/2048) ∧ Real.cos (5693/2048) ≤ (-2338146401/2500000000)) ∧ ((3539652879/10000000000) ≤ Real.sin (5693/2048) ∧ Real.sin (5693/2048) ≤ (44245661/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt296 : ((4351126877/5000000000) ≤ Real.cos (1055/2048) ∧ Real.cos (1055/2048) ≤ (1740450751/2000000000)) ∧ ((4926538297/10000000000) ≤ Real.sin (1055/2048) ∧ Real.sin (1055/2048) ≤ (2463269149/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt297 : ((-8819883291/10000000000) ≤ Real.cos (7439/2048) ∧ Real.cos (7439/2048) ≤ (-881988329/1000000000)) ∧ ((-2356356231/5000000000) ≤ Real.sin (7439/2048) ∧ Real.sin (7439/2048) ≤ (-4712712461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt298 : ((9945983167/10000000000) ≤ Real.cos (12655/2048) ∧ Real.cos (12655/2048) ≤ (155405987/156250000)) ∧ ((-1037987877/10000000000) ≤ Real.sin (12655/2048) ∧ Real.sin (12655/2048) ≤ (-259496969/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt299 : ((-1151164971/2500000000) ≤ Real.cos (4197/2048) ∧ Real.cos (4197/2048) ≤ (-4604659883/10000000000)) ∧ ((2219193369/2500000000) ≤ Real.sin (4197/2048) ∧ Real.sin (4197/2048) ≤ (8876773477/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt300 : ((-7158482747/10000000000) ≤ Real.cos (8017/2048) ∧ Real.cos (8017/2048) ≤ (-3579241373/5000000000)) ∧ ((-1745639653/2500000000) ≤ Real.sin (8017/2048) ∧ Real.sin (8017/2048) ≤ (-6982558611/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt301 : ((3747085749/5000000000) ≤ Real.cos (5693/1024) ∧ Real.cos (5693/1024) ≤ (7494171499/10000000000)) ∧ ((-6620981313/10000000000) ≤ Real.sin (5693/1024) ∧ Real.sin (5693/1024) ≤ (-103452833/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt302 : ((7330187981/10000000000) ≤ Real.cos (383/512) ∧ Real.cos (383/512) ≤ (3665093991/5000000000)) ∧ ((6802083809/10000000000) ≤ Real.sin (383/512) ∧ Real.sin (383/512) ≤ (680208381/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt303 : ((-1217809851/2500000000) ≤ Real.cos (4259/2048) ∧ Real.cos (4259/2048) ≤ (-4871239403/10000000000)) ∧ ((4366664249/5000000000) ≤ Real.sin (4259/2048) ∧ Real.sin (4259/2048) ≤ (8733328499/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt304 : ((-9882680867/10000000000) ≤ Real.cos (1687/512) ∧ Real.cos (1687/512) ≤ (-4941340433/5000000000)) ∧ ((-1527291361/10000000000) ≤ Real.sin (1687/512) ∧ Real.sin (1687/512) ≤ (-9545571/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt305 : ((-368567883/1250000000) ≤ Real.cos (4519/1024) ∧ Real.cos (4519/1024) ≤ (-2948543063/10000000000)) ∧ ((-477771111/500000000) ≤ Real.sin (4519/1024) ∧ Real.sin (4519/1024) ≤ (-9555422219/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt306 : ((6712198467/10000000000) ≤ Real.cos (5579/1024) ∧ Real.cos (5579/1024) ≤ (1678049617/2500000000)) ∧ ((-3706291669/5000000000) ≤ Real.sin (5579/1024) ∧ Real.sin (5579/1024) ≤ (-7412583337/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt307 : ((9917030879/10000000000) ≤ Real.cos (33/256) ∧ Real.cos (33/256) ≤ (61981443/62500000)) ∧ ((321373861/2500000000) ≤ Real.sin (33/256) ∧ Real.sin (33/256) ≤ (257099089/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt308 : ((64323051/125000000) ≤ Real.cos (1055/1024) ∧ Real.cos (1055/1024) ≤ (5145844081/10000000000)) ∧ ((8574397279/10000000000) ≤ Real.sin (1055/1024) ∧ Real.sin (1055/1024) ≤ (53589983/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt309 : ((-120558553/400000000) ≤ Real.cos (961/512) ∧ Real.cos (961/512) ≤ (-188372739/625000000)) ∧ ((4767494679/5000000000) ≤ Real.sin (961/512) ∧ Real.sin (961/512) ≤ (9534989359/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt310 : ((-2233643549/2500000000) ≤ Real.cos (685/256) ∧ Real.cos (685/256) ≤ (-1786914839/2000000000)) ∧ ((4491479037/10000000000) ≤ Real.sin (685/256) ∧ Real.sin (685/256) ≤ (2245739519/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt311 : ((-9585089951/10000000000) ≤ Real.cos (3513/1024) ∧ Real.cos (3513/1024) ≤ (-191701799/200000000)) ∧ ((-2850622853/10000000000) ≤ Real.sin (3513/1024) ∧ Real.sin (3513/1024) ≤ (-712655713/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt312 : ((-1070710081/2000000000) ≤ Real.cos (4247/1024) ∧ Real.cos (4247/1024) ≤ (-1338387601/2500000000)) ∧ ((-8446271253/10000000000) ≤ Real.sin (4247/1024) ∧ Real.sin (4247/1024) ≤ (-2111567813/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt313 : ((582238947/5000000000) ≤ Real.cos (4945/1024) ∧ Real.cos (4945/1024) ≤ (232895579/2000000000)) ∧ ((-4965984073/5000000000) ≤ Real.sin (4945/1024) ∧ Real.sin (4945/1024) ≤ (-1986393629/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt314 : ((1733373251/2500000000) ≤ Real.cos (2805/512) ∧ Real.cos (2805/512) ≤ (1386698601/2000000000)) ∧ ((-7206016567/10000000000) ≤ Real.sin (2805/512) ∧ Real.sin (2805/512) ≤ (-3603008283/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt315 : ((9831972061/10000000000) ≤ Real.cos (3123/512) ∧ Real.cos (3123/512) ≤ (4915986031/5000000000)) ∧ ((-456366449/2500000000) ≤ Real.sin (3123/512) ∧ Real.sin (3123/512) ≤ (-365093159/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt316 : ((71614741/78125000) ≤ Real.cos (421/1024) ∧ Real.cos (421/1024) ≤ (9166686849/10000000000)) ∧ ((3996479979/10000000000) ≤ Real.sin (421/1024) ∧ Real.sin (421/1024) ≤ (199823999/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt317 : ((2781137399/5000000000) ≤ Real.cos (2009/2048) ∧ Real.cos (2009/2048) ≤ (5562274799/10000000000)) ∧ ((415515039/500000000) ≤ Real.sin (2009/2048) ∧ Real.sin (2009/2048) ≤ (8310300781/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp318 : (374553/2097152) ≤ (((25:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (137/256) 137 256 (374553/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp319 : (((25:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3034343/16777216) :=
  rpow_hi 25 (by norm_num) (17/32) 136 256 (3034343/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt320 : ((-4832239583/5000000000) ≤ Real.cos (3483/1024) ∧ Real.cos (3483/1024) ≤ (-1932895833/2000000000)) ∧ ((-642156643/2500000000) ≤ Real.sin (3483/1024) ∧ Real.sin (3483/1024) ≤ (-2568626571/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt321 : ((-4682314687/5000000000) ≤ Real.cos (1425/512) ∧ Real.cos (1425/512) ≤ (-9364629373/10000000000)) ∧ ((175383271/500000000) ≤ Real.sin (1425/512) ∧ Real.sin (1425/512) ≤ (3507665421/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt322 : ((271266249/312500000) ≤ Real.cos (133/256) ∧ Real.cos (133/256) ≤ (8680519969/10000000000)) ∧ ((496473293/1000000000) ≤ Real.sin (133/256) ∧ Real.sin (133/256) ≤ (4964732931/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt323 : ((-2198610943/2500000000) ≤ Real.cos (3725/1024) ∧ Real.cos (3725/1024) ≤ (-8794443771/10000000000)) ∧ ((-4760016677/10000000000) ≤ Real.sin (3725/1024) ∧ Real.sin (3725/1024) ≤ (-1190004169/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt324 : ((9951894359/10000000000) ≤ Real.cos (12667/2048) ∧ Real.cos (12667/2048) ≤ (248797359/250000000)) ∧ ((-979693147/10000000000) ≤ Real.sin (12667/2048) ∧ Real.sin (12667/2048) ≤ (-489846573/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt325 : ((-932182689/2000000000) ≤ Real.cos (2105/1024) ∧ Real.cos (2105/1024) ≤ (-1165228361/2500000000)) ∧ ((221184151/250000000) ≤ Real.sin (2105/1024) ∧ Real.sin (2105/1024) ≤ (8847366041/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt326 : ((-7110583527/10000000000) ≤ Real.cos (8031/2048) ∧ Real.cos (8031/2048) ≤ (-3555291763/5000000000)) ∧ ((-281253201/400000000) ≤ Real.sin (8031/2048) ∧ Real.sin (8031/2048) ≤ (-878916253/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt327 : ((1885615893/2500000000) ≤ Real.cos (11401/2048) ∧ Real.cos (11401/2048) ≤ (7542463573/10000000000)) ∧ ((-1313183053/2000000000) ≤ Real.sin (11401/2048) ∧ Real.sin (11401/2048) ≤ (-51296213/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt328 : ((7276823543/10000000000) ≤ Real.cos (387/512) ∧ Real.cos (387/512) ≤ (909602943/1250000000)) ∧ ((3429571369/5000000000) ≤ Real.sin (387/512) ∧ Real.sin (387/512) ≤ (6859142739/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt329 : ((-2469659591/5000000000) ≤ Real.cos (4275/2048) ∧ Real.cos (4275/2048) ≤ (-4939319181/10000000000)) ∧ ((8695005809/10000000000) ≤ Real.sin (4275/2048) ∧ Real.sin (4275/2048) ≤ (869500581/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt330 : ((-986966283/1000000000) ≤ Real.cos (6765/2048) ∧ Real.cos (6765/2048) ≤ (-9869662829/10000000000)) ∧ ((-804635887/5000000000) ≤ Real.sin (6765/2048) ∧ Real.sin (6765/2048) ≤ (-1609271773/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt331 : ((-717281231/2500000000) ≤ Real.cos (9055/2048) ∧ Real.cos (9055/2048) ≤ (-2869124923/10000000000)) ∧ ((-4789783977/5000000000) ≤ Real.sin (9055/2048) ∧ Real.sin (9055/2048) ≤ (-9579567953/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt332 : ((3388544019/5000000000) ≤ Real.cos (1397/256) ∧ Real.cos (1397/256) ≤ (6777088039/10000000000)) ∧ ((-1470660773/2000000000) ≤ Real.sin (1397/256) ∧ Real.sin (1397/256) ≤ (-919162983/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt333 : ((9905349693/10000000000) ≤ Real.cos (141/1024) ∧ Real.cos (141/1024) ≤ (4952674847/5000000000)) ∧ ((343151519/2500000000) ≤ Real.sin (141/1024) ∧ Real.sin (141/1024) ≤ (1372606077/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt334 : ((2533038071/5000000000) ≤ Real.cos (2129/2048) ∧ Real.cos (2129/2048) ≤ (5066076143/10000000000)) ∧ ((4310883683/5000000000) ≤ Real.sin (2129/2048) ∧ Real.sin (2129/2048) ≤ (8621767367/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt335 : ((-606823/1953125) ≤ Real.cos (483/256) ∧ Real.cos (483/256) ≤ (-3106933759/10000000000)) ∧ ((380204077/400000000) ≤ Real.sin (483/256) ∧ Real.sin (483/256) ≤ (4752550963/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt336 : ((-89758581/100000000) ≤ Real.cos (5499/2048) ∧ Real.cos (5499/2048) ≤ (-8975858099/10000000000)) ∧ ((4408397823/10000000000) ≤ Real.sin (5499/2048) ∧ Real.sin (5499/2048) ≤ (4305076/9765625)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt337 : ((-955679523/1000000000) ≤ Real.cos (3523/1024) ∧ Real.cos (3523/1024) ≤ (-9556795229/10000000000)) ∧ ((-368011229/1250000000) ≤ Real.sin (3523/1024) ∧ Real.sin (3523/1024) ≤ (-2944089831/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt338 : ((-5270813323/10000000000) ≤ Real.cos (4257/1024) ∧ Real.cos (4257/1024) ≤ (-2635406661/5000000000)) ∧ ((-8498148441/10000000000) ≤ Real.sin (4257/1024) ∧ Real.sin (4257/1024) ≤ (-212453711/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt339 : ((630706351/5000000000) ≤ Real.cos (4955/1024) ∧ Real.cos (4955/1024) ≤ (1261412703/10000000000)) ∧ ((-4960061441/5000000000) ≤ Real.sin (4955/1024) ∧ Real.sin (4955/1024) ≤ (-9920122881/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt340 : ((1751754257/2500000000) ≤ Real.cos (11241/2048) ∧ Real.cos (11241/2048) ≤ (7007017029/10000000000)) ∧ ((-17836359/25000000) ≤ Real.sin (11241/2048) ∧ Real.sin (11241/2048) ≤ (-7134543599/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt341 : ((4925086507/5000000000) ≤ Real.cos (12513/2048) ∧ Real.cos (12513/2048) ≤ (1970034603/2000000000)) ∧ ((-1724555477/10000000000) ≤ Real.sin (12513/2048) ∧ Real.sin (12513/2048) ≤ (-431138869/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt342 : ((4562613067/5000000000) ≤ Real.cos (863/2048) ∧ Real.cos (863/2048) ≤ (1825045227/2000000000)) ∧ ((4090262581/10000000000) ≤ Real.sin (863/2048) ∧ Real.sin (863/2048) ≤ (2045131291/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt343 : ((5472684781/10000000000) ≤ Real.cos (2031/2048) ∧ Real.cos (2031/2048) ≤ (2736342391/5000000000)) ∧ ((8369571153/10000000000) ≤ Real.sin (2031/2048) ∧ Real.sin (2031/2048) ≤ (4184785577/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt344 : ((312404617/10000000000) ≤ Real.cos (3153/2048) ∧ Real.cos (3153/2048) ≤ (156202309/5000000000)) ∧ ((78086867/78125000) ≤ Real.sin (3153/2048) ∧ Real.sin (3153/2048) ≤ (9995118977/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp345 : (1467093/8388608) ≤ (((26:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (137/256) 137 256 (1467093/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp346 : (((26:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2971773/16777216) :=
  rpow_hi 26 (by norm_num) (17/32) 136 256 (2971773/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp347 : (2958983/16777216) ≤ (((25:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (69/128) 138 256 (2958983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp348 : (((25:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (2996429/16777216) :=
  rpow_hi 25 (by norm_num) (137/256) 137 256 (2996429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (139/256)) (h3 : (57155/4096) ≤ t) (h4 : t ≤ (28591/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57155/4096) ≤ t ∧ t ≤ (28591/2048) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-117/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11515159/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (3961682710485044517/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9908885519707402447/1024000000000000000) := imul_nn (3961682710485044517/409600000000000000) (9908885519707402447/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3553377/1048576) (3558303/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6945/2048) (2463/1048576) (by norm_num) hx2
  have hc2r : (-9696109451/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1936896399/2000000000) := cos_encl2 _ (6945/2048) (isub (-9696109451/10000000000) (-1936896399/2000000000) (imul_py (-969030909/1000000000) (-2422570589/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-5800361/10000000000) (5800361/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2492156177/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2446626231/10000000000) := sin_encl2 _ (6945/2048) (iadd (-2492156177/10000000000) (-2446626231/10000000000) (imul_py (-2469394611/10000000000) (-2469387797/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-11380783/5000000000) (11380783/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9696109451/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1936896399/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2492156177/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2446626231/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6673038187/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6647011637/10000000000) := imul_px (-6673038187/10000000000) (-6647011637/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1715147031/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-839629473/5000000000) := imul_px (-1715147031/10000000000) (-839629473/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3326961813/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3352988363/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1715147031/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-839629473/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2309925/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (6279118535877255859/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31410423945335350409/2048000000000000000) := imul_nn (6279118535877255859/409600000000000000) (31410423945335350409/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1448831/524288) (1452673/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5667/2048) (1921/524288) (by norm_num) hx3
  have hc3r : (-4660149737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2323357583/2500000000) := cos_encl2 _ (5667/2048) (isub (-4660149737/5000000000) (-2323357583/2500000000) (imul_py (-465344807/500000000) (-4653416833/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-6701667/5000000000) (6701667/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1811986633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3692199071/10000000000) := sin_encl2 _ (5667/2048) (iadd (1811986633/5000000000) (3692199071/10000000000) (imul_nn (365807389/1000000000) (3658098447/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-2131289/625000000) (2131289/625000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4660149737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2323357583/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1811986633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3692199071/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5155036991/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-511816193/1000000000) := imul_px (-5155036991/10000000000) (-511816193/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (249478413/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2042147127/10000000000) := imul_nn (249478413/1250000000) (2042147127/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-914037589/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1765173567/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (280680273/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (362888181/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3951755/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (7923365420975404449/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1981777103940211049/102400000000000000) := imul_nn (7923365420975404449/409600000000000000) (1981777103940211049/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (259159/524288) (264105/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (511/1024) (2473/524288) (by norm_num) hx4
  have hc4r : (1094729023/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (550192299/625000000) := cos_encl2 _ (511/1024) (isub (1094729023/1250000000) (550192299/625000000) (imul_nn (2195101411/2500000000) (2195125831/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1128673/500000000) (1128673/500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4744213199/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4827099481/10000000000) := sin_encl2 _ (511/1024) (iadd (4744213199/10000000000) (4827099481/10000000000) (imul_nn (119640743/250000000) (59821037/125000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-41416521/10000000000) (41416521/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1094729023/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (550192299/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4744213199/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4827099481/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4125691309/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (416952571/1000000000) := imul_nn (4125691309/10000000000) (416952571/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (2234931973/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (228632737/1000000000) := imul_nn (2234931973/10000000000) (228632737/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (2297616131/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2404352143/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1257806123/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2649215551/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3500829/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (18397484777023531977/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4601543935442879909/204800000000000000) := imul_nn (18397484777023531977/819200000000000000) (4601543935442879909/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1891793/524288) (1897519/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7401/2048) (2863/524288) (by norm_num) hx5
  have hc5r : (-8930639849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1776166667/2000000000) := cos_encl2 _ (7401/2048) (isub (-8930639849/10000000000) (-1776166667/2000000000) (imul_py (-1781160597/2000000000) (-8905670199/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-97019/39062500) (97019/39062500) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2298446363/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4499560377/10000000000) := sin_encl2 _ (7401/2048) (iadd (-2298446363/5000000000) (-4499560377/10000000000) (imul_py (-4548260459/10000000000) (-1137048161/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-48632267/10000000000) (48632267/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8930639849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1776166667/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2298446363/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4499560377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1875271823/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3706250057/10000000000) := imul_px (-1875271823/5000000000) (-3706250057/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-193052761/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-29340743/156250000) := imul_px (-193052761/1000000000) (-29340743/156250000) hp5 hs5 (by norm_num)
  have hS5 : (-290585503/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-650948957/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (146271159/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (771407999/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (1585433/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (20481602492735220151/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10245638996944953299/409600000000000000) := imul_nn (20481602492735220151/819200000000000000) (10245638996944953299/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (201595/32768) (201989/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (3153/512) (197/32768) (by norm_num) hx6
  have hc6r : (247858131/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4964746611/5000000000) := cos_encl2 _ (3153/512) (isub (247858131/250000000) (4964746611/5000000000) (imul_nn (1240227447/1250000000) (4960999443/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-117099/156250000) (117099/156250000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-326555309/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1186897327/10000000000) := sin_encl2 _ (3153/512) (iadd (-326555309/2500000000) (-1186897327/10000000000) (imul_py (-623285273/5000000000) (-1246548017/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-5965069/1000000000) (5965069/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (247858131/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4964746611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-326555309/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1186897327/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (468447757/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1889840187/5000000000) := imul_nn (468447757/1250000000) (1889840187/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-15537987/312500000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-112160813/2500000000) := imul_px (-15537987/312500000) (-112160813/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2294654541/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (123889123/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21967263/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (322764747/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2916271/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (22243698913840606349/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13908879267916482141/512000000000000000) := imul_nn (22243698913840606349/819200000000000000) (13908879267916482141/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1059171/524288) (1066141/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4151/2048) (3485/524288) (by norm_num) hx7
  have hc7r : (-4463811957/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4344359807/10000000000) := cos_encl2 _ (4151/2048) (isub (-4463811957/10000000000) (-4344359807/10000000000) (imul_py (-4404134531/10000000000) (-4404037233/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29838713/5000000000) (29838713/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1789695521/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4503612741/5000000000) := sin_encl2 _ (4151/2048) (iadd (1789695521/2000000000) (4503612741/5000000000) (imul_nn (2244438093/2500000000) (1795590143/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-29274767/10000000000) (29274767/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4463811957/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4344359807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1789695521/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4503612741/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1563670997/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-151030189/1000000000) := imul_px (-1563670997/10000000000) (-151030189/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (3110907761/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3155226381/10000000000) := imul_nn (3110907761/10000000000) (3155226381/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (91372943/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (96748057/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3198776813/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (434748891/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5424629/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (23770096262931517331/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59453313118193665657/2048000000000000000) := imul_nn (23770096262931517331/819200000000000000) (59453313118193665657/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4071695/1048576) (4086513/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7967/2048) (7409/1048576) (by norm_num) hx8
  have hc8r : (-7374892873/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1819633631/2500000000) := cos_encl2 _ (7967/2048) (isub (-7374892873/10000000000) (-1819633631/2500000000) (imul_py (-7326805147/10000000000) (-29306489/40000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-24043863/5000000000) (24043863/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-685749701/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3376894017/5000000000) := sin_encl2 _ (7967/2048) (iadd (-685749701/1000000000) (-3376894017/5000000000) (imul_py (-6805727467/10000000000) (-6805557577/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-51769543/10000000000) (51769543/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7374892873/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1819633631/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-685749701/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3376894017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2403997303/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1176695509/5000000000) := imul_px (-2403997303/10000000000) (-1176695509/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-223534153/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2183723117/10000000000) := imul_px (-223534153/1000000000) (-2183723117/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1673013759/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-86619403/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (963435283/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1294268011/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5088571/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (6279118535879907851/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62820847890645340601/2048000000000000000) := imul_nn (6279118535879907851/204800000000000000) (62820847890645340601/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5795325/1048576) (5810691/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5667/1024) (7683/1048576) (by norm_num) hx9
  have hc9r : (5682481/7812500) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7373554033/10000000000) := cos_encl2 _ (5667/1024) (isub (5682481/7812500) (7373554033/10000000000) (imul_nn (7323466561/10000000000) (457728947/625000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-49890881/10000000000) (49890881/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6862769527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3377632309/5000000000) := sin_encl2 _ (5667/1024) (iadd (-6862769527/10000000000) (-3377632309/5000000000) (imul_py (-3404554231/5000000000) (-6808925683/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-10732213/2000000000) (10732213/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5682481/7812500) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7373554033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6862769527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3377632309/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1103046723/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (225569703/1000000000) := imul_nn (1103046723/5000000000) (225569703/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1049719631/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1024444211/5000000000) := imul_px (-1049719631/5000000000) (-1024444211/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (533079687/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (434893291/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1136003979/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-754620411/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4805637/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (2632085019800424041/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32916605196909136179/1024000000000000000) := imul_nn (2632085019800424041/81920000000000000) (32916605196909136179/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (374349/524288) (382387/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (739/1024) (4019/524288) (by norm_num) hx10
  have hc10r : (7456107779/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7557613837/10000000000) := cos_encl2 _ (739/1024) (isub (7456107779/10000000000) (7557613837/10000000000) (imul_nn (3753375263/5000000000) (750697109/1000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-50642747/10000000000) (50642747/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6548725599/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6664011093/10000000000) := sin_encl2 _ (739/1024) (iadd (6548725599/10000000000) (6664011093/10000000000) (imul_nn (6606271293/10000000000) (6606465399/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-28772847/5000000000) (28772847/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7456107779/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7557613837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6548725599/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6664011093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1067857367/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1092175559/5000000000) := imul_nn (1067857367/5000000000) (1092175559/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (937902869/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (60189881/312500000) := imul_nn (937902869/5000000000) (60189881/312500000) hp10 hs10 (by norm_num)
  have hS10 : (2668794421/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (30541377/100000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (739801759/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1171455781/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1140817/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (13705170431673734027/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68558223744603728433/2048000000000000000) := imul_nn (13705170431673734027/409600000000000000) (68558223744603728433/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2143017/1048576) (2159831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2101/1024) (8407/1048576) (by norm_num) hx11
  have hc11r : (-4697397493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4555089713/10000000000) := cos_encl2 _ (2101/1024) (isub (-4697397493/10000000000) (-4555089713/10000000000) (imul_py (-92526359/200000000) (-578271157/1250000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-71079543/10000000000) (71079543/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1765625711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4451298439/5000000000) := sin_encl2 _ (2101/1024) (iadd (1765625711/2000000000) (4451298439/5000000000) (imul_nn (1773044049/2000000000) (2216376297/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-3709169/1000000000) (3709169/1000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4697397493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4555089713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1765625711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4451298439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1289679539/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-154868477/1250000000) := imul_px (-1289679539/10000000000) (-154868477/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (120059003/500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1222112569/5000000000) := imul_nn (120059003/500000000) (1222112569/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (689557441/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (453797471/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3140981819/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3615680919/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1088173/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (28404967913715917153/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (71045966024114239763/2048000000000000000) := imul_nn (28404967913715917153/819200000000000000) (71045966024114239763/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3415981/1048576) (3433555/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6689/2048) (8787/1048576) (by norm_num) hx12
  have hc12r : (-4966490497/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1238977123/1250000000) := cos_encl2 _ (6689/2048) (isub (-4966490497/5000000000) (-1238977123/1250000000) (imul_py (-9922573189/10000000000) (-9922224789/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-2081561/2000000000) (2081561/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1325141401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1158796729/10000000000) := sin_encl2 _ (6689/2048) (iadd (-1325141401/10000000000) (-1158796729/10000000000) (imul_py (-124199087/1000000000) (-62097363/500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-83150531/10000000000) (83150531/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4966490497/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1238977123/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1325141401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1158796729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1301079131/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-321441043/1250000000) := imul_px (-1301079131/5000000000) (-321441043/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (-13885973/400000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-75159747/2500000000) := imul_px (-13885973/400000000) (-75159747/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-61152169/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-37816923/500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1396916247/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3315041931/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4167573/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (29319936105132107169/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7333446707920833613/204800000000000000) := imul_nn (29319936105132107169/819200000000000000) (7333446707920833613/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1146795/262144) (1151317/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8977/2048) (2261/262144) (by norm_num) hx13
  have hc13r : (-3313424807/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-630012163/2000000000) := cos_encl2 _ (8977/2048) (isub (-3313424807/10000000000) (-630012163/2000000000) (imul_py (-807950729/2500000000) (-1615841353/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-81621891/10000000000) (81621891/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9491248529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4717573867/5000000000) := sin_encl2 _ (8977/2048) (iadd (-9491248529/10000000000) (-4717573867/5000000000) (imul_py (-946337413/1000000000) (-9463022133/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-27874399/10000000000) (27874399/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3313424807/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-630012163/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9491248529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4717573867/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-415683017/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-782496237/10000000000) := imul_px (-415683017/5000000000) (-782496237/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-148839609/625000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-234375399/1000000000) := imul_px (-148839609/625000000) (-234375399/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1027204707/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1538834697/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (329919/8000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (971287941/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2001603/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (377088304185266149/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9431661013881925229/256000000000000000) := imul_nn (377088304185266149/10240000000000000) (9431661013881925229/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1417963/262144) (1422613/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (1387/256) (2325/262144) (by norm_num) hx14
  have hc14r : (3208491223/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3276134049/5000000000) := cos_encl2 _ (1387/256) (isub (3208491223/5000000000) (3276134049/5000000000) (imul_nn (1296899549/2000000000) (6484752799/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-67515299/10000000000) (67515299/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3834935759/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1888635837/2500000000) := sin_encl2 _ (1387/256) (iadd (-3834935759/5000000000) (-1888635837/2500000000) (imul_py (-1522471427/2000000000) (-7612057731/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-57514383/10000000000) (57514383/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3208491223/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3276134049/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3834935759/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1888635837/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (765577037/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (315927421/2000000000) := imul_nn (765577037/5000000000) (315927421/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-46226793/250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1802587107/10000000000) := imul_px (-46226793/250000000) (-1802587107/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-26162767/500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (5100301/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-143667297/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-415649583/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (241001/1048576) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (30955721848788628801/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (302444778514604869/8000000000000000) := imul_nn (30955721848788628801/819200000000000000) (302444778514604869/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (92935/1048576) (111865/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (25/256) (9465/1048576) (by norm_num) hx15
  have hc15r : (9943147753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2490288783/2500000000) := cos_encl2 _ (25/256) (isub (9943147753/10000000000) (2490288783/2500000000) (imul_nn (9951948717/10000000000) (1244044271/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-2200241/2500000000) (2200241/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (177027223/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (532423117/5000000000) := sin_encl2 _ (25/256) (iadd (177027223/2000000000) (532423117/5000000000) (imul_nn (974971313/10000000000) (243752759/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-44917599/5000000000) (44917599/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9943147753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2490288783/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (177027223/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (532423117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2285297919/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2313786773/10000000000) := imul_nn (2285297919/10000000000) (2313786773/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (101718277/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (61835879/2500000000) := imul_nn (101718277/5000000000) (61835879/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (1762042579/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2354589181/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-19269319/156250000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-11679113/200000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (116351/524288) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (15846730841956101451/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19817771039395791879/512000000000000000) := imul_nn (15846730841956101451/409600000000000000) (19817771039395791879/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (518621/524288) (528419/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2045/2048) (4899/524288) (by norm_num) hx16
  have hc16r : (5336553219/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5493897353/10000000000) := cos_encl2 _ (2045/2048) (isub (5336553219/10000000000) (5493897353/10000000000) (imul_nn (5415107079/10000000000) (5415343493/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-3927693/500000000) (3927693/500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8355817713/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2114346939/2500000000) := sin_encl2 _ (2045/2048) (iadd (8355817713/10000000000) (2114346939/2500000000) (imul_nn (840641923/1000000000) (8406786239/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-50601517/10000000000) (50601517/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5336553219/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5493897353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8355817713/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2114346939/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (59214907/500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (49299767/400000000) := imul_nn (59214907/500000000) (49299767/400000000) hp16 hc16 (by norm_num)
  have hi16 : (463584779/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (948659983/5000000000) := imul_nn (463584779/2500000000) (948659983/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2946340719/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (896770839/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (6211027/100000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (328341079/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (900667/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (8096615433973964989/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (81004402719936860601/2048000000000000000) := imul_nn (8096615433973964989/204800000000000000) (81004402719936860601/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (962141/524288) (972195/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1889/1024) (5027/524288) (by norm_num) hx17
  have hc17r : (-2797479591/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-653185083/2500000000) := cos_encl2 _ (1889/1024) (isub (-2797479591/10000000000) (-653185083/2500000000) (imul_py (-2705172137/10000000000) (-1352523893/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-46153727/5000000000) (46153727/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4800385501/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (386123569/400000000) := sin_encl2 _ (1889/1024) (iadd (4800385501/5000000000) (386123569/400000000) (imul_nn (4813354423/5000000000) (9627151381/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-6484461/2500000000) (6484461/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2797479591/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-653185083/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4800385501/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (386123569/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-15185123/250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-112209749/2000000000) := imul_px (-15185123/250000000) (-112209749/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (1030814363/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2046811/9765625) := imul_nn (1030814363/5000000000) (2046811/9765625) hp17 hs17 (by norm_num)
  have hS17 : (2338935799/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3026034611/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1341365713/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (170464939/500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (109143/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3532237/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (4129979945562538193/102400000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4131930946501742123/102400000000000000) := imul_nn (4129979945562538193/102400000000000000) (4131930946501742123/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1380133/524288) (1390299/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5411/2048) (5083/524288) (by norm_num) hx18
  have hc18r : (-2206161611/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8731357387/10000000000) := cos_encl2 _ (5411/2048) (isub (-2206161611/2500000000) (-8731357387/10000000000) (imul_py (-8778208191/10000000000) (-219444891/250000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-46438253/10000000000) (46438253/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4704561233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (974999347/2000000000) := sin_encl2 _ (5411/2048) (iadd (4704561233/10000000000) (974999347/2000000000) (imul_nn (1197416607/2500000000) (239494577/500000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-17021039/2000000000) (17021039/2000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2206161611/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8731357387/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4704561233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (974999347/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-371584209/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-72705577/400000000) := imul_px (-371584209/2000000000) (-72705577/400000000) hp18 hc18 (by norm_num)
  have hi18 : (489683081/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (205274151/2000000000) := imul_nn (489683081/5000000000) (205274151/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (240507377/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (604197593/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (915524397/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (887133907/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3391535/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1715387/8388608) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (33657881970840819069/819200000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10523056856671662947/256000000000000000) := imul_nn (33657881970840819069/819200000000000000) (10523056856671662947/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (887925/262144) (893067/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6957/2048) (2571/262144) (by norm_num) hx19
  have hc19r : (-9700448969/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4825216561/5000000000) := cos_encl2 _ (6957/2048) (isub (-9700448969/10000000000) (-4825216561/5000000000) (imul_py (-9675673719/10000000000) (-2418802093/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-99101/40000000) (99101/40000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-131051303/500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-607778637/2500000000) := sin_encl2 _ (6957/2048) (iadd (-131051303/500000000) (-607778637/2500000000) (imul_py (-2526131051/10000000000) (-2526009557/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-94895009/10000000000) (94895009/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9700448969/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4825216561/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-131051303/500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-607778637/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-991822723/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1950847011/10000000000) := imul_px (-991822723/5000000000) (-1950847011/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-535973791/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-491452817/10000000000) := imul_px (-535973791/10000000000) (-491452817/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-375657673/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-29698073/400000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3126123797/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1972108359/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1649191/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (834303/4194304) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (34244215618984903119/819200000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85650981433207774217/2048000000000000000) := imul_nn (34244215618984903119/819200000000000000) (85650981433207774217/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4302207/1048576) (4322945/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8423/2048) (10369/1048576) (by norm_num) hx20
  have hc20r : (-5724727107/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2780588507/5000000000) := cos_encl2 _ (8423/2048) (isub (-5724727107/10000000000) (-2780588507/5000000000) (imul_py (-2821545007/5000000000) (-5642814107/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-81637093/10000000000) (81637093/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8311439103/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8199430387/10000000000) := sin_encl2 _ (8423/2048) (iadd (-8311439103/10000000000) (-8199430387/10000000000) (imul_py (-4127818283/5000000000) (-2063808231/2500000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-55802537/10000000000) (55802537/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5724727107/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2780588507/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8311439103/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8199430387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-569362283/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1093321213/10000000000) := imul_px (-569362283/5000000000) (-1093321213/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-826628039/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1611998891/10000000000) := imul_px (-826628039/5000000000) (-1611998891/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1320677629/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-917886519/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1472867719/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2332217827/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1606075/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (406323/2097152) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (34801935985605680311/819200000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (544037131356100207/12800000000000000) := imul_nn (34801935985605680311/819200000000000000) (544037131356100207/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5016089/1048576) (5037543/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4909/1024) (10727/1048576) (by norm_num) hx21
  have hc21r : (712656271/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (916620121/10000000000) := cos_encl2 _ (4909/1024) (isub (712656271/10000000000) (916620121/10000000000) (imul_nn (814616881/10000000000) (814659511/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-10196061/1000000000) (10196061/1000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4987547637/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9957905701/10000000000) := sin_encl2 _ (4909/1024) (iadd (-4987547637/5000000000) (-9957905701/10000000000) (imul_py (-4983380627/5000000000) (-9966239721/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-416701/500000000) (416701/500000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (712656271/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (916620121/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4987547637/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9957905701/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (136444499/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (88797531/5000000000) := imul_nn (136444499/10000000000) (88797531/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1932673759/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-953265631/5000000000) := imul_px (-1932673759/10000000000) (-953265631/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2504910759/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-207272247/1250000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-11495151/250000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (85137313/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3132031/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1585041/8388608) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (35333706284328130763/819200000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (88375994783993258883/2048000000000000000) := imul_nn (35333706284328130763/819200000000000000) (88375994783993258883/2048000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2848197/524288) (2859067/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11147/2048) (5435/524288) (by norm_num) hx22
  have hc22r : (412169683/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (42184393/62500000) := cos_encl2 _ (11147/2048) (isub (412169683/625000000) (42184393/62500000) (imul_nn (6671929647/10000000000) (6672288161/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-77214719/10000000000) (77214719/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1879423991/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3689479997/5000000000) := sin_encl2 _ (11147/2048) (iadd (-1879423991/2500000000) (-3689479997/5000000000) (imul_py (-744852809/1000000000) (-1862031967/2500000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-34583937/5000000000) (34583937/5000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (412169683/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (42184393/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1879423991/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3689479997/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1231125091/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1275329447/10000000000) := imul_nn (1231125091/10000000000) (1275329447/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-5548753/39062500) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-68876539/500000000) := imul_px (-5548753/39062500) (-68876539/500000000) hp22 hs22 (by norm_num)
  have hS22 : (-318446417/2500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-382848529/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-235035851/1250000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-190368843/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3057341/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3095023/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (17920917191137661393/409600000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (89646915127655973777/2048000000000000000) := imul_nn (17920917191137661393/409600000000000000) (89646915127655973777/2048000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6347159/1048576) (6368873/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (6209/1024) (10857/1048576) (by norm_num) hx23
  have hc23r : (9736520381/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4891087921/5000000000) := cos_encl2 _ (6209/1024) (isub (9736520381/10000000000) (4891087921/5000000000) (imul_nn (4879543269/5000000000) (1951921937/2000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-22566157/10000000000) (22566157/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-570126299/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2078285549/10000000000) := sin_encl2 _ (6209/1024) (iadd (-570126299/2500000000) (-2078285549/10000000000) (imul_py (-1089726893/5000000000) (-2179336959/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-10105141/1000000000) (10105141/1000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9736520381/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4891087921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-570126299/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2078285549/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1774302897/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (451148439/2500000000) := imul_nn (1774302897/10000000000) (451148439/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-21035123/500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-378729559/10000000000) := imul_px (-21035123/500000000) (-378729559/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (500517229/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1421745227/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-575247317/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-665286887/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (746875/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (378103/2097152) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (36328333334696568431/819200000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (90863737063503770213/2048000000000000000) := imul_nn (36328333334696568431/819200000000000000) (90863737063503770213/2048000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (47685/131072) (50491/131072) hx24r (by norm_num)
  have hd24 := dtrig _ (767/2048) (1403/131072) (by norm_num) hx24
  have hc24r : (9267173053/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1168252609/1250000000) := cos_encl2 _ (767/2048) (isub (9267173053/10000000000) (1168252609/1250000000) (imul_nn (74450643/80000000) (186137271/200000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-19578661/5000000000) (19578661/5000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (444793843/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1878901203/5000000000) := sin_encl2 _ (767/2048) (iadd (444793843/1250000000) (1878901203/5000000000) (imul_nn (3657971789/10000000000) (3658181361/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-19924209/2000000000) (19924209/2000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9267173053/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1168252609/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (444793843/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1878901203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1650195091/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (105314211/625000000) := imul_nn (1650195091/10000000000) (105314211/625000000) hp24 hc24 (by norm_num)
  have hi24 : (316815759/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (338753787/5000000000) := imul_nn (316815759/5000000000) (338753787/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (420061/1953125) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3106772603/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-6669431/40000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-3265331/50000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2922011/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (739747/4194304) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (4599371194257200417/102400000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (92030878708832409509/2048000000000000000) := imul_nn (4599371194257200417/102400000000000000) (92030878708832409509/2048000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (978353/1048576) (1001039/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (1933/2048) (11343/1048576) (by norm_num) hx25
  have hc25r : (577881869/1000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5954367267/10000000000) := cos_encl2 _ (1933/2048) (isub (577881869/1000000000) (5954367267/10000000000) (imul_nn (5866421347/10000000000) (586676461/1000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-87602657/10000000000) (87602657/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8034276473/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8161678077/10000000000) := sin_encl2 _ (1933/2048) (iadd (8034276473/10000000000) (8161678077/10000000000) (imul_nn (8097740363/10000000000) (8098214187/10000000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-6346389/1000000000) (6346389/1000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (577881869/1000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5954367267/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8034276473/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8161678077/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (251617607/2500000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (1050168353/10000000000) := imul_nn (251617607/2500000000) (1050168353/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (699646599/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (2878941/20000000) := imul_nn (699646599/5000000000) (2878941/20000000) hp25 hs25 (by norm_num)
  have hS25 : (789295687/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (1039235239/2500000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-33508069/1250000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (7864043/100000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1430221/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2897085/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26r : (37243301526112758447/819200000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (93152238118597895171/2048000000000000000) := imul_nn (37243301526112758447/819200000000000000) (93152238118597895171/2048000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1552639/1048576) (1575681/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3055/2048) (11521/1048576) (by norm_num) hx26
  have hc26r : (340284791/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (899675869/10000000000) := cos_encl2 _ (3055/2048) (isub (340284791/5000000000) (899675869/10000000000) (imul_nn (395049439/5000000000) (790146573/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-6845581/625000000) (6845581/625000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (77808213/78125000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2494354027/2500000000) := sin_encl2 _ (3055/2048) (iadd (77808213/78125000) (2494354027/2500000000) (imul_nn (2492033207/2500000000) (623045909/625000000) pt72.2 hd26.1 (by norm_num)) (imul_px (-2170391/2500000000) (2170391/2500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (340284791/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (899675869/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (77808213/78125000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (2494354027/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (116034139/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (7767789/500000000) := imul_nn (116034139/10000000000) (7767789/500000000) hp26 hc26 (by norm_num)
  have hi26 : (169804291/1000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1722897443/10000000000) := imul_nn (169804291/1000000000) (1722897443/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (3273216887/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (134759273/312500000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (714989179/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2509301743/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2802423/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (2838741/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27r : (4709338901910585313/102400000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (94231271835955502339/2048000000000000000) := imul_nn (4709338901910585313/102400000000000000) (94231271835955502339/2048000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (263069/131072) (265955/131072) hx27r (by norm_num)
  have hd27 := dtrig _ (4133/2048) (1443/131072) (by norm_num) hx27
  have hc27r : (-22121601/50000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2112766521/5000000000) := cos_encl2 _ (4133/2048) (isub (-22121601/50000000) (-2112766521/5000000000) (imul_py (-2162528837/5000000000) (-270299723/625000000) pt75.1 hd27.1 (by norm_num)) (imul_px (-49631263/5000000000) (49631263/5000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8968149771/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4531963583/5000000000) := sin_encl2 _ (4133/2048) (iadd (8968149771/10000000000) (4531963583/5000000000) (imul_nn (9015765267/10000000000) (901631167/1000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-5951937/1250000000) (5951937/1250000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-22121601/50000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-2112766521/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8968149771/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (4531963583/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-374302243/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-88227771/1250000000) := imul_px (-374302243/5000000000) (-88227771/1250000000) hp27 hc27 (by norm_num)
  have hi27 : (749008333/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (306727191/2000000000) := imul_nn (749008333/5000000000) (306727191/2000000000) hp27 hs27 (by norm_num)
  have hS27 : (2524612401/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (450809321/1250000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (182999689/625000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (2021468849/5000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (686907/4194304) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2783631/16777216) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28r : (19045214877900971599/409600000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (11908882393805623683/256000000000000000) := imul_nn (19045214877900971599/409600000000000000) (11908882393805623683/256000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (2636963/1048576) (2660189/1048576) hx28r (by norm_num)
  have hd28 := dtrig _ (5173/2048) (11613/1048576) (by norm_num) hx28
  have hc28r : (-4113788591/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2024787721/2500000000) := cos_encl2 _ (5173/2048) (isub (-4113788591/5000000000) (-2024787721/2500000000) (imul_py (-8163614363/10000000000) (-8163113703/10000000000) pt78.1 hd28.1 (by norm_num)) (imul_px (-63962819/10000000000) (63962819/10000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (710580883/1250000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1466456411/2500000000) := sin_encl2 _ (5173/2048) (iadd (710580883/1250000000) (1466456411/2500000000) (imul_nn (721882407/1250000000) (1443853363/2500000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-2825381/312500000) (2825381/312500000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-4113788591/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2024787721/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (710580883/1250000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (1466456411/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-42659303/312500000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-265281841/2000000000) := imul_px (-42659303/312500000) (-265281841/2000000000) hp28 hc28 (by norm_num)
  have hi28 : (232745639/2500000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (97324217/1000000000) := imul_nn (232745639/2500000000) (97324217/1000000000) hp28 hs28 (by norm_num)
  have hS28 : (231902941/2000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (2280065363/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (192948879/500000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (1254044967/2500000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (673943/4194304) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1365735/8388608) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29r : (4811444829070571321/102400000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (770194840601352309/16384000000000000) := imul_nn (4811444829070571321/102400000000000000) (770194840601352309/16384000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (393801/131072) (396727/131072) hx29r (by norm_num)
  have hd29 := dtrig _ (193/64) (1463/131072) (by norm_num) hx29
  have hc29r : (-2483697179/2500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1981224901/2000000000) := cos_encl2 _ (193/64) (isub (-2483697179/2500000000) (-1981224901/2000000000) (imul_py (-1240095701/1250000000) (-9920147613/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_px (-3505777/2500000000) (3505777/2500000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (1145535879/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (136708143/1000000000) := sin_encl2 _ (193/64) (iadd (1145535879/10000000000) (136708143/1000000000) (imul_nn (1256269523/10000000000) (628173893/5000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-27683411/2500000000) (27683411/2500000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-2483697179/2500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-1981224901/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (1145535879/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (136708143/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-1617466053/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-19896517/125000000) := imul_px (-1617466053/10000000000) (-19896517/125000000) hp29 hc29 (by norm_num)
  have hi29 : (92032657/5000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (222572203/10000000000) := imul_nn (92032657/5000000000) (222572203/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-114487837/2500000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (688344003/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (2021521447/5000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (5238752071/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2646603/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2682005/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30r : (38879087269769280079/819200000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (97243634339128462687/2048000000000000000) := imul_nn (38879087269769280079/819200000000000000) (97243634339128462687/2048000000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (3646445/1048576) (3670035/1048576) hx30r (by norm_num)
  have hd30 := dtrig _ (7145/2048) (11795/1048576) (by norm_num) hx30
  have hc30r : (-9441642809/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-292640703/312500000) := cos_encl2 _ (7145/2048) (isub (-9441642809/10000000000) (-292640703/312500000) (imul_py (-9403370107/10000000000) (-4701387599/5000000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-19136351/5000000000) (19136351/5000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-3508219447/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-659290981/2000000000) := sin_encl2 _ (7145/2048) (iadd (-3508219447/10000000000) (-659290981/2000000000) (imul_py (-680488961/2000000000) (-3402229547/10000000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-52887321/5000000000) (52887321/5000000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-9441642809/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-292640703/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-3508219447/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-659290981/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-754670299/5000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-369312173/2500000000) := imul_px (-754670299/5000000000) (-369312173/2500000000) hp30 hc30 (by norm_num)
  have hi30 : (-112164761/2000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-260007603/5000000000) := imul_px (-112164761/2000000000) (-260007603/5000000000) hp30 hs30 (by norm_num)
  have hS30 : (-983645973/5000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-788904689/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (3482219089/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (943747373/2000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (649975/4194304) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2635015/16777216) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31r : (39253907734458878769/819200000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (3068160255108143699/64000000000000000) := imul_nn (39253907734458878769/819200000000000000) (3068160255108143699/64000000000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (2063001/524288) (2074983/524288) hx31r (by norm_num)
  have hd31 := dtrig _ (4041/1024) (5991/524288) (by norm_num) hx31
  have hc31r : (-7015645143/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6850503017/10000000000) := cos_encl2 _ (4041/1024) (isub (-7015645143/10000000000) (-6850503017/10000000000) (imul_py (-6933300409/10000000000) (-6932847751/10000000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-41172367/5000000000) (41172367/5000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-7285428183/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-712650509/1000000000) := sin_encl2 _ (4041/1024) (iadd (-7285428183/10000000000) (-712650509/1000000000) (imul_py (-3603100937/5000000000) (-7205731399/10000000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-79226309/10000000000) (79226309/10000000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-7015645143/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-6850503017/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-7285428183/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-712650509/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-137733893/1250000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-265398961/2500000000) := imul_px (-137733893/1250000000) (-265398961/2500000000) hp31 hc31 (by norm_num)
  have hi31 : (-228848607/2000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-552183407/5000000000) := imul_px (-228848607/2000000000) (-552183407/5000000000) hp31 hs31 (by norm_num)
  have hS31 : (-306916309/1000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-1850500533/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (1168988027/5000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (3614370051/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (1277733/8388608) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1295151/8388608) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32r : (39616827104892842749/819200000000000000) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (99088855196972783739/2048000000000000000) := imul_nn (39616827104892842749/819200000000000000) (99088855196972783739/2048000000000000000) hT hL32 (by norm_num)
  have hx32 := ared 7 (143461/32768) (144219/32768) hx32r (by norm_num)
  have hd32 := dtrig _ (4495/1024) (379/32768) (by norm_num) hx32
  have hc32r : (-3281357951/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3061765831/10000000000) := cos_encl2 _ (4495/1024) (isub (-3281357951/10000000000) (-3061765831/10000000000) (imul_py (-634333593/2000000000) (-3171455817/10000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-54844993/5000000000) (54844993/5000000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32r : (-476019087/500000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-472318967/500000000) := sin_encl2 _ (4495/1024) (iadd (-476019087/500000000) (-472318967/500000000) (imul_py (-4741848857/5000000000) (-4741531683/5000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-18342013/5000000000) (18342013/5000000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hc32 : (-3281357951/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-3061765831/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc32r; exact hc32r
  have hs32 : (-476019087/500000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-472318967/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs32r; exact hs32r
  have hr32 : (-791597/15625000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-93272191/2000000000) := imul_px (-791597/15625000) (-93272191/2000000000) hp32 hc32 (by norm_num)
  have hi32 : (-146989011/1000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1438850237/10000000000) := imul_px (-146989011/1000000000) (-1438850237/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-357578517/1000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-144803843/625000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (108510743/1250000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (1087759907/5000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (628281/4194304) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2547689/16777216) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33r : (9992144483778124073/204800000000000000) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (99968647689913947353/2048000000000000000) := imul_nn (9992144483778124073/204800000000000000) (99968647689913947353/2048000000000000000) hT hL33 (by norm_num)
  have hx33 := ared 7 (630085/131072) (633147/131072) hx33r (by norm_num)
  have hd33 := dtrig _ (9869/2048) (1531/131072) (by norm_num) hx33
  have hc33r : (189271951/2000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (58936087/500000000) := cos_encl2 _ (9869/2048) (isub (189271951/2000000000) (58936087/500000000) (imul_nn (1062504503/10000000000) (33205531/312500000) pt93.1 hd33.1 (by norm_num)) (imul_nx (-29036187/2500000000) (29036187/2500000000) pt93.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33r : (-9955797793/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9930296389/10000000000) := sin_encl2 _ (9869/2048) (iadd (-9955797793/10000000000) (-9930296389/10000000000) (imul_py (-2485846563/2500000000) (-994270793/1000000000) pt93.2 hd33.1 (by norm_num)) (imul_px (-12411541/10000000000) (12411541/10000000000) pt93.1 hd33.2 (by norm_num)) (by norm_num))
  have hc33 : (189271951/2000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (58936087/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc33r; exact hc33r
  have hs33 : (-9955797793/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-9930296389/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs33r; exact hs33r
  have hr33 : (141758883/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (178993727/10000000000) := imul_nn (141758883/10000000000) (178993727/10000000000) hp33 hc33 (by norm_num)
  have hi33 : (-1511828693/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1487497459/10000000000) := imul_px (-1511828693/10000000000) (-1487497459/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-3434026287/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-2137867761/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (-643742749/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (137604471/2000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have e1 := imul_nx (7816579/80000000) (395717873/2500000000) hM hS33 (by norm_num)
  have e2 := imul_px (-4493468979/5000000000) (9605101149/10000000000) hT hI33 (by norm_num)
  have e3 := icmul (4678043139/10000000000) (5906792991/10000000000) (((33:ℕ)):ℝ) (by positivity) hr33 (by norm_num)
  have hPR : (-832955611/2500000000) ≤ PRe 33 σ t ∧ PRe 33 σ t ≤ (267105713/156250000) := iadd (-832955611/2500000000) (267105713/156250000) (iadd (-8009865583/10000000000) (11187972641/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-11985137399/2500000000) (-29831501923/10000000000) hT hS33 (by norm_num)
  have f2 := imul_nx (-63427061/2000000000) (148362587/5000000000) hM hI33 (by norm_num)
  have f3 := icmul (-49890346869/10000000000) (-49087416147/10000000000) (((33:ℕ)):ℝ) (by positivity) hi33 (by norm_num)
  have hPI : (850141377/10000000000) ≤ PIm 33 σ t ∧ PIm 33 σ t ≤ (20375980251/10000000000) := isub (850141377/10000000000) (20375980251/10000000000) (isub (-4823727477/1000000000) (-14757183309/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (69/128) ≤ σ ∧ σ ≤ (139/256) := ⟨h1, h2⟩
  have h2s : (5/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-41252461/5000000000) (-64788239/10000000000) hM hr33 (by norm_num)
  have u2 := imul_px (-21105807697/10000000000) (-10378163729/5000000000) hT hi33 (by norm_num)
  have hY := iadd (-21188312619/10000000000) (-20821115697/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1978083241/10000000000) (2498832837/10000000000) hT hr33 (by norm_num)
  have v2 := imul_nx (679832823/10000000000) (696858539/10000000000) hM hi33 (by norm_num)
  have hYI := isub (640612351/5000000000) (909500007/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2502746583/10000000000) (-1231842041/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-487861042619/2500000000) (-974782526791/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1090145111/1000000000) (1499657631/1250000000) hT h2s (by norm_num)
  have g1 := imul_py (-34929626511/10000000000) (-27636816433/10000000000) hw hr33 (by norm_num)
  have g2 := imul_px (-1813780349/10000000000) (-810794041/5000000000) hwi hi33 (by norm_num)
  have hZ := iadd (-1837170343/500000000) (-5851680903/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (154537753/10000000000) (214743447/10000000000) hwi hr33 (by norm_num)
  have g4 := imul_nx (57999461267/2000000000) (73756232243/2500000000) hw hi33 (by norm_num)
  have hZI := isub (-294870391219/10000000000) (-36222820361/1250000000) g3 g4 (by norm_num)
  have hPR2 : (6985949023/10000000000) ≤ PRe2 33 σ t ∧ PRe2 33 σ t ≤ (27615037083/10000000000) := PRe2_encl 33 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-803980831/10000000000) ≤ PIm2 33 σ t ∧ PIm2 33 σ t ≤ (2375449219/1250000000) := PIm2_encl 33 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6985949023/10000000000)^2 ≤ PRe2 33 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 33 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 33 σ t (69/128) (139/256) (28591/2048) (2547689/16777216) (6985949023/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp33.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (139/256) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (57155/4096) ≤ t) (h4 : t ≤ (28591/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57155/4096) ≤ t ∧ t ≤ (28591/2048) := ⟨h3, h4⟩
  have hM : (-117/256) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2878791/4194304) := rpow_mid 2 (by norm_num) rp96 rp97 h1 h2
  have hx2r : (3961682710485044517/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9908885519707402447/1024000000000000000) := imul_nn (3961682710485044517/409600000000000000) (9908885519707402447/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3553377/1048576) (3558303/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6945/2048) (2463/1048576) (by norm_num) hx2
  have hc2r : (-9696109451/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1936896399/2000000000) := cos_encl2 _ (6945/2048) (isub (-9696109451/10000000000) (-1936896399/2000000000) (imul_py (-969030909/1000000000) (-2422570589/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-5800361/10000000000) (5800361/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2492156177/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2446626231/10000000000) := sin_encl2 _ (6945/2048) (iadd (-2492156177/10000000000) (-2446626231/10000000000) (imul_py (-2469394611/10000000000) (-2469387797/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-11380783/5000000000) (11380783/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9696109451/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1936896399/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2492156177/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2446626231/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3327497557/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-207157441/312500000) := imul_px (-3327497557/5000000000) (-207157441/312500000) hp2 hc2 (by norm_num)
  have hi2 : (-342101897/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-418679557/2500000000) := imul_px (-342101897/2000000000) (-418679557/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1672502443/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (105342559/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-342101897/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-418679557/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9239705/16777216) := rpow_mid 3 (by norm_num) rp98 rp99 h1 h2
  have hx3r : (6279118535877255859/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31410423945335350409/2048000000000000000) := imul_nn (6279118535877255859/409600000000000000) (31410423945335350409/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1448831/524288) (1452673/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5667/2048) (1921/524288) (by norm_num) hx3
  have hc3r : (-4660149737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2323357583/2500000000) := cos_encl2 _ (5667/2048) (isub (-4660149737/5000000000) (-2323357583/2500000000) (imul_py (-465344807/500000000) (-4653416833/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-6701667/5000000000) (6701667/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1811986633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3692199071/10000000000) := sin_encl2 _ (5667/2048) (iadd (1811986633/5000000000) (3692199071/10000000000) (imul_nn (365807389/1000000000) (3658098447/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-2131289/625000000) (2131289/625000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4660149737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2323357583/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1811986633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3692199071/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2566481163/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2548122259/5000000000) := imul_px (-2566481163/5000000000) (-2548122259/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1987280609/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2033402337/10000000000) := imul_nn (1987280609/10000000000) (2033402337/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-5587367/31250000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-172528263/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (69192781/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (358684109/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7903515/16777216) := rpow_mid 4 (by norm_num) rp100 rp101 h1 h2
  have hx4r : (7923365420975404449/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1981777103940211049/102400000000000000) := imul_nn (7923365420975404449/409600000000000000) (1981777103940211049/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (259159/524288) (264105/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (511/1024) (2473/524288) (by norm_num) hx4
  have hc4r : (1094729023/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (550192299/625000000) := cos_encl2 _ (511/1024) (isub (1094729023/1250000000) (550192299/625000000) (imul_nn (2195101411/2500000000) (2195125831/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1128673/500000000) (1128673/500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4744213199/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4827099481/10000000000) := sin_encl2 _ (511/1024) (iadd (4744213199/10000000000) (4827099481/10000000000) (imul_nn (119640743/250000000) (59821037/125000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-41416521/10000000000) (41416521/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1094729023/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (550192299/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4744213199/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4827099481/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2051704971/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4147008027/10000000000) := imul_nn (2051704971/5000000000) (4147008027/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2222861913/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (568494993/2500000000) := imul_nn (2222861913/10000000000) (568494993/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (1157726251/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2421725397/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2499633037/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2632664081/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7001663/16777216) := rpow_mid 5 (by norm_num) rp102 rp103 h1 h2
  have hx5r : (18397484777023531977/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4601543935442879909/204800000000000000) := imul_nn (18397484777023531977/819200000000000000) (4601543935442879909/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1891793/524288) (1897519/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7401/2048) (2863/524288) (by norm_num) hx5
  have hc5r : (-8930639849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1776166667/2000000000) := cos_encl2 _ (7401/2048) (isub (-8930639849/10000000000) (-1776166667/2000000000) (imul_py (-1781160597/2000000000) (-8905670199/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-97019/39062500) (97019/39062500) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2298446363/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4499560377/10000000000) := sin_encl2 _ (7401/2048) (iadd (-2298446363/5000000000) (-4499560377/10000000000) (imul_py (-4548260459/10000000000) (-1137048161/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-48632267/10000000000) (48632267/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8930639849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1776166667/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2298446363/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4499560377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3727038539/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-460377767/1250000000) := imul_px (-3727038539/10000000000) (-460377767/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-959214381/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-18660389/100000000) := imul_px (-959214381/5000000000) (-18660389/100000000) hp5 hs5 (by norm_num)
  have hS5 : (-1411586037/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1261296739/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (23248171/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (766625181/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6341737/16777216) := rpow_mid 6 (by norm_num) rp104 rp105 h1 h2
  have hx6r : (20481602492735220151/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10245638996944953299/409600000000000000) := imul_nn (20481602492735220151/819200000000000000) (10245638996944953299/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (201595/32768) (201989/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (3153/512) (197/32768) (by norm_num) hx6
  have hc6r : (247858131/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4964746611/5000000000) := cos_encl2 _ (3153/512) (isub (247858131/250000000) (4964746611/5000000000) (imul_nn (1240227447/1250000000) (4960999443/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-117099/156250000) (117099/156250000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-326555309/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1186897327/10000000000) := sin_encl2 _ (3153/512) (iadd (-326555309/2500000000) (-1186897327/10000000000) (imul_py (-623285273/5000000000) (-1246548017/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-5965069/1000000000) (5965069/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (247858131/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4964746611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-326555309/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1186897327/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (930361049/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3753318463/10000000000) := imul_nn (930361049/2500000000) (3753318463/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-123436921/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-111378537/2500000000) := imul_px (-123436921/2500000000) (-111378537/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2309858159/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (623005431/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (87456591/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (321111033/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5832547/16777216) := rpow_mid 7 (by norm_num) rp106 rp107 h1 h2
  have hx7r : (22243698913840606349/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13908879267916482141/512000000000000000) := imul_nn (22243698913840606349/819200000000000000) (13908879267916482141/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1059171/524288) (1066141/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4151/2048) (3485/524288) (by norm_num) hx7
  have hc7r : (-4463811957/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4344359807/10000000000) := cos_encl2 _ (4151/2048) (isub (-4463811957/10000000000) (-4344359807/10000000000) (imul_py (-4404134531/10000000000) (-4404037233/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29838713/5000000000) (29838713/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1789695521/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4503612741/5000000000) := sin_encl2 _ (4151/2048) (iadd (1789695521/2000000000) (4503612741/5000000000) (imul_nn (2244438093/2500000000) (1795590143/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-29274767/10000000000) (29274767/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4463811957/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4344359807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1789695521/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4503612741/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-775915177/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-187358171/1250000000) := imul_px (-775915177/5000000000) (-187358171/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (617470181/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (626266789/2000000000) := imul_nn (617470181/2000000000) (626266789/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (151605561/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (248289089/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (396850937/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1726222489/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2712317/8388608) := rpow_mid 8 (by norm_num) rp108 rp109 h1 h2
  have hx8r : (23770096262931517331/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59453313118193665657/2048000000000000000) := imul_nn (23770096262931517331/819200000000000000) (59453313118193665657/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4071695/1048576) (4086513/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7967/2048) (7409/1048576) (by norm_num) hx8
  have hc8r : (-7374892873/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1819633631/2500000000) := cos_encl2 _ (7967/2048) (isub (-7374892873/10000000000) (-1819633631/2500000000) (imul_py (-7326805147/10000000000) (-29306489/40000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-24043863/5000000000) (24043863/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-685749701/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3376894017/5000000000) := sin_encl2 _ (7967/2048) (iadd (-685749701/1000000000) (-3376894017/5000000000) (imul_py (-6805727467/10000000000) (-6805557577/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-51769543/10000000000) (51769543/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7374892873/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1819633631/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-685749701/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3376894017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2384549059/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2334352193/10000000000) := imul_px (-2384549059/10000000000) (-2334352193/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-443451541/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2166056897/10000000000) := imul_px (-443451541/2000000000) (-2166056897/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-813260627/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1341195837/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (957549791/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1286388081/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (79509/262144) := rpow_mid 9 (by norm_num) rp110 rp111 h1 h2
  have hx9r : (6279118535879907851/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62820847890645340601/2048000000000000000) := imul_nn (6279118535879907851/204800000000000000) (62820847890645340601/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5795325/1048576) (5810691/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5667/1024) (7683/1048576) (by norm_num) hx9
  have hc9r : (5682481/7812500) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7373554033/10000000000) := cos_encl2 _ (5667/1024) (isub (5682481/7812500) (7373554033/10000000000) (imul_nn (7323466561/10000000000) (457728947/625000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-49890881/10000000000) (49890881/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6862769527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3377632309/5000000000) := sin_encl2 _ (5667/1024) (iadd (-6862769527/10000000000) (-3377632309/5000000000) (imul_py (-3404554231/5000000000) (-6808925683/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-10732213/2000000000) (10732213/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5682481/7812500) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7373554033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6862769527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3377632309/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2187239707/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1118209663/5000000000) := imul_nn (2187239707/10000000000) (1118209663/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2081496973/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-203137819/1000000000) := imul_px (-2081496973/10000000000) (-203137819/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (560718453/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (895223489/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-561973591/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-744990109/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2402821/8388608) := rpow_mid 10 (by norm_num) rp112 rp113 h1 h2
  have hx10r : (2632085019800424041/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32916605196909136179/1024000000000000000) := imul_nn (2632085019800424041/81920000000000000) (32916605196909136179/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (374349/524288) (382387/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (739/1024) (4019/524288) (by norm_num) hx10
  have hc10r : (7456107779/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7557613837/10000000000) := cos_encl2 _ (739/1024) (isub (7456107779/10000000000) (7557613837/10000000000) (imul_nn (3753375263/5000000000) (750697109/1000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-50642747/10000000000) (50642747/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6548725599/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6664011093/10000000000) := sin_encl2 _ (739/1024) (iadd (6548725599/10000000000) (6664011093/10000000000) (imul_nn (6606271293/10000000000) (6606465399/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-28772847/5000000000) (28772847/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7456107779/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7557613837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6548725599/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6664011093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (423318191/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2164792209/10000000000) := imul_nn (423318191/2000000000) (2164792209/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (371801851/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (119301869/625000000) := imul_nn (371801851/2000000000) (119301869/625000000) hp10 hs10 (by norm_num)
  have hS10 : (83665919/312500000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1530007849/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (735062073/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (232767959/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4563273/16777216) := rpow_mid 11 (by norm_num) rp114 rp115 h1 h2
  have hx11r : (13705170431673734027/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68558223744603728433/2048000000000000000) := imul_nn (13705170431673734027/409600000000000000) (68558223744603728433/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2143017/1048576) (2159831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2101/1024) (8407/1048576) (by norm_num) hx11
  have hc11r : (-4697397493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4555089713/10000000000) := cos_encl2 _ (2101/1024) (isub (-4697397493/10000000000) (-4555089713/10000000000) (imul_py (-92526359/200000000) (-578271157/1250000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-71079543/10000000000) (71079543/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1765625711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4451298439/5000000000) := sin_encl2 _ (2101/1024) (iadd (1765625711/2000000000) (4451298439/5000000000) (imul_nn (1773044049/2000000000) (2216376297/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-3709169/1000000000) (3709169/1000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4697397493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4555089713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1765625711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4451298439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-127765579/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-19178077/156250000) := imul_px (-127765579/1000000000) (-19178077/156250000) hp11 hc11 (by norm_num)
  have hi11 : (475758703/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (38743/160000) := imul_nn (475758703/2000000000) (38743/160000) hp11 hs11 (by norm_num)
  have hS11 : (699826809/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (183261877/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (778463897/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (717055459/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4352697/16777216) := rpow_mid 12 (by norm_num) rp116 rp117 h1 h2
  have hx12r : (28404967913715917153/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (71045966024114239763/2048000000000000000) := imul_nn (28404967913715917153/819200000000000000) (71045966024114239763/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3415981/1048576) (3433555/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6689/2048) (8787/1048576) (by norm_num) hx12
  have hc12r : (-4966490497/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1238977123/1250000000) := cos_encl2 _ (6689/2048) (isub (-4966490497/5000000000) (-1238977123/1250000000) (imul_py (-9922573189/10000000000) (-9922224789/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-2081561/2000000000) (2081561/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1325141401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1158796729/10000000000) := sin_encl2 _ (6689/2048) (iadd (-1325141401/10000000000) (-1158796729/10000000000) (imul_py (-124199087/1000000000) (-62097363/500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-83150531/10000000000) (83150531/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4966490497/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1238977123/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1325141401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1158796729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-257702211/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1273343987/5000000000) := imul_px (-257702211/1000000000) (-1273343987/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-85948989/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-59546977/2000000000) := imul_px (-85948989/2500000000) (-59546977/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-294342123/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-178517301/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (173128727/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (328754241/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2083789/8388608) := rpow_mid 13 (by norm_num) rp118 rp119 h1 h2
  have hx13r : (29319936105132107169/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7333446707920833613/204800000000000000) := imul_nn (29319936105132107169/819200000000000000) (7333446707920833613/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1146795/262144) (1151317/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8977/2048) (2261/262144) (by norm_num) hx13
  have hc13r : (-3313424807/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-630012163/2000000000) := cos_encl2 _ (8977/2048) (isub (-3313424807/10000000000) (-630012163/2000000000) (imul_py (-807950729/2500000000) (-1615841353/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-81621891/10000000000) (81621891/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9491248529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4717573867/5000000000) := sin_encl2 _ (8977/2048) (iadd (-9491248529/10000000000) (-4717573867/5000000000) (imul_py (-946337413/1000000000) (-9463022133/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-27874399/10000000000) (27874399/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3313424807/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-630012163/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9491248529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4717573867/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-823077937/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-774695257/10000000000) := imul_px (-823077937/10000000000) (-774695257/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2357692633/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2320388283/10000000000) := imul_px (-2357692633/10000000000) (-2320388283/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2000446429/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1488764461/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (412366999/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (967154127/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4003211/16777216) := rpow_mid 14 (by norm_num) rp120 rp121 h1 h2
  have hx14r : (377088304185266149/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9431661013881925229/256000000000000000) := imul_nn (377088304185266149/10240000000000000) (9431661013881925229/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1417963/262144) (1422613/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (1387/256) (2325/262144) (by norm_num) hx14
  have hc14r : (3208491223/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3276134049/5000000000) := cos_encl2 _ (1387/256) (isub (3208491223/5000000000) (3276134049/5000000000) (imul_nn (1296899549/2000000000) (6484752799/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-67515299/10000000000) (67515299/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3834935759/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1888635837/2500000000) := sin_encl2 _ (1387/256) (iadd (-3834935759/5000000000) (-1888635837/2500000000) (imul_py (-1522471427/2000000000) (-7612057731/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-57514383/10000000000) (57514383/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3208491223/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3276134049/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3834935759/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1888635837/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (94715657/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (390859123/2500000000) := imul_nn (94715657/625000000) (390859123/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-183010781/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-44602493/250000000) := imul_px (-183010781/1000000000) (-44602493/250000000) hp14 hs14 (by norm_num)
  have hS14 : (-484995917/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (74672031/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1417740811/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-816945593/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3856021/16777216) := rpow_mid 15 (by norm_num) rp122 rp123 h1 h2
  have hx15r : (30955721848788628801/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (302444778514604869/8000000000000000) := imul_nn (30955721848788628801/819200000000000000) (302444778514604869/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (92935/1048576) (111865/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (25/256) (9465/1048576) (by norm_num) hx15
  have hc15r : (9943147753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2490288783/2500000000) := cos_encl2 _ (25/256) (isub (9943147753/10000000000) (2490288783/2500000000) (imul_nn (9951948717/10000000000) (1244044271/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-2200241/2500000000) (2200241/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (177027223/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (532423117/5000000000) := sin_encl2 _ (25/256) (iadd (177027223/2000000000) (532423117/5000000000) (imul_nn (974971313/10000000000) (243752759/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-44917599/5000000000) (44917599/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9943147753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2490288783/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (177027223/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (532423117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (226125083/1000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2289439641/10000000000) := imul_nn (226125083/1000000000) (2289439641/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (201295889/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (244740811/10000000000) := imul_nn (201295889/10000000000) (244740811/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1776254913/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (295513959/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-608222461/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-286102391/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3723237/16777216) := rpow_mid 16 (by norm_num) rp124 rp125 h1 h2
  have hx16r : (15846730841956101451/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19817771039395791879/512000000000000000) := imul_nn (15846730841956101451/409600000000000000) (19817771039395791879/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (518621/524288) (528419/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2045/2048) (4899/524288) (by norm_num) hx16
  have hc16r : (5336553219/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5493897353/10000000000) := cos_encl2 _ (2045/2048) (isub (5336553219/10000000000) (5493897353/10000000000) (imul_nn (5415107079/10000000000) (5415343493/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-3927693/500000000) (3927693/500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8355817713/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2114346939/2500000000) := sin_encl2 _ (2045/2048) (iadd (8355817713/10000000000) (2114346939/2500000000) (imul_nn (840641923/1000000000) (8406786239/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-50601517/10000000000) (50601517/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5336553219/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5493897353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8355817713/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2114346939/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1171540771/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1219217891/10000000000) := imul_nn (1171540771/10000000000) (1219217891/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1834364003/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1876882257/10000000000) := imul_nn (1834364003/10000000000) (1876882257/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (736948921/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3583329563/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (617919081/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (52187099/400000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3602673/16777216) := rpow_mid 17 (by norm_num) rp126 rp127 h1 h2
  have hx17r : (8096615433973964989/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (81004402719936860601/2048000000000000000) := imul_nn (8096615433973964989/204800000000000000) (81004402719936860601/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (962141/524288) (972195/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1889/1024) (5027/524288) (by norm_num) hx17
  have hc17r : (-2797479591/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-653185083/2500000000) := cos_encl2 _ (1889/1024) (isub (-2797479591/10000000000) (-653185083/2500000000) (imul_py (-2705172137/10000000000) (-1352523893/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-46153727/5000000000) (46153727/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4800385501/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (386123569/400000000) := sin_encl2 _ (1889/1024) (iadd (4800385501/5000000000) (386123569/400000000) (imul_nn (4813354423/5000000000) (9627151381/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-6484461/2500000000) (6484461/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2797479591/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-653185083/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4800385501/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (386123569/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-300359851/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-554873837/10000000000) := imul_px (-300359851/5000000000) (-554873837/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (101946921/500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2072866197/10000000000) := imul_nn (101946921/500000000) (2072866197/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1173537991/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1514227863/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2656857501/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (422192959/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3492581/16777216) := rpow_mid 18 (by norm_num) rp128 rp129 h1 h2
  have hx18r : (4129979945562538193/102400000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4131930946501742123/102400000000000000) := imul_nn (4129979945562538193/102400000000000000) (4131930946501742123/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1380133/524288) (1390299/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5411/2048) (5083/524288) (by norm_num) hx18
  have hc18r : (-2206161611/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8731357387/10000000000) := cos_encl2 _ (5411/2048) (isub (-2206161611/2500000000) (-8731357387/10000000000) (imul_py (-8778208191/10000000000) (-219444891/250000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-46438253/10000000000) (46438253/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4704561233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (974999347/2000000000) := sin_encl2 _ (5411/2048) (iadd (4704561233/10000000000) (974999347/2000000000) (imul_nn (1197416607/2500000000) (239494577/500000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-17021039/2000000000) (17021039/2000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2206161611/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8731357387/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4704561233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (974999347/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1837062389/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-898616433/5000000000) := imul_px (-1837062389/10000000000) (-898616433/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (48418543/500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (507423907/5000000000) := imul_nn (48418543/500000000) (507423907/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (510013593/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (61561143/500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3625228361/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2196195743/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (847885/4194304) := rpow_mid 19 (by norm_num) rp130 rp131 h1 h2
  have hx19r : (33657881970840819069/819200000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10523056856671662947/256000000000000000) := imul_nn (33657881970840819069/819200000000000000) (10523056856671662947/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (887925/262144) (893067/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6957/2048) (2571/262144) (by norm_num) hx19
  have hc19r : (-9700448969/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4825216561/5000000000) := cos_encl2 _ (6957/2048) (isub (-9700448969/10000000000) (-4825216561/5000000000) (imul_py (-9675673719/10000000000) (-2418802093/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-99101/40000000) (99101/40000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-131051303/500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-607778637/2500000000) := sin_encl2 _ (6957/2048) (iadd (-131051303/500000000) (-607778637/2500000000) (imul_py (-2526131051/10000000000) (-2526009557/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-94895009/10000000000) (94895009/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9700448969/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4825216561/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-131051303/500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-607778637/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1960960669/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1928537467/10000000000) := imul_px (-1960960669/10000000000) (-1928537467/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-529844447/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-485832649/10000000000) := imul_px (-529844447/10000000000) (-485832649/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-362736769/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-697314607/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1547691957/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3906558837/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3298387/16777216) := rpow_mid 20 (by norm_num) rp132 rp133 h1 h2
  have hx20r : (34244215618984903119/819200000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85650981433207774217/2048000000000000000) := imul_nn (34244215618984903119/819200000000000000) (85650981433207774217/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4302207/1048576) (4322945/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8423/2048) (10369/1048576) (by norm_num) hx20
  have hc20r : (-5724727107/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2780588507/5000000000) := cos_encl2 _ (8423/2048) (isub (-5724727107/10000000000) (-2780588507/5000000000) (imul_py (-2821545007/5000000000) (-5642814107/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-81637093/10000000000) (81637093/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8311439103/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8199430387/10000000000) := sin_encl2 _ (8423/2048) (iadd (-8311439103/10000000000) (-8199430387/10000000000) (imul_py (-4127818283/5000000000) (-2063808231/2500000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-55802537/10000000000) (55802537/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5724727107/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2780588507/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8311439103/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8199430387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1125476687/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1080601639/10000000000) := imul_px (-1125476687/10000000000) (-1080601639/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-817011079/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-39831127/250000000) := imul_px (-817011079/5000000000) (-39831127/250000000) hp20 hs20 (by norm_num)
  have hS20 : (-2576423763/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-888958123/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (365340439/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2313313757/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3212155/16777216) := rpow_mid 21 (by norm_num) rp134 rp135 h1 h2
  have hx21r : (34801935985605680311/819200000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (544037131356100207/12800000000000000) := imul_nn (34801935985605680311/819200000000000000) (544037131356100207/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5016089/1048576) (5037543/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4909/1024) (10727/1048576) (by norm_num) hx21
  have hc21r : (712656271/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (916620121/10000000000) := cos_encl2 _ (4909/1024) (isub (712656271/10000000000) (916620121/10000000000) (imul_nn (814616881/10000000000) (814659511/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-10196061/1000000000) (10196061/1000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4987547637/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9957905701/10000000000) := sin_encl2 _ (4909/1024) (iadd (-4987547637/5000000000) (-9957905701/10000000000) (imul_py (-4983380627/5000000000) (-9966239721/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-416701/500000000) (416701/500000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (712656271/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (916620121/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4987547637/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9957905701/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (134831411/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (350991/20000000) := imul_nn (134831411/10000000000) (350991/20000000) hp21 hc21 (by norm_num)
  have hi21 : (-381965067/2000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-941995839/5000000000) := imul_px (-381965067/2000000000) (-941995839/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-76299761/312500000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-801210373/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-448463579/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (429322079/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3094441/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (783009/4194304) := rpow_mid 22 (by norm_num) rp136 rp137 h1 h2
  have hx22r : (35333706284328130763/819200000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (88375994783993258883/2048000000000000000) := imul_nn (35333706284328130763/819200000000000000) (88375994783993258883/2048000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2848197/524288) (2859067/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11147/2048) (5435/524288) (by norm_num) hx22
  have hc22r : (412169683/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (42184393/62500000) := cos_encl2 _ (11147/2048) (isub (412169683/625000000) (42184393/62500000) (imul_nn (6671929647/10000000000) (6672288161/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-77214719/10000000000) (77214719/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1879423991/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3689479997/5000000000) := sin_encl2 _ (11147/2048) (iadd (-1879423991/2500000000) (-3689479997/5000000000) (imul_py (-744852809/1000000000) (-1862031967/2500000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-34583937/5000000000) (34583937/5000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (412169683/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (42184393/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1879423991/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3689479997/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (608174689/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (50400939/400000000) := imul_nn (608174689/5000000000) (50400939/400000000) hp22 hc22 (by norm_num)
  have hi22 : (-1403432751/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-272199587/2000000000) := imul_px (-1403432751/10000000000) (-272199587/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-612621487/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-342397271/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-185189633/1000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-58229741/625000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3020123/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1528673/8388608) := rpow_mid 23 (by norm_num) rp138 rp139 h1 h2
  have hx23r : (17920917191137661393/409600000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (89646915127655973777/2048000000000000000) := imul_nn (17920917191137661393/409600000000000000) (89646915127655973777/2048000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6347159/1048576) (6368873/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (6209/1024) (10857/1048576) (by norm_num) hx23
  have hc23r : (9736520381/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4891087921/5000000000) := cos_encl2 _ (6209/1024) (isub (9736520381/10000000000) (4891087921/5000000000) (imul_nn (4879543269/5000000000) (1951921937/2000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-22566157/10000000000) (22566157/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-570126299/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2078285549/10000000000) := sin_encl2 _ (6209/1024) (iadd (-570126299/2500000000) (-2078285549/10000000000) (imul_py (-1089726893/5000000000) (-2179336959/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-10105141/1000000000) (10105141/1000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9736520381/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4891087921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-570126299/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2078285549/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (876351867/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1782625687/10000000000) := imul_nn (876351867/5000000000) (1782625687/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-207790537/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-374119161/10000000000) := imul_px (-207790537/5000000000) (-374119161/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (13186519/250000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (22503569/156250000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-566869351/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1305795017/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (1475321/8388608) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2987505/16777216) := rpow_mid 24 (by norm_num) rp140 rp141 h1 h2
  have hx24r : (36328333334696568431/819200000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (90863737063503770213/2048000000000000000) := imul_nn (36328333334696568431/819200000000000000) (90863737063503770213/2048000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (47685/131072) (50491/131072) hx24r (by norm_num)
  have hd24 := dtrig _ (767/2048) (1403/131072) (by norm_num) hx24
  have hc24r : (9267173053/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1168252609/1250000000) := cos_encl2 _ (767/2048) (isub (9267173053/10000000000) (1168252609/1250000000) (imul_nn (74450643/80000000) (186137271/200000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-19578661/5000000000) (19578661/5000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (444793843/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1878901203/5000000000) := sin_encl2 _ (767/2048) (iadd (444793843/1250000000) (1878901203/5000000000) (imul_nn (3657971789/10000000000) (3658181361/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-19924209/2000000000) (19924209/2000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9267173053/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1168252609/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (444793843/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1878901203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (325967193/2000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (83211911/500000000) := imul_nn (325967193/2000000000) (83211911/500000000) hp24 hc24 (by norm_num)
  have hi24 : (625814149/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (167287193/2500000000) := imul_nn (625814149/10000000000) (167287193/2500000000) hp24 hs24 (by norm_num)
  have hS24 : (86291869/400000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (776116659/2500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-328332651/2000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-127329249/2000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (721375/4194304) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (91313/524288) := rpow_mid 25 (by norm_num) rp142 rp143 h1 h2
  have hx25r : (4599371194257200417/102400000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (92030878708832409509/2048000000000000000) := imul_nn (4599371194257200417/102400000000000000) (92030878708832409509/2048000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (978353/1048576) (1001039/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (1933/2048) (11343/1048576) (by norm_num) hx25
  have hc25r : (577881869/1000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5954367267/10000000000) := cos_encl2 _ (1933/2048) (isub (577881869/1000000000) (5954367267/10000000000) (imul_nn (5866421347/10000000000) (586676461/1000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-87602657/10000000000) (87602657/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8034276473/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8161678077/10000000000) := sin_encl2 _ (1933/2048) (iadd (8034276473/10000000000) (8161678077/10000000000) (imul_nn (8097740363/10000000000) (8098214187/10000000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-6346389/1000000000) (6346389/1000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (577881869/1000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5954367267/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8034276473/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8161678077/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (993894417/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (1037046697/10000000000) := imul_nn (993894417/10000000000) (1037046697/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (1381808803/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (710742293/5000000000) := imul_nn (1381808803/10000000000) (710742293/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (1575595571/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4141513333/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-64963613/2500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (784838341/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (706067/4194304) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2860447/16777216) := rpow_mid 26 (by norm_num) rp144 rp145 h1 h2
  have hx26r : (37243301526112758447/819200000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (93152238118597895171/2048000000000000000) := imul_nn (37243301526112758447/819200000000000000) (93152238118597895171/2048000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1552639/1048576) (1575681/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3055/2048) (11521/1048576) (by norm_num) hx26
  have hc26r : (340284791/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (899675869/10000000000) := cos_encl2 _ (3055/2048) (isub (340284791/5000000000) (899675869/10000000000) (imul_nn (395049439/5000000000) (790146573/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-6845581/625000000) (6845581/625000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (77808213/78125000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2494354027/2500000000) := sin_encl2 _ (3055/2048) (iadd (77808213/78125000) (2494354027/2500000000) (imul_nn (2492033207/2500000000) (623045909/625000000) pt72.2 hd26.1 (by norm_num)) (imul_px (-2170391/2500000000) (2170391/2500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (340284791/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (899675869/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (77808213/78125000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (2494354027/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (7160421/625000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (4793471/312500000) := imul_nn (7160421/625000000) (4793471/312500000) hp26 hc26 (by norm_num)
  have hi26 : (335313791/2000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (425277203/2500000000) := imul_nn (335313791/2000000000) (425277203/2500000000) hp26 hs26 (by norm_num)
  have hS26 : (1632878939/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (858980881/2000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1416714503/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2485947153/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2766575/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (700607/4194304) := rpow_mid 27 (by norm_num) rp146 rp147 h1 h2
  have hx27r : (4709338901910585313/102400000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (94231271835955502339/2048000000000000000) := imul_nn (4709338901910585313/102400000000000000) (94231271835955502339/2048000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (263069/131072) (265955/131072) hx27r (by norm_num)
  have hd27 := dtrig _ (4133/2048) (1443/131072) (by norm_num) hx27
  have hc27r : (-22121601/50000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2112766521/5000000000) := cos_encl2 _ (4133/2048) (isub (-22121601/50000000) (-2112766521/5000000000) (imul_py (-2162528837/5000000000) (-270299723/625000000) pt75.1 hd27.1 (by norm_num)) (imul_px (-49631263/5000000000) (49631263/5000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8968149771/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4531963583/5000000000) := sin_encl2 _ (4133/2048) (iadd (8968149771/10000000000) (4531963583/5000000000) (imul_nn (9015765267/10000000000) (901631167/1000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-5951937/1250000000) (5951937/1250000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-22121601/50000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-2112766521/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8968149771/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (4531963583/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-739028383/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-696793441/10000000000) := imul_px (-739028383/10000000000) (-696793441/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (295770871/2000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (757008889/5000000000) := imul_nn (295770871/2000000000) (757008889/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (505345899/2000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (899527741/2500000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (1447784429/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (3999964931/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2712095/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2747633/16777216) := rpow_mid 28 (by norm_num) rp148 rp149 h1 h2
  have hx28r : (19045214877900971599/409600000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (11908882393805623683/256000000000000000) := imul_nn (19045214877900971599/409600000000000000) (11908882393805623683/256000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (2636963/1048576) (2660189/1048576) hx28r (by norm_num)
  have hd28 := dtrig _ (5173/2048) (11613/1048576) (by norm_num) hx28
  have hc28r : (-4113788591/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2024787721/2500000000) := cos_encl2 _ (5173/2048) (isub (-4113788591/5000000000) (-2024787721/2500000000) (imul_py (-8163614363/10000000000) (-8163113703/10000000000) pt78.1 hd28.1 (by norm_num)) (imul_px (-63962819/10000000000) (63962819/10000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (710580883/1250000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1466456411/2500000000) := sin_encl2 _ (5173/2048) (iadd (710580883/1250000000) (1466456411/2500000000) (imul_nn (721882407/1250000000) (1443853363/2500000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-2825381/312500000) (2825381/312500000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-4113788591/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2024787721/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (710580883/1250000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (1466456411/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-1347444211/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-261851151/2000000000) := imul_px (-1347444211/10000000000) (-261851151/2000000000) hp28 hc28 (by norm_num)
  have hi28 : (918942861/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (960656173/10000000000) := imul_nn (918942861/10000000000) (960656173/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (294821321/2500000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (2288855209/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (3814511719/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (310038819/625000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2660545/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (2695777/16777216) := rpow_mid 29 (by norm_num) rp150 rp151 h1 h2
  have hx29r : (4811444829070571321/102400000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (770194840601352309/16384000000000000) := imul_nn (4811444829070571321/102400000000000000) (770194840601352309/16384000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (393801/131072) (396727/131072) hx29r (by norm_num)
  have hd29 := dtrig _ (193/64) (1463/131072) (by norm_num) hx29
  have hc29r : (-2483697179/2500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1981224901/2000000000) := cos_encl2 _ (193/64) (isub (-2483697179/2500000000) (-1981224901/2000000000) (imul_py (-1240095701/1250000000) (-9920147613/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_px (-3505777/2500000000) (3505777/2500000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (1145535879/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (136708143/1000000000) := sin_encl2 _ (193/64) (iadd (1145535879/10000000000) (136708143/1000000000) (imul_nn (1256269523/10000000000) (628173893/5000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-27683411/2500000000) (27683411/2500000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-2483697179/2500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-1981224901/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (1145535879/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (136708143/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-798165051/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1570921541/10000000000) := imul_px (-798165051/5000000000) (-1570921541/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (181660041/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (10983189/500000000) := imul_nn (181660041/10000000000) (10983189/500000000) hp29 hs29 (by norm_num)
  have hS29 : (-208522409/5000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (179483417/2500000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (49952147/125000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (1295071221/2500000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2611673/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (165413/1048576) := rpow_mid 30 (by norm_num) rp152 rp153 h1 h2
  have hx30r : (38879087269769280079/819200000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (97243634339128462687/2048000000000000000) := imul_nn (38879087269769280079/819200000000000000) (97243634339128462687/2048000000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (3646445/1048576) (3670035/1048576) hx30r (by norm_num)
  have hd30 := dtrig _ (7145/2048) (11795/1048576) (by norm_num) hx30
  have hc30r : (-9441642809/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-292640703/312500000) := cos_encl2 _ (7145/2048) (isub (-9441642809/10000000000) (-292640703/312500000) (imul_py (-9403370107/10000000000) (-4701387599/5000000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-19136351/5000000000) (19136351/5000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-3508219447/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-659290981/2000000000) := sin_encl2 _ (7145/2048) (iadd (-3508219447/10000000000) (-659290981/2000000000) (imul_py (-680488961/2000000000) (-3402229547/10000000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-52887321/5000000000) (52887321/5000000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-9441642809/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-292640703/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-3508219447/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-659290981/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-744710189/5000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1457751889/10000000000) := imul_px (-744710189/5000000000) (-1457751889/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-553422073/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-513152019/10000000000) := imul_px (-553422073/10000000000) (-513152019/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-476616299/2500000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-739818221/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (3442749687/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (933426573/2000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1282629/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2599905/16777216) := rpow_mid 31 (by norm_num) rp154 rp155 h1 h2
  have hx31r : (39253907734458878769/819200000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (3068160255108143699/64000000000000000) := imul_nn (39253907734458878769/819200000000000000) (3068160255108143699/64000000000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (2063001/524288) (2074983/524288) hx31r (by norm_num)
  have hd31 := dtrig _ (4041/1024) (5991/524288) (by norm_num) hx31
  have hc31r : (-7015645143/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6850503017/10000000000) := cos_encl2 _ (4041/1024) (isub (-7015645143/10000000000) (-6850503017/10000000000) (imul_py (-6933300409/10000000000) (-6932847751/10000000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-41172367/5000000000) (41172367/5000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-7285428183/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-712650509/1000000000) := sin_encl2 _ (4041/1024) (iadd (-7285428183/10000000000) (-712650509/1000000000) (imul_py (-3603100937/5000000000) (-7205731399/10000000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-79226309/10000000000) (79226309/10000000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-7015645143/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-6850503017/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-7285428183/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-712650509/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-108718937/1000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-1047450761/10000000000) := imul_px (-108718937/1000000000) (-1047450761/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-28224917/250000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-544825917/5000000000) := imul_px (-28224917/250000000) (-544825917/5000000000) hp31 hs31 (by norm_num)
  have hS31 : (-1496827283/5000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-893634491/5000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (2313753007/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (3577481031/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2521103/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2555471/16777216) := rpow_mid 32 (by norm_num) rp156 rp157 h1 h2
  have hx32r : (39616827104892842749/819200000000000000) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (99088855196972783739/2048000000000000000) := imul_nn (39616827104892842749/819200000000000000) (99088855196972783739/2048000000000000000) hT hL32 (by norm_num)
  have hx32 := ared 7 (143461/32768) (144219/32768) hx32r (by norm_num)
  have hd32 := dtrig _ (4495/1024) (379/32768) (by norm_num) hx32
  have hc32r : (-3281357951/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3061765831/10000000000) := cos_encl2 _ (4495/1024) (isub (-3281357951/10000000000) (-3061765831/10000000000) (imul_py (-634333593/2000000000) (-3171455817/10000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-54844993/5000000000) (54844993/5000000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32r : (-476019087/500000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-472318967/500000000) := sin_encl2 _ (4495/1024) (iadd (-476019087/500000000) (-472318967/500000000) (imul_py (-4741848857/5000000000) (-4741531683/5000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-18342013/5000000000) (18342013/5000000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hc32 : (-3281357951/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-3061765831/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc32r; exact hc32r
  have hs32 : (-476019087/500000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-472318967/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs32r; exact hs32r
  have hr32 : (-62476211/1250000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-460089863/10000000000) := imul_px (-62476211/1250000000) (-460089863/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-725062473/5000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-177437777/1250000000) := imul_px (-725062473/5000000000) (-177437777/1250000000) hp32 hs32 (by norm_num)
  have hS32 : (-1746732127/5000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-449471769/2000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (863628061/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (431595763/2000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have e1 := imul_nx (254583619/2500000000) (319324467/2000000000) hM hS32 (by norm_num)
  have e2 := imul_nn (3012735707/2500000000) (15063176831/5000000000) hT hI32 (by norm_num)
  have e3 := icmul (-62476211/39062500) (-460089863/312500000) (((32:ℕ)):ℝ) (by positivity) hr32 (by norm_num)
  have hPR : (-365579089/1250000000) ≤ PRe 32 σ t ∧ PRe 32 σ t ≤ (17000100381/10000000000) := iadd (-365579089/1250000000) (17000100381/10000000000) (iadd (1633659663/1250000000) (31722975997/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-12192582579/2500000000) (-15679662449/5000000000) hT hS32 (by norm_num)
  have f2 := imul_py (-246565939/2500000000) (-78266293/2000000000) hM hI32 (by norm_num)
  have f3 := icmul (-725062473/156250000) (-177437777/39062500) (((32:ℕ)):ℝ) (by positivity) hi32 (by norm_num)
  have hPI : (-2954927939/10000000000) ≤ PIm 32 σ t ∧ PIm 32 σ t ≤ (1603093713/1000000000) := isub (-2954927939/10000000000) (1603093713/1000000000) (isub (-48378998851/10000000000) (-15186530571/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (139/256) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (11/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (208478219/10000000000) (228428647/10000000000) hM hr32 (by norm_num)
  have u2 := imul_px (-2024439567/1000000000) (-4951882883/2500000000) hT hi32 (by norm_num)
  have hY := iadd (-20035917451/10000000000) (-3915820577/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6977567769/10000000000) (-6420028349/10000000000) hT hr32 (by norm_num)
  have v2 := imul_nx (643211941/10000000000) (662752417/10000000000) hM hi32 (by norm_num)
  have hYI := isub (-3820160093/5000000000) (-706324029/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2499389649/10000000000) (-615081787/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-975720406771/5000000000) (-243695212081/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (11991596221/10000000000) (13087921143/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (5606084837/625000000) (97534902417/10000000000) hw hr32 (by norm_num)
  have g2 := imul_px (-379582419/2000000000) (-85110487/500000000) hwi hi32 (by norm_num)
  have hZ := iadd (87799445297/10000000000) (95832692677/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-654146979/10000000000) (-275860593/5000000000) hwi hr32 (by norm_num)
  have g4 := imul_nx (138370357431/5000000000) (70745825109/2500000000) hw hi32 (by norm_num)
  have hZI := isub (-56727489483/2000000000) (-17330777253/625000000) g3 g4 (by norm_num)
  have hPR2 : (3546781559/5000000000) ≤ PRe2 32 σ t ∧ PRe2 32 σ t ≤ (27267623411/10000000000) := PRe2_encl 32 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-8097349/500000000) ≤ PIm2 32 σ t ∧ PIm2 32 σ t ≤ (3825796301/2000000000) := PIm2_encl 32 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3546781559/5000000000)^2 ≤ PRe2 32 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 32 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 32 σ t (139/256) (35/64) (28591/2048) (2555471/16777216) (3546781559/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp32.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (137/256)) (h3 : (28591/2048) ≤ t) (h4 : t ≤ (114391/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28591/2048) ≤ t ∧ t ≤ (114391/8192) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-119/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11577685/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp159 rp160 h1 h2
  have hx2r : (9908885519681384637/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39644899565767181047/4096000000000000000) := imul_nn (9908885519681384637/1024000000000000000) (39644899565767181047/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3558149/1048576) (3560699/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (869/256) (1275/1048576) (by norm_num) hx2
  have hc2r : (-9684855069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1209845269/1250000000) := cos_encl2 _ (869/256) (isub (-9684855069/10000000000) (-1209845269/1250000000) (imul_py (-968181219/1000000000) (-9681805031/10000000000) pt158.1 hd2.1 (by norm_num)) (imul_nx (-3042879/10000000000) (3042879/10000000000) pt158.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-628568437/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2490726993/10000000000) := sin_encl2 _ (869/256) (iadd (-628568437/2500000000) (-2490726993/10000000000) (imul_py (-156406331/625000000) (-500499889/2000000000) pt158.2 hd2.1 (by norm_num)) (imul_nx (-2943113/2500000000) (2943113/2500000000) pt158.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9684855069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1209845269/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-628568437/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2490726993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6701484757/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3339578491/5000000000) := imul_px (-6701484757/10000000000) (-3339578491/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1739764517/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-107425647/625000000) := imul_px (-1739764517/10000000000) (-107425647/625000000) hp2 hs2 (by norm_num)
  have hS2 : (3298515243/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1660421509/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1739764517/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-107425647/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (582459/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp162 rp163 h1 h2
  have hx3r : (15705211972641643099/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125671358313135464609/8192000000000000000) := imul_nn (15705211972641643099/1024000000000000000) (125671358313135464609/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1452565/524288) (1454571/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2839/1024) (1003/524288) (by norm_num) hx3
  have hc3r : (-466665613/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2329872563/2500000000) := cos_encl2 _ (2839/1024) (isub (-466665613/500000000) (-2329872563/2500000000) (imul_py (-932640979/1000000000) (-4663196361/5000000000) pt161.1 hd3.1 (by norm_num)) (imul_px (-690247/1000000000) (690247/1000000000) pt161.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7012127/19531250) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (226618737/625000000) := sin_encl2 _ (2839/1024) (iadd (7012127/19531250) (226618737/625000000) (imul_nn (1804025553/5000000000) (360805771/1000000000) pt161.2 hd3.1 (by norm_num)) (imul_nx (-8921041/5000000000) (8921041/5000000000) pt161.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-466665613/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2329872563/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7012127/19531250) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (226618737/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5206732359/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-207070197/400000000) := imul_px (-5206732359/10000000000) (-207070197/400000000) hp3 hc3 (by norm_num)
  have hi3 : (3190841/16000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1011382093/5000000000) := imul_nn (3190841/16000000) (1011382093/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-477054279/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1855911907/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (63627777/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (151976917/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7989573/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp165 rp166 h1 h2
  have hx4r : (19817771039376064089/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7928979913148357249/409600000000000000) := imul_nn (19817771039376064089/1024000000000000000) (7928979913148357249/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (527863/1048576) (533001/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (259/512) (2569/1048576) (by norm_num) hx4
  have hc4r : (1747137177/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4379727723/5000000000) := cos_encl2 _ (259/512) (isub (1747137177/2000000000) (4379727723/5000000000) (imul_nn (4373778769/5000000000) (8747583793/10000000000) pt164.1 hd4.1 (by norm_num)) (imul_px (-11871653/10000000000) (11871653/10000000000) pt164.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (150754613/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2433512567/5000000000) := sin_encl2 _ (259/512) (iadd (150754613/312500000) (2433512567/5000000000) (imul_nn (4845579103/10000000000) (4845593647/10000000000) pt164.2 hd4.1 (by norm_num)) (imul_px (-21431487/10000000000) (21431487/10000000000) pt164.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1747137177/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4379727723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (150754613/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2433512567/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (520008803/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (104851073/250000000) := imul_nn (520008803/1250000000) (104851073/250000000) hp4 hc4 (by norm_num)
  have hi4 : (2297334643/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (582585083/2500000000) := imul_nn (2297334643/10000000000) (582585083/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (562963327/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2338131013/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2551845751/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1317147083/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3545125/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp168 rp169 h1 h2
  have hx5r : (46015439354376677697/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18410521224135094109/819200000000000000) := imul_nn (46015439354376677697/2048000000000000000) (18410521224135094109/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1897355/524288) (1900149/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7417/2048) (1397/524288) (by norm_num) hx5
  have hc5r : (-8882302441/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8857662629/10000000000) := cos_encl2 _ (7417/2048) (isub (-8882302441/10000000000) (-8857662629/10000000000) (imul_py (-221749957/250000000) (-886996679/1000000000) pt167.1 hd5.1 (by norm_num)) (imul_nx (-12304161/10000000000) (12304161/10000000000) pt167.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4641332233/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-918809289/2000000000) := sin_encl2 _ (7417/2048) (iadd (-4641332233/10000000000) (-918809289/2000000000) (imul_py (-18037881/39062500) (-2308840571/5000000000) pt167.2 hd5.1 (by norm_num)) (imul_nx (-23634697/10000000000) (23634697/10000000000) pt167.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8882302441/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8857662629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4641332233/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-918809289/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-755488519/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-935838259/2500000000) := imul_px (-755488519/2000000000) (-935838259/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-6168293/31250000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1941498387/10000000000) := imul_px (-6168293/31250000) (-1941498387/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1525589287/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1405222023/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (577991991/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (692795779/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6431129/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp171 rp172 h1 h2
  have hx6r : (51228194984672616511/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (40992231488913649499/1638400000000000000) := imul_nn (51228194984672616511/2048000000000000000) (40992231488913649499/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6463279/1048576) (6469841/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6315/1024) (3281/1048576) (by norm_num) hx6
  have hc6r : (9928895569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4968099611/5000000000) := cos_encl2 _ (6315/1024) (isub (9928895569/10000000000) (4968099611/5000000000) (imul_nn (9932523083/10000000000) (2483142927/2500000000) pt170.1 hd6.1 (by norm_num)) (imul_nx (-1813757/5000000000) (1813757/5000000000) pt170.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-47615901/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-564116853/5000000000) := sin_encl2 _ (6315/1024) (iadd (-47615901/400000000) (-564116853/5000000000) (imul_py (-579659227/5000000000) (-1159312777/10000000000) pt170.2 hd6.1 (by norm_num)) (imul_px (-31079071/10000000000) (31079071/10000000000) pt170.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9928895569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4968099611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-47615901/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-564116853/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1902997739/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1917774879/5000000000) := imul_nn (1902997739/5000000000) (1917774879/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-459514633/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-86496073/2000000000) := imul_px (-459514633/10000000000) (-86496073/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2280406191/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (486065547/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (59238679/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (130157707/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (185059/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp174 rp175 h1 h2
  have hx7r : (55635517071613749989/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55648651965172057941/2048000000000000000) := imul_nn (55635517071613749989/2048000000000000000) (55648651965172057941/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2131553/1048576) (2138527/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2085/1024) (3487/1048576) (by norm_num) hx7
  have hc7r : (-564619253/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4457491849/10000000000) := cos_encl2 _ (2085/1024) (isub (-564619253/1250000000) (-4457491849/10000000000) (imul_py (-4487235343/10000000000) (-448721053/1000000000) pt173.1 hd7.1 (by norm_num)) (imul_px (-29718681/10000000000) (29718681/10000000000) pt173.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8921734723/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1790325681/2000000000) := sin_encl2 _ (2085/1024) (iadd (8921734723/10000000000) (1790325681/2000000000) (imul_nn (1117082107/1250000000) (279272071/312500000) pt173.2 hd7.1 (by norm_num)) (imul_nx (-14922133/10000000000) (14922133/10000000000) pt173.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-564619253/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4457491849/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8921734723/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1790325681/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1606525003/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1573369949/10000000000) := imul_px (-1606525003/10000000000) (-1573369949/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1574561411/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3183785971/10000000000) := imul_nn (1574561411/5000000000) (3183785971/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (168470297/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (428478893/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (163380009/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (688820277/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5513475/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp177 rp178 h1 h2
  have hx8r : (59453313118141458491/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (237869397394400042257/8192000000000000000) := imul_nn (59453313118141458491/2048000000000000000) (237869397394400042257/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1021503/262144) (1023425/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (1997/512) (961/262144) (by norm_num) hx8
  have hc8r : (-7281859281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7231363761/10000000000) := cos_encl2 _ (1997/512) (isub (-7281859281/10000000000) (-7231363761/10000000000) (imul_py (-3628317951/5000000000) (-362829357/500000000) pt176.1 hd8.1 (by norm_num)) (imul_nx (-25223379/10000000000) (25223379/10000000000) pt176.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3453549509/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6853848229/10000000000) := sin_encl2 _ (1997/512) (iadd (-3453549509/5000000000) (-6853848229/10000000000) (imul_py (-6880496741/10000000000) (-3440225253/5000000000) pt176.2 hd8.1 (by norm_num)) (imul_nx (-26602277/10000000000) (26602277/10000000000) pt176.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7281859281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7231363761/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3453549509/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6853848229/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2412547837/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-148527113/625000000) := imul_px (-2412547837/10000000000) (-148527113/625000000) hp8 hc8 (by norm_num)
  have hi8 : (-2288386269/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1126185681/5000000000) := imul_px (-2288386269/10000000000) (-1126185681/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1738666649/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-759738011/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (979213911/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1191730023/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2588337/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp180 rp181 h1 h2
  have hx9r : (15705211972648276211/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251342716626169464401/8192000000000000000) := imul_nn (15705211972648276211/512000000000000000) (251342716626169464401/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1452565/262144) (1454571/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (2839/512) (1003/262144) (by norm_num) hx9
  have hc9r : (7370579669/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3711067009/5000000000) := cos_encl2 _ (2839/512) (isub (7370579669/10000000000) (3711067009/5000000000) (imul_nn (7396329773/10000000000) (3698191957/5000000000) pt179.1 hd9.1 (by norm_num)) (imul_nx (-3218763/1250000000) (3218763/1250000000) pt179.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-84479307/125000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-268067843/400000000) := sin_encl2 _ (2839/512) (iadd (-84479307/125000000) (-268067843/400000000) (imul_py (-6730044949/10000000000) (-3364997843/5000000000) pt179.2 hd9.1 (by norm_num)) (imul_px (-28299611/10000000000) (28299611/10000000000) pt179.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7370579669/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3711067009/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-84479307/125000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-268067843/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1137110237/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (577467617/2500000000) := imul_nn (1137110237/5000000000) (577467617/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-1051645017/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-206783389/1000000000) := imul_px (-1051645017/5000000000) (-206783389/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (21422153/400000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (395197223/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1124076123/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-876103867/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4892867/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp183 rp184 h1 h2
  have hx10r : (6583321039376600801/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131697505686391976379/4096000000000000000) := imul_nn (6583321039376600801/204800000000000000) (131697505686391976379/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (382221/524288) (386291/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1501/2048) (2035/524288) (by norm_num) hx10
  have hc10r : (7406281257/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7458273853/10000000000) := cos_encl2 _ (1501/2048) (isub (7406281257/10000000000) (7458273853/10000000000) (imul_nn (7432249561/10000000000) (7432305549/10000000000) pt182.1 hd10.1 (by norm_num)) (imul_px (-1623019/625000000) (1623019/625000000) pt182.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3330727633/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6719201977/10000000000) := sin_encl2 _ (1501/2048) (iadd (3330727633/5000000000) (6719201977/10000000000) (imul_nn (3345151711/5000000000) (6690353821/10000000000) pt182.2 hd10.1 (by norm_num)) (imul_px (-7212039/2500000000) (7212039/2500000000) pt182.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7406281257/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7458273853/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3330727633/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6719201977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1079975043/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2194767429/10000000000) := imul_nn (1079975043/5000000000) (2194767429/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (971365411/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1977278649/10000000000) := imul_nn (971365411/5000000000) (1977278649/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2695503911/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4776259/16000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (818654699/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (550587391/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (581195/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp186 rp187 h1 h2
  have hx11r : (34279111872275717747/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274297638150780493833/8192000000000000000) := imul_nn (34279111872275717747/1024000000000000000) (274297638150780493833/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (539955/262144) (542157/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4227/2048) (1101/262144) (by norm_num) hx11
  have hc11r : (-4771187081/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1174288829/2500000000) := cos_encl2 _ (4227/2048) (isub (-4771187081/10000000000) (-1174288829/2500000000) (imul_py (-4734192077/10000000000) (-59176879/125000000) pt185.1 hd11.1 (by norm_num)) (imul_px (-9248751/2500000000) (9248751/2500000000) pt185.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (549275703/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8828255981/10000000000) := sin_encl2 _ (4227/2048) (iadd (549275703/625000000) (8828255981/10000000000) (imul_nn (8808294769/10000000000) (440418623/500000000) pt185.2 hd11.1 (by norm_num)) (imul_nx (-19883521/10000000000) (19883521/10000000000) pt185.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4771187081/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1174288829/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (549275703/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8828255981/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-333677419/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-650873943/5000000000) := imul_px (-333677419/2500000000) (-650873943/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2435579621/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2469649267/10000000000) := imul_nn (2435579621/10000000000) (2469649267/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (272158847/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1683413989/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (40677929/125000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3570824049/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2219009/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp189 rp190 h1 h2
  have hx12r : (71045966024061918233/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284250956576001259163/8192000000000000000) := imul_nn (71045966024061918233/2048000000000000000) (284250956576001259163/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (429193/131072) (430327/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (6715/2048) (567/131072) (by norm_num) hx12
  have hc12r : (-2477980929/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-618749793/625000000) := cos_encl2 _ (6715/2048) (isub (-2477980929/2500000000) (-618749793/625000000) (imul_py (-4953003273/5000000000) (-4952956929/5000000000) pt188.1 hd12.1 (by norm_num)) (imul_nx (-591717/1000000000) (591717/1000000000) pt188.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1410709633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-264998541/2000000000) := sin_encl2 _ (6715/2048) (iadd (-1410709633/10000000000) (-264998541/2000000000) (imul_py (-1367857569/10000000000) (-1367844769/10000000000) pt188.2 hd12.1 (by norm_num)) (imul_nx (-1339127/312500000) (1339127/312500000) pt188.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2477980929/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-618749793/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1410709633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-264998541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-661885929/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2618811339/10000000000) := imul_px (-661885929/2500000000) (-2618811339/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-94202587/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-21905979/625000000) := imul_px (-94202587/2500000000) (-21905979/625000000) hp12 hs12 (by norm_num)
  have hS12 : (-1286749481/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-18707947/200000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (719355993/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (644065677/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (531491/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp192 rp193 h1 h2
  have hx13r : (73334467079155986009/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29340712194948483013/819200000000000000) := imul_nn (73334467079155986009/2048000000000000000) (29340712194948483013/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1151235/262144) (1153533/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (9003/2048) (1149/262144) (by norm_num) hx13
  have hc13r : (-1576530249/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3069720051/10000000000) := cos_encl2 _ (9003/2048) (isub (-1576530249/5000000000) (-3069720051/10000000000) (imul_py (-3111405219/10000000000) (-311137533/1000000000) pt191.1 hd13.1 (by norm_num)) (imul_nx (-41655279/10000000000) (41655279/10000000000) pt191.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-148707449/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9489910323/10000000000) := sin_encl2 _ (9003/2048) (iadd (-148707449/156250000) (-9489910323/10000000000) (imul_py (-380145567/400000000) (-2375886971/2500000000) pt191.2 hd13.1 (by norm_num)) (imul_nx (-13637561/10000000000) (13637561/10000000000) pt191.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1576530249/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3069720051/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-148707449/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9489910323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-403571231/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-777973451/10000000000) := imul_px (-403571231/5000000000) (-777973451/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2436299011/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2405072177/10000000000) := imul_px (-2436299011/10000000000) (-2405072177/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2093891943/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1713370801/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (441124961/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (50953513/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4086599/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp195 rp196 h1 h2
  have hx14r : (943166101387537789/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37735550874015155429/1024000000000000000) := imul_nn (943166101387537789/25600000000000000) (37735550874015155429/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5689703/1048576) (5699225/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5561/1024) (4761/1048576) (by norm_num) hx14
  have hc14r : (51145423/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (413440987/625000000) := cos_encl2 _ (5561/1024) (isub (51145423/78125000) (413440987/625000000) (imul_nn (131616021/200000000) (3290434443/5000000000) pt194.1 hd14.1 (by norm_num)) (imul_nx (-17093453/5000000000) (17093453/5000000000) pt194.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7559300009/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-749946227/1000000000) := sin_encl2 _ (5561/1024) (iadd (-7559300009/10000000000) (-749946227/1000000000) (imul_py (-3764709973/5000000000) (-7529342333/10000000000) pt194.2 hd14.1 (by norm_num)) (imul_px (-29880063/10000000000) (29880063/10000000000) pt194.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (51145423/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (413440987/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7559300009/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-749946227/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1594626117/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1627995647/10000000000) := imul_nn (1594626117/10000000000) (1627995647/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1860378491/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-456680283/2500000000) := imul_px (-1860378491/10000000000) (-456680283/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-249632913/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-42687577/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-141925353/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-252866231/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3938465/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp198 rp199 h1 h2
  have hx15r : (77425863299686439161/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1210064728728067069/32000000000000000) := imul_nn (77425863299686439161/2048000000000000000) (1210064728728067069/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (55711/524288) (60513/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (227/2048) (2401/524288) (by norm_num) hx15
  have hc15r : (9933465717/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4971850541/5000000000) := cos_encl2 _ (227/2048) (isub (9933465717/10000000000) (4971850541/5000000000) (imul_nn (993853129/1000000000) (9938635509/10000000000) pt197.1 hd15.1 (by norm_num)) (imul_px (-5065573/10000000000) (5065573/10000000000) pt197.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (530302139/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1151644719/10000000000) := sin_encl2 _ (227/2048) (iadd (530302139/5000000000) (1151644719/10000000000) (imul_nn (553059349/5000000000) (1106130299/10000000000) pt197.2 hd15.1 (by norm_num)) (imul_px (-2275721/500000000) (2275721/500000000) pt197.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9933465717/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4971850541/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (530302139/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1151644719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (291486137/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2359119081/10000000000) := imul_nn (291486137/1250000000) (2359119081/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (24897771/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (27322493/1000000000) := imul_nn (24897771/1000000000) (27322493/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (183262327/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2273743927/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-58513791/500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-369119997/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (475595/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp201 rp202 h1 h2
  have hx16r : (39635542078765365811/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79289799131458292079/2048000000000000000) := imul_nn (39635542078765365811/1024000000000000000) (79289799131458292079/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (528203/524288) (533173/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2073/2048) (2485/524288) (by norm_num) hx16
  have hc16r : (5259651551/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5340097781/10000000000) := cos_encl2 _ (2073/2048) (isub (5259651551/10000000000) (5340097781/10000000000) (imul_nn (5299844899/10000000000) (5299904433/10000000000) pt200.1 hd16.1 (by norm_num)) (imul_px (-10048337/2500000000) (10048337/2500000000) pt200.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8454820607/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2126289107/2500000000) := sin_encl2 _ (2073/2048) (iadd (8454820607/10000000000) (2126289107/2500000000) (imul_nn (847994089/1000000000) (1696007229/2000000000) pt200.2 hd16.1 (by norm_num)) (imul_px (-25120283/10000000000) (25120283/10000000000) pt200.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5259651551/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5340097781/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8454820607/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2126289107/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (47711639/400000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (612111769/5000000000) := imul_nn (47711639/400000000) (612111769/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (383479157/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1949816861/10000000000) := imul_nn (383479157/2000000000) (1949816861/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (605082849/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (699593493/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (149423993/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1211576867/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3683301/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp204 rp205 h1 h2
  have hx17r : (20251100679971099029/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324094107640036984401/8192000000000000000) := imul_nn (20251100679971099029/512000000000000000) (324094107640036984401/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1943673/1048576) (1953671/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1903/1024) (4999/1048576) (by norm_num) hx17
  have hc17r : (-1441126237/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-139539407/500000000) := cos_encl2 _ (1903/1024) (isub (-1441126237/5000000000) (-139539407/500000000) (imul_py (-113461457/400000000) (-2836504189/10000000000) pt203.1 hd17.1 (by norm_num)) (imul_px (-45716049/10000000000) (45716049/10000000000) pt203.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1196954511/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9602790973/10000000000) := sin_encl2 _ (1903/1024) (iadd (1196954511/1250000000) (9602790973/10000000000) (imul_nn (9589159043/10000000000) (4794634009/5000000000) pt203.2 hd17.1 (by norm_num)) (imul_nx (-2704591/2000000000) (2704591/2000000000) pt203.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1441126237/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-139539407/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1196954511/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9602790973/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-159954449/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2393339/39062500) := imul_px (-159954449/2500000000) (-2393339/39062500) hp17 hc17 (by norm_num)
  have hi17 : (2102252839/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2131678821/10000000000) := imul_nn (2102252839/10000000000) (2131678821/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2385596449/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2885272681/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (712343201/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (417906961/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3572339/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp207 rp208 h1 h2
  have hx18r : (10329827366247793673/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16531625787880129523/409600000000000000) := imul_nn (10329827366247793673/256000000000000000) (16531625787880129523/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (347573/131072) (348875/131072) hx18r (by norm_num)
  have hd18 := dtrig _ (5441/2048) (651/131072) (by norm_num) hx18
  have hc18r : (-1774115453/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8824170259/10000000000) := cos_encl2 _ (5441/2048) (isub (-1774115453/2000000000) (-8824170259/10000000000) (imul_py (-4423714163/5000000000) (-4423659599/5000000000) pt206.1 hd18.1 (by norm_num)) (imul_px (-23148939/10000000000) (23148939/10000000000) pt206.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (923358977/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2352369027/5000000000) := sin_encl2 _ (5441/2048) (iadd (923358977/2000000000) (2352369027/5000000000) (imul_nn (186429509/400000000) (2330397607/5000000000) pt206.2 hd18.1 (by norm_num)) (imul_nx (-1098571/250000000) (1098571/250000000) pt206.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1774115453/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8824170259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (923358977/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2352369027/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-238780393/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1878912899/10000000000) := imul_px (-238780393/1250000000) (-1878912899/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (983044887/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1013146421/10000000000) := imul_nn (983044887/10000000000) (1013146421/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (95070661/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (503179891/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3832417691/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4356402109/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (433807/2097152) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (219413/1048576) := rpow_mid 19 (by norm_num) rp210 rp211 h1 h2
  have hx19r : (84184454853320781909/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42102164908241341547/1024000000000000000) := imul_nn (84184454853320781909/2048000000000000000) (42102164908241341547/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (893013/262144) (895659/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6987/2048) (1323/262144) (by norm_num) hx19
  have hc19r : (-4825548003/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-300751483/312500000) := cos_encl2 _ (6987/2048) (isub (-4825548003/5000000000) (-300751483/312500000) (imul_py (-9637633101/10000000000) (-9637510361/10000000000) pt209.1 hd19.1 (by norm_num)) (imul_nx (-2692581/2000000000) (2692581/2000000000) pt209.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-27162281/100000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1309457427/5000000000) := sin_encl2 _ (6987/2048) (iadd (-27162281/100000000) (-1309457427/5000000000) (imul_py (-166724279/625000000) (-266755449/1000000000) pt209.2 hd19.1 (by norm_num)) (imul_nx (-12159909/2500000000) (12159909/2500000000) pt209.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4825548003/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-300751483/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-27162281/100000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1309457427/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-126217361/625000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-398157039/2000000000) := imul_px (-126217361/625000000) (-398157039/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-142091693/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-54173641/1000000000) := imul_px (-142091693/2500000000) (-54173641/1000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1544124471/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-984425413/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3264050919/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3814665699/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (422061/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3416237/16777216) := rpow_mid 20 (by norm_num) rp213 rp214 h1 h2
  have hx20r : (85650981433155223959/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (342684810504217078817/8192000000000000000) := imul_nn (85650981433155223959/2048000000000000000) (342684810504217078817/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4322591/1048576) (4333281/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8453/2048) (5345/1048576) (by norm_num) hx20
  have hc20r : (-5564055761/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5478985973/10000000000) := cos_encl2 _ (8453/2048) (isub (-5564055761/10000000000) (-5478985973/10000000000) (imul_py (-1104311347/2000000000) (-5521484999/10000000000) pt212.1 hd20.1 (by norm_num)) (imul_nx (-21249513/5000000000) (21249513/5000000000) pt212.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8365555867/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16618313/20000000) := sin_encl2 _ (8453/2048) (iadd (-8365555867/10000000000) (-16618313/20000000) (imul_py (-8337410343/10000000000) (-1042162753/1250000000) pt212.2 hd20.1 (by norm_num)) (imul_nx (-7036381/2500000000) (7036381/2500000000) pt212.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5564055761/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5478985973/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8365555867/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-16618313/20000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-45318921/400000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-551334929/5000000000) := imul_px (-45318921/400000000) (-551334929/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-851712271/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-836127019/5000000000) := imul_px (-851712271/5000000000) (-836127019/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-334637187/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2087095271/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1560626377/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2142411661/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (822367/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3328827/16777216) := rpow_mid 21 (by norm_num) rp216 rp217 h1 h2
  have hx21r : (87045941016923454271/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2176662288585766807/51200000000000000) := imul_nn (87045941016923454271/2048000000000000000) (2176662288585766807/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1259171/262144) (1261917/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (1231/256) (1373/262144) (by norm_num) hx21
  have hc21r : (227104397/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1012697969/10000000000) := cos_encl2 _ (1231/256) (isub (227104397/2500000000) (1012697969/10000000000) (imul_nn (96055119/1000000000) (960564367/10000000000) pt215.1 hd21.1 (by norm_num)) (imul_nx (-26066801/5000000000) (26066801/5000000000) pt215.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4979394963/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2487147833/2500000000) := sin_encl2 _ (1231/256) (iadd (-4979394963/5000000000) (-2487147833/2500000000) (imul_py (-9953758893/10000000000) (-1990724473/2000000000) pt215.2 hd21.1 (by norm_num)) (imul_px (-5031033/10000000000) (5031033/10000000000) pt215.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (227104397/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1012697969/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4979394963/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2487147833/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (17811123/1000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (200933/10000000) := imul_nn (17811123/1000000000) (200933/10000000) hp21 hc21 (by norm_num)
  have hi21 : (-246994859/1250000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1950596143/10000000000) := imul_px (-246994859/1250000000) (-1950596143/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1249493133/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1886162271/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-83066499/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (95907759/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1604293/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3247567/16777216) := rpow_mid 22 (by norm_num) rp219 rp220 h1 h2
  have hx22r : (88375994783940651443/2048000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353587437282213734283/8192000000000000000) := imul_nn (88375994783940651443/2048000000000000000) (353587437282213734283/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5718121/1048576) (5729175/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11179/2048) (5527/1048576) (by norm_num) hx22
  have hc22r : (3374525661/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6826558793/10000000000) := cos_encl2 _ (11179/2048) (isub (3374525661/5000000000) (6826558793/10000000000) (imul_nn (678775791/1000000000) (1357570441/2000000000) pt218.1 hd22.1 (by norm_num)) (imul_nx (-9676647/2500000000) (9676647/2500000000) pt218.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-461196693/625000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1826872027/2500000000) := sin_encl2 _ (11179/2048) (iadd (-461196693/625000000) (-1826872027/2500000000) (imul_py (-1835842151/2500000000) (-229477081/312500000) pt218.2 hd22.1 (by norm_num)) (imul_px (-8944621/2500000000) (8944621/2500000000) pt218.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3374525661/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6826558793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-461196693/625000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1826872027/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (5041927/39062500) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (264283503/2000000000) := imul_nn (5041927/39062500) (264283503/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-714191037/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-279506493/2000000000) := imul_px (-714191037/5000000000) (-279506493/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-604126477/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-141186189/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1843714569/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1205716947/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3133159/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3171775/16777216) := rpow_mid 23 (by norm_num) rp222 rp223 h1 h2
  have hx23r : (44823457563801668873/1024000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (358672318854454006377/8192000000000000000) := imul_nn (44823457563801668873/1024000000000000000) (358672318854454006377/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (99513/16384) (99687/16384) hx23r (by norm_num)
  have hd23 := dtrig _ (6225/1024) (87/16384) (by norm_num) hx23
  have hc23r : (391262839/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2450808207/2500000000) := cos_encl2 _ (6225/1024) (isub (391262839/400000000) (2450808207/2500000000) (imul_nn (1224041609/1250000000) (9792470931/10000000000) pt221.1 hd23.1 (by norm_num)) (imul_nx (-10761897/10000000000) (10761897/10000000000) pt221.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2078698643/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-987336439/5000000000) := sin_encl2 _ (6225/1024) (iadd (-2078698643/10000000000) (-987336439/5000000000) (imul_py (-126668753/625000000) (-2026671473/10000000000) pt221.2 hd23.1 (by norm_num)) (imul_px (-10399719/2000000000) (10399719/2000000000) pt221.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (391262839/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2450808207/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2078698643/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-987336439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (182671649/1000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (463331473/2500000000) := imul_nn (182671649/1000000000) (463331473/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-196491611/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-368771797/10000000000) := imul_px (-196491611/5000000000) (-368771797/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (38653971/625000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (80536321/625000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2236697791/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-196811093/1250000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (765651/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1550433/8388608) := rpow_mid 24 (by norm_num) rp225 rp226 h1 h2
  have hx24r : (90863737063451105591/2048000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (363540755707434499613/8192000000000000000) := imul_nn (90863737063451105591/2048000000000000000) (363540755707434499613/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (403447/1048576) (414729/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (799/2048) (5641/1048576) (by norm_num) hx24
  have hc24r : (461398859/500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1853806087/2000000000) := cos_encl2 _ (799/2048) (isub (461398859/500000000) (1853806087/2000000000) (imul_nn (9248436891/10000000000) (2312142681/2500000000) pt224.1 hd24.1 (by norm_num)) (imul_px (-20459711/10000000000) (20459711/10000000000) pt224.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (3753339283/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1926451481/5000000000) := sin_encl2 _ (799/2048) (iadd (3753339283/10000000000) (1926451481/5000000000) (imul_nn (760618721/2000000000) (23769679/62500000) pt224.2 hd24.1 (by norm_num)) (imul_px (-24877161/5000000000) (24877161/5000000000) pt224.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (461398859/500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1853806087/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (3753339283/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1926451481/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (842262501/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (428289493/2500000000) := imul_nn (842262501/5000000000) (428289493/2500000000) hp24 hc24 (by norm_num)
  have hi24 : (171288727/2500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (712116707/10000000000) := imul_nn (171288727/2500000000) (712116707/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (1151494269/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (750434777/2500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1551542883/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-862372037/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-1407065207/10000000000) (-267632457/2500000000) hM hS24 (by norm_num)
  have e2 := imul_px (-21665349357/10000000000) (-1203910103/1000000000) hT hI24 (by norm_num)
  have e3 := icmul (2526787503/625000000) (1284868479/312500000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (4339046371/2500000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (2800616047/1000000000) := iadd (4339046371/2500000000) (2800616047/1000000000) (iadd (-5768103641/2500000000) (-6554815429/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4018844317/1250000000) (41915519813/10000000000) hT hS24 (by norm_num)
  have f2 := imul_nx (400868251/10000000000) (727285727/10000000000) hM hI24 (by norm_num)
  have f3 := icmul (513866181/312500000) (2136350121/1250000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (14332667841/10000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (2507093377/1000000000) := isub (14332667841/10000000000) (2507093377/1000000000) (isub (31423468809/10000000000) (20757325781/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (137/256) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-2007607/25000000) (-391520459/5000000000) hM hr24 (by norm_num)
  have u2 := imul_nn (95650703/100000000) (9943816191/10000000000) hT hi24 (by norm_num)
  have hY := iadd (3504811/4000000) (9160775273/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5879181437/2500000000) (23922101267/10000000000) hT hr24 (by norm_num)
  have v2 := imul_py (-333804707/10000000000) (-39811247/1250000000) hM hi24 (by norm_num)
  have hYI := isub (5958803931/2500000000) (12127952987/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1254272461/5000000000) (-2469482421/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-19523703219/100000000) (-1951410906313/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8725280761/10000000000) (4909129143/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-167235939063/5000000000) (-65744009217/2000000000) hw hr24 (by norm_num)
  have g2 := imul_nn (597816893/10000000000) (43698411/625000000) hwi hi24 (by norm_num)
  have hZ := iadd (-333874061233/10000000000) (-328020871509/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1469795359/10000000000) (841011373/5000000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-2172368007/156250000) (-66850937999/5000000000) hw hi24 (by norm_num)
  have hZI := isub (135171671357/10000000000) (70356787597/5000000000) g3 g4 (by norm_num)
  have hPR2 : (726032057/625000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (22486185361/10000000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (534812187/2000000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (13641914711/10000000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (726032057/625000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (534812187/2000000000)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 24 σ t (17/32) (137/256) (114391/8192) (1550433/8388608) (726032057/625000000) (534812187/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (137/256)) (h3 : (114391/8192) ≤ t) (h4 : t ≤ (57209/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114391/8192) ≤ t ∧ t ≤ (57209/4096) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-119/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11577685/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp159 rp160 h1 h2
  have hx2r : (39644899565663085237/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19827128526352376153/2048000000000000000) := imul_nn (39644899565663085237/4096000000000000000) (19827128526352376153/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (445087/131072) (445409/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6957/2048) (161/131072) (by norm_num) hx2
  have hc2r : (-1209847081/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9672563489/10000000000) := cos_encl2 _ (6957/2048) (isub (-1209847081/1250000000) (-9672563489/10000000000) (imul_py (-9675673719/10000000000) (-4837833209/5000000000) pt51.1 hd2.1 (by norm_num)) (imul_nx (-3102929/10000000000) (3102929/10000000000) pt51.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-634503999/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2514244199/10000000000) := sin_encl2 _ (6957/2048) (iadd (-634503999/2500000000) (-2514244199/10000000000) (imul_py (-2526131051/10000000000) (-315766143/1250000000) pt51.2 hd2.1 (by norm_num)) (imul_nx (-2376989/2000000000) (2376989/2000000000) pt51.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1209847081/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9672563489/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-634503999/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2514244199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6697278763/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1334975877/2000000000) := imul_px (-6697278763/10000000000) (-1334975877/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-878096543/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-347007839/2000000000) := imul_px (-878096543/5000000000) (-347007839/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3302721237/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (665024123/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-878096543/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-347007839/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (582459/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp162 rp163 h1 h2
  have hx3r : (62835679156463579299/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62850510422464763791/4096000000000000000) := imul_nn (62835679156463579299/4096000000000000000) (62850510422464763791/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2909137/1048576) (2913327/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2843/1024) (2095/1048576) (by norm_num) hx3
  have hc3r : (-9347568443/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9333278063/10000000000) := cos_encl2 _ (2843/1024) (isub (-9347568443/10000000000) (-9333278063/10000000000) (imul_py (-373617303/400000000) (-9340413931/10000000000) pt227.1 hd3.1 (by norm_num)) (imul_px (-1783967/2500000000) (1783967/2500000000) pt227.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3552930161/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3590260683/10000000000) := sin_encl2 _ (2843/1024) (iadd (3552930161/10000000000) (3590260683/10000000000) (imul_nn (3571591857/10000000000) (3571598987/10000000000) pt227.2 hd3.1 (by norm_num)) (imul_nx (-291589/156250000) (291589/156250000) pt227.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9347568443/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9333278063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3552930161/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3590260683/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5214685391/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2592206863/5000000000) := imul_px (-5214685391/10000000000) (-2592206863/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (246696013/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2002882359/10000000000) := imul_nn (246696013/1250000000) (2002882359/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-955982077/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1859293111/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (108687509/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (66960791/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7989573/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp165 rp166 h1 h2
  have hx4r : (79289799131379362289/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3965425705267935151/204800000000000000) := imul_nn (79289799131379362289/4096000000000000000) (3965425705267935151/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (266497/524288) (269055/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (523/1024) (1279/524288) (by norm_num) hx4
  have hc4r : (4355934323/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (218393609/250000000) := cos_encl2 _ (523/1024) (isub (4355934323/5000000000) (218393609/250000000) (imul_nn (8723793523/10000000000) (8723819483/10000000000) pt228.1 hd4.1 (by norm_num)) (imul_px (-11924877/10000000000) (11924877/10000000000) pt228.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4866952229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2454765137/5000000000) := sin_encl2 _ (523/1024) (iadd (4866952229/10000000000) (2454765137/5000000000) (imul_nn (2444116989/5000000000) (195529941/400000000) pt228.2 hd4.1 (by norm_num)) (imul_px (-21281749/10000000000) (21281749/10000000000) pt228.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4355934323/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (218393609/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4866952229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2454765137/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2074364141/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (418269001/1000000000) := imul_nn (2074364141/5000000000) (418269001/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (231771887/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2350691869/10000000000) := imul_nn (231771887/1000000000) (2350691869/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (69898879/312500000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2323396899/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (19805421/78125000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2618535033/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3545125/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp168 rp169 h1 h2
  have hx5r : (184105212241142406297/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9207433353249334291/409600000000000000) := imul_nn (184105212241142406297/8192000000000000000) (9207433353249334291/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3800273/1048576) (3805999/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1857/512) (2863/1048576) (by norm_num) hx5
  have hc5r : (-8857806287/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-220807437/250000000) := cos_encl2 _ (1857/512) (isub (-8857806287/10000000000) (-220807437/250000000) (imul_py (-8845068369/10000000000) (-4422517699/5000000000) pt229.1 hd5.1 (by norm_num)) (imul_nx (-6368959/5000000000) (6368959/5000000000) pt229.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2344711299/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-928220919/2000000000) := sin_encl2 _ (1857/512) (iadd (-2344711299/5000000000) (-928220919/2000000000) (imul_py (-1166318073/2500000000) (-4665254901/10000000000) pt229.2 hd5.1 (by norm_num)) (imul_nx (-12075153/5000000000) (12075153/5000000000) pt229.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8857806287/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-220807437/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2344711299/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-928220919/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1883512467/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-233289589/625000000) := imul_px (-1883512467/5000000000) (-233289589/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-997152753/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-980692859/5000000000) := imul_px (-997152753/5000000000) (-980692859/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-765130403/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-56369461/400000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (270394191/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (131429863/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6431129/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp171 rp172 h1 h2
  have hx6r : (204961157444359598311/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20500953495023742901/819200000000000000) := imul_nn (204961157444359598311/8192000000000000000) (20500953495023742901/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6469375/1048576) (6476033/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6321/1024) (3329/1048576) (by norm_num) hx6
  have hc6r : (9935648203/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (49713449/50000000) := cos_encl2 _ (6321/1024) (isub (9935648203/10000000000) (49713449/50000000) (imul_nn (2484785989/2500000000) (9939194047/10000000000) pt230.1 hd6.1 (by norm_num)) (imul_nx (-3495753/10000000000) (3495753/10000000000) pt230.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-283163749/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1069539899/10000000000) := sin_encl2 _ (6321/1024) (iadd (-283163749/2500000000) (-1069539899/10000000000) (imul_py (-1101100223/10000000000) (-68818417/625000000) pt230.2 hd6.1 (by norm_num)) (imul_px (-31554773/10000000000) (31554773/10000000000) pt230.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9935648203/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (49713449/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-283163749/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1069539899/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (952145983/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3838055237/10000000000) := imul_nn (952145983/2500000000) (3838055237/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-43722499/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-25623847/625000000) := imul_px (-43722499/1000000000) (-25623847/625000000) hp6 hs6 (by norm_num)
  have hS6 : (1139161563/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (303602339/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (809089/78125000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (247167763/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (185059/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp174 rp175 h1 h2
  have hx7r : (222594607860479468189/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27830893429339093659/1024000000000000000) := imul_nn (222594607860479468189/8192000000000000000) (27830893429339093659/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (534535/262144) (536313/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4183/2048) (889/262144) (by norm_num) hx7
  have hc7r : (-4574081243/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4513636027/10000000000) := cos_encl2 _ (4183/2048) (isub (-4574081243/10000000000) (-4513636027/10000000000) (imul_py (-45438717/100000000) (-454384557/1000000000) pt231.1 hd7.1 (by norm_num)) (imul_px (-30209543/10000000000) (30209543/10000000000) pt231.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (889258229/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115431559/1250000000) := sin_encl2 _ (4183/2048) (iadd (889258229/1000000000) (1115431559/1250000000) (imul_nn (1113498971/1250000000) (4454021497/5000000000) pt231.2 hd7.1 (by norm_num)) (imul_nx (-7704739/5000000000) (7704739/5000000000) pt231.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4574081243/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4513636027/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (889258229/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1115431559/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-406710797/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-796593637/5000000000) := imul_px (-406710797/2500000000) (-796593637/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (784708207/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1586882381/5000000000) := imul_nn (784708207/2500000000) (1586882381/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (325739969/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (417815719/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (162119811/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (136837301/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5513475/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp177 rp178 h1 h2
  have hx8r : (237869397394191164291/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118962771158012710943/4096000000000000000) := imul_nn (237869397394191164291/8192000000000000000) (118962771158012710943/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2046845/524288) (2050691/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8003/2048) (1923/524288) (by norm_num) hx8
  have hc8r : (-3615739109/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7180568213/10000000000) := cos_encl2 _ (8003/2048) (isub (-3615739109/5000000000) (-7180568213/10000000000) (imul_py (-1801511863/2500000000) (-7205998979/10000000000) pt232.1 hd8.1 (by norm_num)) (imul_nx (-12715383/5000000000) (12715383/5000000000) pt232.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3479945737/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6906983699/10000000000) := sin_encl2 _ (8003/2048) (iadd (-3479945737/5000000000) (-6906983699/10000000000) (imul_py (-3466730453/5000000000) (-6933414267/10000000000) pt232.2 hd8.1 (by norm_num)) (imul_nx (-3303821/1250000000) (3303821/1250000000) pt232.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3615739109/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7180568213/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3479945737/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6906983699/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2395856121/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-589935233/2500000000) := imul_px (-2395856121/10000000000) (-589935233/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1152938451/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-567458301/2500000000) := imul_px (-1152938451/5000000000) (-567458301/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-1744376183/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-762054747/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (468259659/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1151099321/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2588337/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp180 rp181 h1 h2
  have hx9r : (62835679156490118011/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125701020844878783199/4096000000000000000) := imul_nn (62835679156490118011/2048000000000000000) (125701020844878783199/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2909013/524288) (2912939/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11371/2048) (1963/524288) (by norm_num) hx9
  have hc9r : (7420430591/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3735236019/5000000000) := cos_encl2 _ (11371/2048) (isub (7420430591/10000000000) (3735236019/5000000000) (imul_nn (372271261/500000000) (7445477409/10000000000) pt233.1 hd9.1 (by norm_num)) (imul_nx (-24994629/10000000000) (24994629/10000000000) pt233.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6703568987/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-415485537/625000000) := sin_encl2 _ (11371/2048) (iadd (-6703568987/10000000000) (-415485537/625000000) (imul_py (-3337846093/5000000000) (-6675645393/10000000000) pt233.2 hd9.1 (by norm_num)) (imul_px (-27876801/10000000000) (27876801/10000000000) pt233.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7420430591/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3735236019/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6703568987/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-415485537/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1144801083/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2324913927/10000000000) := imul_nn (1144801083/5000000000) (2324913927/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2086243121/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2051194359/10000000000) := imul_px (-2086243121/10000000000) (-2051194359/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (545225983/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (800804433/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1149723803/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-450047519/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4892867/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp183 rp184 h1 h2
  have hx10r : (26339501137257484601/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65864295292573704021/2048000000000000000) := imul_nn (26339501137257484601/819200000000000000) (65864295292573704021/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (772571/1048576) (780837/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1517/2048) (4133/1048576) (by norm_num) hx10
  have hc10r : (7353155221/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1851602301/2500000000) := cos_encl2 _ (1517/2048) (isub (7353155221/10000000000) (1851602301/2500000000) (imul_nn (7379753549/10000000000) (1844952719/2500000000) pt234.1 hd10.1 (by norm_num)) (imul_px (-3324791/1250000000) (3324791/1250000000) pt234.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3359536867/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1355460347/2000000000) := sin_encl2 _ (1517/2048) (iadd (3359536867/5000000000) (1355460347/2000000000) (imul_nn (1687040381/2500000000) (1349642789/2000000000) pt234.2 hd10.1 (by norm_num)) (imul_px (-2908779/1000000000) (2908779/1000000000) pt234.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7353155221/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1851602301/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3359536867/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1355460347/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2144456537/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2179505071/10000000000) := imul_nn (2144456537/10000000000) (2179505071/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (979767267/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (199437583/1000000000) := imul_nn (979767267/5000000000) (199437583/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (67242063/250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5820917/19531250) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (809810731/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (136785099/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (581195/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp186 rp187 h1 h2
  have hx11r : (137148819075285636347/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137181190661573036967/4096000000000000000) := imul_nn (137148819075285636347/4096000000000000000) (137181190661573036967/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2168107/1048576) (2176725/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4243/2048) (4309/1048576) (by norm_num) hx11
  have hc11r : (-4838906193/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1191694469/2500000000) := cos_encl2 _ (4243/2048) (isub (-4838906193/10000000000) (-1191694469/2500000000) (imul_py (-600357789/1250000000) (-4802821757/10000000000) pt235.1 hd11.1 (by norm_num)) (imul_px (-36043881/10000000000) (36043881/10000000000) pt235.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8751307291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (175817099/200000000) := sin_encl2 _ (4243/2048) (iadd (8751307291/10000000000) (175817099/200000000) (imul_nn (877104409/1000000000) (8771118151/10000000000) pt235.2 hd11.1 (by norm_num)) (imul_nx (-19736799/10000000000) (19736799/10000000000) pt235.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4838906193/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1191694469/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8751307291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (175817099/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1353653673/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-33026069/250000000) := imul_px (-1353653673/10000000000) (-33026069/250000000) hp11 hc11 (by norm_num)
  have hi11 : (1212648401/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2459186563/10000000000) := imul_nn (1212648401/5000000000) (2459186563/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1336028847/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (207408343/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3235107533/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (710693471/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2219009/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp189 rp190 h1 h2
  have hx12r : (284250956575791923633/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142159024527772779637/4096000000000000000) := imul_nn (284250956575791923633/8192000000000000000) (142159024527772779637/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3441813/1048576) (3450731/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6731/2048) (4459/1048576) (by norm_num) hx12
  have hc12r : (-9901163603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9888782851/10000000000) := cos_encl2 _ (6731/2048) (isub (-9901163603/10000000000) (-9888782851/10000000000) (imul_py (-9895017961/10000000000) (-9894928493/10000000000) pt236.1 hd12.1 (by norm_num)) (imul_nx (-3072821/5000000000) (3072821/5000000000) pt236.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1487283623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1403114737/10000000000) := sin_encl2 _ (6731/2048) (iadd (-1487283623/10000000000) (-1403114737/10000000000) (imul_py (-722602857/5000000000) (-722596323/5000000000) pt236.2 hd12.1 (by norm_num)) (imul_nx (-42077909/10000000000) (42077909/10000000000) pt236.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9901163603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9888782851/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1487283623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1403114737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-528933923/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1307922491/5000000000) := imul_px (-528933923/2000000000) (-1307922491/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-397263793/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-371161011/10000000000) := imul_px (-397263793/10000000000) (-371161011/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2555939/19531250) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-478289119/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (141892187/500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (397788293/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (531491/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp192 rp193 h1 h2
  have hx13r : (293407121949275380209/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14673818779106815787/409600000000000000) := imul_nn (293407121949275380209/8192000000000000000) (14673818779106815787/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4614121/1048576) (4623383/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9021/2048) (4631/1048576) (by norm_num) hx13
  have hc13r : (-3069849691/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2985636863/10000000000) := cos_encl2 _ (9021/2048) (isub (-3069849691/10000000000) (-2985636863/10000000000) (imul_py (-1513879021/5000000000) (-23654129/78125000) pt237.1 hd13.1 (by norm_num)) (imul_nx (-42091649/10000000000) (42091649/10000000000) pt237.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2385997521/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4758576577/5000000000) := sin_encl2 _ (9021/2048) (iadd (-2385997521/2500000000) (-4758576577/5000000000) (imul_py (-4765309047/5000000000) (-1191315643/1250000000) pt237.2 hd13.1 (by norm_num)) (imul_nx (-1337199/1000000000) (1337199/1000000000) pt237.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3069849691/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2985636863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2385997521/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4758576577/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-392920789/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-756663857/10000000000) := imul_px (-392920789/5000000000) (-756663857/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2443137281/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-482395291/2000000000) := imul_px (-2443137281/10000000000) (-482395291/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1047241173/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-342648419/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (394706459/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (770329889/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4086599/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp195 rp196 h1 h2
  have hx14r : (3773555087398895989/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18872228846251304971/512000000000000000) := imul_nn (3773555087398895989/102400000000000000) (18872228846251304971/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5699015/1048576) (5708345/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2785/512) (4665/1048576) (by norm_num) hx14
  have hc14r : (3306742833/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3340014677/5000000000) := cos_encl2 _ (2785/512) (isub (3306742833/5000000000) (3340014677/5000000000) (imul_nn (332336231/500000000) (1038561/1562500) pt238.1 hd14.1 (by norm_num)) (imul_nx (-16619477/5000000000) (16619477/5000000000) pt238.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3750430527/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3720822713/5000000000) := sin_encl2 _ (2785/512) (iadd (-3750430527/5000000000) (-3720822713/5000000000) (imul_py (-747129021/1000000000) (-747121627/1000000000) pt238.2 hd14.1 (by norm_num)) (imul_px (-7392711/2500000000) (7392711/2500000000) pt238.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3306742833/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3340014677/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3750430527/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3720822713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1610914701/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (82199297/500000000) := imul_nn (1610914701/10000000000) (82199297/500000000) hp14 hc14 (by norm_num)
  have hi14 : (-369199279/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1812638089/10000000000) := imul_px (-369199279/2000000000) (-1812638089/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-96713529/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-13851231/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-90705621/625000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-5211541/50000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3938465/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp198 rp199 h1 h2
  have hx15r : (309776570554175490961/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605175171698857331/16000000000000000) := imul_nn (309776570554175490961/8192000000000000000) (605175171698857331/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (30253/262144) (32723/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (123/1024) (1235/262144) (by norm_num) hx15
  have hc15r : (9922190521/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2483397827/2500000000) := cos_encl2 _ (123/1024) (isub (9922190521/10000000000) (2483397827/2500000000) (imul_nn (4963917913/5000000000) (9927946003/10000000000) pt239.1 hd15.1 (by norm_num)) (imul_px (-1129061/2000000000) (1129061/2000000000) pt239.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1799219/15625000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1245057567/10000000000) := sin_encl2 _ (123/1024) (iadd (1799219/15625000) (1245057567/10000000000) (imul_nn (599136107/5000000000) (1198285513/10000000000) pt239.2 hd15.1 (by norm_num)) (imul_px (-23386027/5000000000) (23386027/5000000000) pt239.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9922190521/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2483397827/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1799219/15625000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1245057567/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1164621117/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2356720561/10000000000) := imul_nn (1164621117/5000000000) (2356720561/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (33789449/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (295386903/10000000000) := imul_nn (33789449/1250000000) (295386903/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1845674589/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1143732203/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-147621793/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-746921297/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (475595/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp201 rp202 h1 h2
  have hx16r : (158579598262811687611/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39654257052666708321/1024000000000000000) := imul_nn (158579598262811687611/4096000000000000000) (39654257052666708321/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (8325/8192) (8403/8192) hx16r (by norm_num)
  have hd16 := dtrig _ (2091/2048) (39/8192) (by norm_num) hx16
  have hc16r : (5184518443/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1316440147/2500000000) := cos_encl2 _ (2091/2048) (isub (5184518443/10000000000) (1316440147/2500000000) (imul_nn (1306277477/2500000000) (5225169123/10000000000) pt240.1 hd16.1 (by norm_num)) (imul_px (-8118293/2000000000) (8118293/2000000000) pt240.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8501316899/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8551164891/10000000000) := sin_encl2 _ (2091/2048) (iadd (8501316899/10000000000) (8551164891/10000000000) (imul_nn (8526192583/10000000000) (8526289207/10000000000) pt240.2 hd16.1 (by norm_num)) (imul_px (-6218921/2500000000) (6218921/2500000000) pt240.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5184518443/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1316440147/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8501316899/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8551164891/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (587876093/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (301795413/2500000000) := imul_nn (587876093/5000000000) (301795413/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (963970139/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (980182177/5000000000) := imul_nn (963970139/5000000000) (980182177/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (120857071/400000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1747323029/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (373482967/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1213443057/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3683301/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp204 rp205 h1 h2
  have hx17r : (81023526909956769229/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162085302200163263199/4096000000000000000) := imul_nn (81023526909956769229/2048000000000000000) (162085302200163263199/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (976669/524288) (981731/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3825/2048) (2531/524288) (by norm_num) hx17
  have hc17r : (-118861567/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-287917877/1000000000) := cos_encl2 _ (3825/2048) (isub (-118861567/400000000) (-287917877/1000000000) (imul_py (-2925376017/10000000000) (-365667741/1250000000) pt241.1 hd17.1 (by norm_num)) (imul_px (-23081579/5000000000) (23081579/5000000000) pt241.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4774153263/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1197082807/1250000000) := sin_encl2 _ (3825/2048) (iadd (4774153263/5000000000) (1197082807/1250000000) (imul_nn (9562428777/10000000000) (1912508041/2000000000) pt241.2 hd17.1 (by norm_num)) (imul_nx (-14122251/10000000000) (14122251/10000000000) pt241.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-118861567/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-287917877/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4774153263/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1197082807/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-131927627/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-632100227/10000000000) := imul_px (-131927627/2000000000) (-632100227/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2096252857/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2125878673/10000000000) := imul_nn (2096252857/10000000000) (2125878673/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (14761179/62500000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2862545831/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2843218791/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (333932173/1000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3572339/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp207 rp208 h1 h2
  have hx18r : (41329064469674071073/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8267763894876645277/204800000000000000) := imul_nn (41329064469674071073/1024000000000000000) (8267763894876645277/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (43601/16384) (43759/16384) hx18r (by norm_num)
  have hd18 := dtrig _ (1365/512) (79/16384) (by norm_num) hx18
  have hc18r : (-557022709/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8868106833/10000000000) := cos_encl2 _ (1365/512) (isub (-557022709/625000000) (-8868106833/10000000000) (imul_py (-8890286763/10000000000) (-4445091707/5000000000) pt242.1 hd18.1 (by norm_num)) (imul_px (-22076581/10000000000) (22076581/10000000000) pt242.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (2267797487/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (577672771/1250000000) := sin_encl2 _ (1365/512) (iadd (2267797487/5000000000) (577672771/1250000000) (imul_nn (2289230979/5000000000) (286157199/625000000) pt242.2 hd18.1 (by norm_num)) (imul_nx (-5358373/1250000000) (5358373/1250000000) pt242.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-557022709/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8868106833/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (2267797487/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (577672771/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-239905201/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-944134113/5000000000) := imul_px (-239905201/1250000000) (-944134113/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (965755153/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (995196067/10000000000) := imul_nn (965755153/10000000000) (995196067/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (55318379/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (194855521/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (476121743/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4334517797/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (433807/2097152) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (219413/1048576) := rpow_mid 19 (by norm_num) rp210 rp211 h1 h2
  have hx19r : (336817319265720596109/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21056051194898015653/512000000000000000) := imul_nn (336817319265720596109/8192000000000000000) (21056051194898015653/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1790863/524288) (1796209/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3503/1024) (2673/524288) (by norm_num) hx19
  have hc19r : (-4813263057/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4799145051/5000000000) := cos_encl2 _ (3503/1024) (isub (-4813263057/5000000000) (-4799145051/5000000000) (imul_py (-9612470573/10000000000) (-9612345643/10000000000) pt243.1 hd19.1 (by norm_num)) (imul_nx (-14055541/10000000000) (14055541/10000000000) pt243.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2805891691/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-676960129/2500000000) := sin_encl2 _ (3503/1024) (iadd (-2805891691/10000000000) (-676960129/2500000000) (imul_py (-2756884019/10000000000) (-689212047/2500000000) pt243.2 hd19.1 (by norm_num)) (imul_nx (-6125959/1250000000) (6125959/1250000000) pt243.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4813263057/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4799145051/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2805891691/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-676960129/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1007168281/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-39709143/200000000) := imul_px (-1007168281/5000000000) (-39709143/200000000) hp19 hc19 (by norm_num)
  have hi19 : (-146782187/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-280065577/5000000000) := imul_px (-146782187/2500000000) (-280065577/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-157178953/1000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-202235909/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (805461299/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3774386643/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (422061/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3416237/16777216) := rpow_mid 20 (by norm_num) rp213 rp214 h1 h2
  have hx20r : (342684810504006828159/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171382847637801530383/4096000000000000000) := imul_nn (342684810504006828159/8192000000000000000) (171382847637801530383/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4333267/1048576) (4344109/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4237/1024) (5421/1048576) (by norm_num) hx20
  have hc20r : (-2739585343/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-337019409/625000000) := cos_encl2 _ (4237/1024) (isub (-2739585343/5000000000) (-337019409/625000000) (imul_py (-5435776937/10000000000) (-5435704293/10000000000) pt244.1 hd20.1 (by norm_num)) (imul_nx (-43393749/10000000000) (43393749/10000000000) pt244.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1052711353/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8365374149/10000000000) := sin_encl2 _ (4237/1024) (iadd (-1052711353/1250000000) (-8365374149/10000000000) (imul_py (-2098397143/2500000000) (-8393476401/10000000000) pt244.2 hd20.1 (by norm_num)) (imul_nx (-7025563/2500000000) (7025563/2500000000) pt244.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2739585343/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-337019409/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1052711353/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8365374149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1115688421/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1085226049/10000000000) := imul_px (-1115688421/10000000000) (-1085226049/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-53589217/312500000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-841784043/5000000000) := imul_px (-53589217/312500000) (-841784043/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2687477951/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1048202797/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (376747563/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2090818557/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (822367/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3328827/16777216) := rpow_mid 21 (by norm_num) rp216 rp217 h1 h2
  have hx21r : (348265966173512324071/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1088588025873566393/25600000000000000) := imul_nn (348265966173512324071/8192000000000000000) (1088588025873566393/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5047655/1048576) (5058201/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9869/2048) (5273/1048576) (by norm_num) hx21
  have hc21r : (1012561003/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (139072443/1250000000) := cos_encl2 _ (9869/2048) (isub (1012561003/10000000000) (139072443/1250000000) (imul_nn (212512711/2000000000) (33205531/312500000) pt93.1 hd21.1 (by norm_num)) (imul_nx (-6250319/1250000000) (6250319/1250000000) pt93.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-497436483/500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4968958559/5000000000) := sin_encl2 _ (9869/2048) (iadd (-497436483/500000000) (-4968958559/5000000000) (imul_py (-2485846563/2500000000) (-4971630263/5000000000) pt93.2 hd21.1 (by norm_num)) (imul_px (-333963/625000000) (333963/625000000) pt93.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1012561003/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (139072443/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-497436483/500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4968958559/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (24816297/1250000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (110375429/5000000000) := imul_nn (24816297/1250000000) (110375429/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1973962779/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-487125819/2500000000) := imul_px (-1973962779/10000000000) (-487125819/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-99557903/400000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-117228421/625000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-466972527/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (142315281/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1604293/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3247567/16777216) := rpow_mid 22 (by norm_num) rp219 rp220 h1 h2
  have hx22r : (353587437282003254843/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176835447714227216517/4096000000000000000) := imul_nn (353587437282003254843/8192000000000000000) (176835447714227216517/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5728803/1048576) (5739997/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (175/32) (5597/1048576) (by norm_num) hx22
  have hc22r : (6823871249/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6901615497/10000000000) := cos_encl2 _ (175/32) (isub (6823871249/10000000000) (6901615497/10000000000) (imul_nn (686269449/1000000000) (107231129/156250000) pt245.1 hd22.1 (by norm_num)) (imul_nx (-38823241/10000000000) (38823241/10000000000) pt245.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-228437919/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7236646531/10000000000) := sin_encl2 _ (175/32) (iadd (-228437919/312500000) (-7236646531/10000000000) (imul_py (-7273381777/10000000000) (-3636639081/5000000000) pt245.2 hd22.1 (by norm_num)) (imul_px (-36631631/10000000000) (36631631/10000000000) pt245.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6823871249/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6901615497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-228437919/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7236646531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1305042371/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1335946247/10000000000) := imul_nn (1305042371/10000000000) (1335946247/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-707499931/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-345996063/2500000000) := imul_px (-707499931/5000000000) (-345996063/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-295976301/2500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-539708489/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1881972389/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1241668971/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3133159/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3171775/16777216) := rpow_mid 23 (by norm_num) rp222 rp223 h1 h2
  have hx23r : (179336159427121706273/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179378488599142058823/4096000000000000000) := imul_nn (179336159427121706273/4096000000000000000) (179378488599142058823/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1594917/262144) (1597659/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12471/2048) (1371/262144) (by norm_num) hx23
  have hc23r : (9802529311/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9822811207/10000000000) := cos_encl2 _ (12471/2048) (isub (9802529311/10000000000) (9822811207/10000000000) (imul_nn (4906301579/5000000000) (122659217/125000000) pt246.1 hd23.1 (by norm_num)) (imul_nx (-10073847/10000000000) (10073847/10000000000) pt246.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1977504309/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1874837713/10000000000) := sin_encl2 _ (12471/2048) (iadd (-1977504309/10000000000) (-1874837713/10000000000) (imul_py (-1926184183/10000000000) (-1926157839/10000000000) pt246.2 hd23.1 (by norm_num)) (imul_px (-25660063/5000000000) (25660063/5000000000) pt246.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9802529311/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9822811207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1977504309/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1874837713/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1830630477/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (928513617/5000000000) := imul_nn (1830630477/10000000000) (928513617/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-186926089/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-350127497/10000000000) := imul_px (-186926089/5000000000) (-350127497/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (646725273/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (263463749/2000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2255824567/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-397949117/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (765651/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1550433/8388608) := rpow_mid 24 (by norm_num) rp225 rp226 h1 h2
  have hx24r : (363540755707223791391/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181813281580426959187/4096000000000000000) := imul_nn (363540755707223791391/8192000000000000000) (181813281580426959187/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (414251/1048576) (425429/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (205/512) (5589/1048576) (by norm_num) hx24
  have hc24r : (2297045437/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (461493179/500000000) := cos_encl2 _ (205/512) (isub (2297045437/2500000000) (461493179/500000000) (imul_nn (1151119657/1250000000) (1151136009/1250000000) pt247.1 hd24.1 (by norm_num)) (imul_px (-5193877/2500000000) (5193877/2500000000) pt247.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1924320211/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3946866251/10000000000) := sin_encl2 _ (205/512) (iadd (1924320211/5000000000) (3946866251/10000000000) (imul_nn (974431413/2500000000) (3897781021/10000000000) pt247.2 hd24.1 (by norm_num)) (imul_px (-4908523/1000000000) (4908523/1000000000) pt247.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (2297045437/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (461493179/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1924320211/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (3946866251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (104828783/625000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (852959459/5000000000) := imul_nn (104828783/625000000) (852959459/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (140510339/2000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (729483567/10000000000) := imul_nn (140510339/2000000000) (729483567/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2323985801/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3023237663/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-194159109/1250000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-862312901/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-283428531/2000000000) (-540145137/5000000000) hM hS24 (by norm_num)
  have e2 := imul_px (-2711828239/1250000000) (-301027939/250000000) hT hI24 (by norm_num)
  have e3 := icmul (314486349/78125000) (2558878377/625000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (3428496821/2000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (13910323099/5000000000) := iadd (3428496821/2000000000) (13910323099/5000000000) (iadd (-23111768567/10000000000) (-6560703917/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (32451545381/10000000000) (1055642111/250000000) hT hS24 (by norm_num)
  have f2 := imul_nx (200420381/5000000000) (728096659/10000000000) hM hI24 (by norm_num)
  have f3 := icmul (421531017/250000000) (2188450701/1250000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (7107921557/5000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (12481801499/5000000000) := isub (7107921557/5000000000) (12481801499/5000000000) (isub (15861724361/5000000000) (20912421839/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (137/256) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-799649493/10000000000) (-779664073/10000000000) hM hr24 (by norm_num)
  have u2 := imul_nn (383213/390625) (10188726901/10000000000) hT hi24 (by norm_num)
  have hY := iadd (9010603307/10000000000) (2352265707/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5855209627/2500000000) (11913319749/5000000000) hT hr24 (by norm_num)
  have v2 := imul_py (-341945423/10000000000) (-81644191/2500000000) hM hi24 (by norm_num)
  have hYI := isub (2968426909/1250000000) (24168584921/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1254272461/5000000000) (-2469482421/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-488322723061/2500000000) (-976165629699/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4363670349/5000000000) (1964115143/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-5206493571/156250000) (-40932101987/1250000000) hw hr24 (by norm_num)
  have g2 := imul_nn (383213/6250000) (716394861/10000000000) hwi hi24 (by norm_num)
  have hZ := iadd (-2598456623/78125000) (-65348084207/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (731901203/5000000000) (167531059/1000000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-142489360747/10000000000) (-137161363549/10000000000) hw hi24 (by norm_num)
  have hZI := isub (27725033191/2000000000) (144164671337/10000000000) g3 g4 (by norm_num)
  have hPR2 : (282077077/250000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (4436165839/2000000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1306444017/5000000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (6795233569/5000000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (282077077/250000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1306444017/5000000000)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 24 σ t (17/32) (137/256) (57209/4096) (1550433/8388608) (282077077/250000000) (1306444017/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (137/256) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (28591/2048) ≤ t) (h4 : t ≤ (114391/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28591/2048) ≤ t ∧ t ≤ (114391/8192) := ⟨h3, h4⟩
  have hM : (-119/256) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5788845/8388608) := rpow_mid 2 (by norm_num) rp248 rp249 h1 h2
  have hx2r : (9908885519681384637/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39644899565767181047/4096000000000000000) := imul_nn (9908885519681384637/1024000000000000000) (39644899565767181047/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3558149/1048576) (3560699/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (869/256) (1275/1048576) (by norm_num) hx2
  have hc2r : (-9684855069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1209845269/1250000000) := cos_encl2 _ (869/256) (isub (-9684855069/10000000000) (-1209845269/1250000000) (imul_py (-968181219/1000000000) (-9681805031/10000000000) pt158.1 hd2.1 (by norm_num)) (imul_nx (-3042879/10000000000) (3042879/10000000000) pt158.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-628568437/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2490726993/10000000000) := sin_encl2 _ (869/256) (iadd (-628568437/2500000000) (-2490726993/10000000000) (imul_py (-156406331/625000000) (-500499889/2000000000) pt158.2 hd2.1 (by norm_num)) (imul_nx (-2943113/2500000000) (2943113/2500000000) pt158.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9684855069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1209845269/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-628568437/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2490726993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1670841123/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-52039817/78125000) := imul_px (-1670841123/2500000000) (-52039817/78125000) hp2 hc2 (by norm_num)
  have hi2 : (-108441271/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-857081349/5000000000) := imul_px (-108441271/625000000) (-857081349/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (829158877/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (26085183/78125000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-108441271/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-857081349/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9319349/16777216) := rpow_mid 3 (by norm_num) rp250 rp251 h1 h2
  have hx3r : (15705211972641643099/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125671358313135464609/8192000000000000000) := imul_nn (15705211972641643099/1024000000000000000) (125671358313135464609/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1452565/524288) (1454571/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2839/1024) (1003/524288) (by norm_num) hx3
  have hc3r : (-466665613/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2329872563/2500000000) := cos_encl2 _ (2839/1024) (isub (-466665613/500000000) (-2329872563/2500000000) (imul_py (-932640979/1000000000) (-4663196361/5000000000) pt161.1 hd3.1 (by norm_num)) (imul_px (-690247/1000000000) (690247/1000000000) pt161.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7012127/19531250) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (226618737/625000000) := sin_encl2 _ (2839/1024) (iadd (7012127/19531250) (226618737/625000000) (imul_nn (1804025553/5000000000) (360805771/1000000000) pt161.2 hd3.1 (by norm_num)) (imul_nx (-8921041/5000000000) (8921041/5000000000) pt161.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-466665613/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2329872563/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7012127/19531250) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (226618737/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-324027219/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5154586633/10000000000) := imul_px (-324027219/625000000) (-5154586633/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1985735587/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1007051039/5000000000) := imul_nn (1985735587/10000000000) (1007051039/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-466949999/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1815683209/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (250675251/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (14996969/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3994789/8388608) := rpow_mid 4 (by norm_num) rp252 rp253 h1 h2
  have hx4r : (19817771039376064089/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7928979913148357249/409600000000000000) := imul_nn (19817771039376064089/1024000000000000000) (7928979913148357249/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (527863/1048576) (533001/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (259/512) (2569/1048576) (by norm_num) hx4
  have hc4r : (1747137177/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4379727723/5000000000) := cos_encl2 _ (259/512) (isub (1747137177/2000000000) (4379727723/5000000000) (imul_nn (4373778769/5000000000) (8747583793/10000000000) pt164.1 hd4.1 (by norm_num)) (imul_px (-11871653/10000000000) (11871653/10000000000) pt164.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (150754613/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2433512567/5000000000) := sin_encl2 _ (259/512) (iadd (150754613/312500000) (2433512567/5000000000) (imul_nn (4845579103/10000000000) (4845593647/10000000000) pt164.2 hd4.1 (by norm_num)) (imul_px (-21431487/10000000000) (21431487/10000000000) pt164.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1747137177/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4379727723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (150754613/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2433512567/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2068801901/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (521424059/1250000000) := imul_nn (2068801901/5000000000) (521424059/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (1142463899/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (14485969/62500000) := imul_nn (1142463899/5000000000) (14485969/62500000) hp4 hs4 (by norm_num)
  have hS4 : (1134901903/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2355709263/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2535603049/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (130884721/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7090255/16777216) := rpow_mid 5 (by norm_num) rp254 rp255 h1 h2
  have hx5r : (46015439354376677697/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18410521224135094109/819200000000000000) := imul_nn (46015439354376677697/2048000000000000000) (18410521224135094109/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1897355/524288) (1900149/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7417/2048) (1397/524288) (by norm_num) hx5
  have hc5r : (-8882302441/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8857662629/10000000000) := cos_encl2 _ (7417/2048) (isub (-8882302441/10000000000) (-8857662629/10000000000) (imul_py (-221749957/250000000) (-886996679/1000000000) pt167.1 hd5.1 (by norm_num)) (imul_nx (-12304161/10000000000) (12304161/10000000000) pt167.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4641332233/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-918809289/2000000000) := sin_encl2 _ (7417/2048) (iadd (-4641332233/10000000000) (-918809289/2000000000) (imul_py (-18037881/39062500) (-2308840571/5000000000) pt167.2 hd5.1 (by norm_num)) (imul_nx (-23634697/10000000000) (23634697/10000000000) pt167.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8882302441/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8857662629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4641332233/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-918809289/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-93844219/250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3719893229/10000000000) := imul_px (-93844219/250000000) (-3719893229/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-392296661/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-964665453/5000000000) := imul_px (-392296661/2000000000) (-964665453/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-741982477/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-682091983/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8970621/156250000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (344181757/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3215567/8388608) := rpow_mid 6 (by norm_num) rp256 rp257 h1 h2
  have hx6r : (51228194984672616511/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (40992231488913649499/1638400000000000000) := imul_nn (51228194984672616511/2048000000000000000) (40992231488913649499/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6463279/1048576) (6469841/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6315/1024) (3281/1048576) (by norm_num) hx6
  have hc6r : (9928895569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4968099611/5000000000) := cos_encl2 _ (6315/1024) (isub (9928895569/10000000000) (4968099611/5000000000) (imul_nn (9932523083/10000000000) (2483142927/2500000000) pt170.1 hd6.1 (by norm_num)) (imul_nx (-1813757/5000000000) (1813757/5000000000) pt170.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-47615901/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-564116853/5000000000) := sin_encl2 _ (6315/1024) (iadd (-47615901/400000000) (-564116853/5000000000) (imul_py (-579659227/5000000000) (-1159312777/10000000000) pt170.2 hd6.1 (by norm_num)) (imul_px (-31079071/10000000000) (31079071/10000000000) pt170.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9928895569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4968099611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-47615901/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-564116853/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3779449917/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1904399057/5000000000) := imul_nn (3779449917/10000000000) (1904399057/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-114077419/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-429463957/10000000000) := imul_px (-114077419/2500000000) (-429463957/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2295484963/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (611153537/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (29452517/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (258899557/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5921893/16777216) := rpow_mid 7 (by norm_num) rp258 rp259 h1 h2
  have hx7r : (55635517071613749989/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55648651965172057941/2048000000000000000) := imul_nn (55635517071613749989/2048000000000000000) (55648651965172057941/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2131553/1048576) (2138527/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2085/1024) (3487/1048576) (by norm_num) hx7
  have hc7r : (-564619253/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4457491849/10000000000) := cos_encl2 _ (2085/1024) (isub (-564619253/1250000000) (-4457491849/10000000000) (imul_py (-4487235343/10000000000) (-448721053/1000000000) pt173.1 hd7.1 (by norm_num)) (imul_px (-29718681/10000000000) (29718681/10000000000) pt173.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8921734723/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1790325681/2000000000) := sin_encl2 _ (2085/1024) (iadd (8921734723/10000000000) (1790325681/2000000000) (imul_nn (1117082107/1250000000) (279272071/312500000) pt173.2 hd7.1 (by norm_num)) (imul_nx (-14922133/10000000000) (14922133/10000000000) pt173.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-564619253/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4457491849/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8921734723/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1790325681/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1594359781/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1561455737/10000000000) := imul_px (-1594359781/10000000000) (-1561455737/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3125276353/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (789919281/2500000000) := imul_nn (3125276353/10000000000) (789919281/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (350562591/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (883158411/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3243086421/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3418576681/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (689185/2097152) := rpow_mid 8 (by norm_num) rp260 rp261 h1 h2
  have hx8r : (59453313118141458491/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (237869397394400042257/8192000000000000000) := imul_nn (59453313118141458491/2048000000000000000) (237869397394400042257/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1021503/262144) (1023425/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (1997/512) (961/262144) (by norm_num) hx8
  have hc8r : (-7281859281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7231363761/10000000000) := cos_encl2 _ (1997/512) (isub (-7281859281/10000000000) (-7231363761/10000000000) (imul_py (-3628317951/5000000000) (-362829357/500000000) pt176.1 hd8.1 (by norm_num)) (imul_nx (-25223379/10000000000) (25223379/10000000000) pt176.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3453549509/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6853848229/10000000000) := sin_encl2 _ (1997/512) (iadd (-3453549509/5000000000) (-6853848229/10000000000) (imul_py (-6880496741/10000000000) (-3440225253/5000000000) pt176.2 hd8.1 (by norm_num)) (imul_nx (-26602277/10000000000) (26602277/10000000000) pt176.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7281859281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7231363761/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3453549509/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6853848229/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2393030257/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-471441779/2000000000) := imul_px (-2393030257/10000000000) (-471441779/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-56746829/250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-558537523/2500000000) := imul_px (-56746829/250000000) (-558537523/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-67676203/400000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-368512621/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (973213261/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1184426589/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5176679/16777216) := rpow_mid 9 (by norm_num) rp262 rp263 h1 h2
  have hx9r : (15705211972648276211/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251342716626169464401/8192000000000000000) := imul_nn (15705211972648276211/512000000000000000) (251342716626169464401/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1452565/262144) (1454571/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (2839/512) (1003/262144) (by norm_num) hx9
  have hc9r : (7370579669/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3711067009/5000000000) := cos_encl2 _ (2839/512) (isub (7370579669/10000000000) (3711067009/5000000000) (imul_nn (7396329773/10000000000) (3698191957/5000000000) pt179.1 hd9.1 (by norm_num)) (imul_nx (-3218763/1250000000) (3218763/1250000000) pt179.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-84479307/125000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-268067843/400000000) := sin_encl2 _ (2839/512) (iadd (-84479307/125000000) (-268067843/400000000) (imul_py (-6730044949/10000000000) (-3364997843/5000000000) pt179.2 hd9.1 (by norm_num)) (imul_px (-28299611/10000000000) (28299611/10000000000) pt179.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7370579669/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3711067009/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-84479307/125000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-268067843/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2254784923/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1145064989/5000000000) := imul_nn (2254784923/10000000000) (1145064989/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2085315011/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-512540531/2500000000) := imul_px (-2085315011/10000000000) (-512540531/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (70359981/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (408039747/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-4448407/40000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-173147107/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (611609/2097152) := rpow_mid 10 (by norm_num) rp264 rp265 h1 h2
  have hx10r : (6583321039376600801/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131697505686391976379/4096000000000000000) := imul_nn (6583321039376600801/204800000000000000) (131697505686391976379/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (382221/524288) (386291/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1501/2048) (2035/524288) (by norm_num) hx10
  have hc10r : (7406281257/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7458273853/10000000000) := cos_encl2 _ (1501/2048) (isub (7406281257/10000000000) (7458273853/10000000000) (imul_nn (7432249561/10000000000) (7432305549/10000000000) pt182.1 hd10.1 (by norm_num)) (imul_px (-1623019/625000000) (1623019/625000000) pt182.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3330727633/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6719201977/10000000000) := sin_encl2 _ (1501/2048) (iadd (3330727633/5000000000) (6719201977/10000000000) (imul_nn (3345151711/5000000000) (6690353821/10000000000) pt182.2 hd10.1 (by norm_num)) (imul_px (-7212039/2500000000) (7212039/2500000000) pt182.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7406281257/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7458273853/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3330727633/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6719201977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (85624391/400000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1087557653/5000000000) := imul_nn (85624391/400000000) (1087557653/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (120333469/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (979786969/5000000000) := imul_nn (120333469/625000000) (979786969/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2703489623/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (7477987/25000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (406616877/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1093838403/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4649565/16777216) := rpow_mid 11 (by norm_num) rp266 rp267 h1 h2
  have hx11r : (34279111872275717747/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274297638150780493833/8192000000000000000) := imul_nn (34279111872275717747/1024000000000000000) (274297638150780493833/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (539955/262144) (542157/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4227/2048) (1101/262144) (by norm_num) hx11
  have hc11r : (-4771187081/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1174288829/2500000000) := cos_encl2 _ (4227/2048) (isub (-4771187081/10000000000) (-1174288829/2500000000) (imul_py (-4734192077/10000000000) (-59176879/125000000) pt185.1 hd11.1 (by norm_num)) (imul_px (-9248751/2500000000) (9248751/2500000000) pt185.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (549275703/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8828255981/10000000000) := sin_encl2 _ (4227/2048) (iadd (549275703/625000000) (8828255981/10000000000) (imul_nn (8808294769/10000000000) (440418623/500000000) pt185.2 hd11.1 (by norm_num)) (imul_nx (-19883521/10000000000) (19883521/10000000000) pt185.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4771187081/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1174288829/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (549275703/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8828255981/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-132226613/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-10075091/78125000) := imul_px (-132226613/1000000000) (-10075091/78125000) hp11 hc11 (by norm_num)
  have hi11 : (2412872633/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1223312319/5000000000) := imul_nn (2412872633/10000000000) (1223312319/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1381223493/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (106348947/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3226106387/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3540463041/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4438023/16777216) := rpow_mid 12 (by norm_num) rp268 rp269 h1 h2
  have hx12r : (71045966024061918233/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284250956576001259163/8192000000000000000) := imul_nn (71045966024061918233/2048000000000000000) (284250956576001259163/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (429193/131072) (430327/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (6715/2048) (567/131072) (by norm_num) hx12
  have hc12r : (-2477980929/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-618749793/625000000) := cos_encl2 _ (6715/2048) (isub (-2477980929/2500000000) (-618749793/625000000) (imul_py (-4953003273/5000000000) (-4952956929/5000000000) pt188.1 hd12.1 (by norm_num)) (imul_nx (-591717/1000000000) (591717/1000000000) pt188.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1410709633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-264998541/2000000000) := sin_encl2 _ (6715/2048) (iadd (-1410709633/10000000000) (-264998541/2000000000) (imul_py (-1367857569/10000000000) (-1367844769/10000000000) pt188.2 hd12.1 (by norm_num)) (imul_nx (-1339127/312500000) (1339127/312500000) pt188.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2477980929/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-618749793/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1410709633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-264998541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2621969309/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2593514361/10000000000) := imul_px (-2621969309/10000000000) (-2593514361/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-373170483/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-13884399/400000000) := imul_px (-373170483/10000000000) (-13884399/400000000) hp12 hs12 (by norm_num)
  have hS12 : (-155093227/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-891931209/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (89154247/312500000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1596676533/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4251933/16777216) := rpow_mid 13 (by norm_num) rp270 rp271 h1 h2
  have hx13r : (73334467079155986009/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29340712194948483013/819200000000000000) := imul_nn (73334467079155986009/2048000000000000000) (29340712194948483013/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1151235/262144) (1153533/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (9003/2048) (1149/262144) (by norm_num) hx13
  have hc13r : (-1576530249/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3069720051/10000000000) := cos_encl2 _ (9003/2048) (isub (-1576530249/5000000000) (-3069720051/10000000000) (imul_py (-3111405219/10000000000) (-311137533/1000000000) pt191.1 hd13.1 (by norm_num)) (imul_nx (-41655279/10000000000) (41655279/10000000000) pt191.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-148707449/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9489910323/10000000000) := sin_encl2 _ (9003/2048) (iadd (-148707449/156250000) (-9489910323/10000000000) (imul_py (-380145567/400000000) (-2375886971/2500000000) pt191.2 hd13.1 (by norm_num)) (imul_nx (-13637561/10000000000) (13637561/10000000000) pt191.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1576530249/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3069720051/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-148707449/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9489910323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-799095749/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-385108777/5000000000) := imul_px (-799095749/10000000000) (-385108777/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-603002653/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2381095147/10000000000) := imul_px (-603002653/2500000000) (-2381095147/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-407968313/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1662148763/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (110231323/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (812257919/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1021651/4194304) := rpow_mid 14 (by norm_num) rp272 rp273 h1 h2
  have hx14r : (943166101387537789/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37735550874015155429/1024000000000000000) := imul_nn (943166101387537789/25600000000000000) (37735550874015155429/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5689703/1048576) (5699225/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5561/1024) (4761/1048576) (by norm_num) hx14
  have hc14r : (51145423/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (413440987/625000000) := cos_encl2 _ (5561/1024) (isub (51145423/78125000) (413440987/625000000) (imul_nn (131616021/200000000) (3290434443/5000000000) pt194.1 hd14.1 (by norm_num)) (imul_nx (-17093453/5000000000) (17093453/5000000000) pt194.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7559300009/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-749946227/1000000000) := sin_encl2 _ (5561/1024) (iadd (-7559300009/10000000000) (-749946227/1000000000) (imul_py (-3764709973/5000000000) (-7529342333/10000000000) pt194.2 hd14.1 (by norm_num)) (imul_px (-29880063/10000000000) (29880063/10000000000) pt194.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (51145423/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (413440987/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7559300009/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-749946227/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (394568021/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (12890393/80000000) := imul_nn (394568021/2500000000) (12890393/80000000) hp14 hc14 (by norm_num)
  have hi14 : (-1841298679/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-903993399/5000000000) := imul_px (-1841298679/10000000000) (-903993399/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-461569481/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-25424819/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1400373387/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-995728879/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1969235/8388608) := rpow_mid 15 (by norm_num) rp274 rp275 h1 h2
  have hx15r : (77425863299686439161/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1210064728728067069/32000000000000000) := imul_nn (77425863299686439161/2048000000000000000) (1210064728728067069/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (55711/524288) (60513/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (227/2048) (2401/524288) (by norm_num) hx15
  have hc15r : (9933465717/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4971850541/5000000000) := cos_encl2 _ (227/2048) (isub (9933465717/10000000000) (4971850541/5000000000) (imul_nn (993853129/1000000000) (9938635509/10000000000) pt197.1 hd15.1 (by norm_num)) (imul_px (-5065573/10000000000) (5065573/10000000000) pt197.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (530302139/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1151644719/10000000000) := sin_encl2 _ (227/2048) (iadd (530302139/5000000000) (1151644719/10000000000) (imul_nn (553059349/5000000000) (1106130299/10000000000) pt197.2 hd15.1 (by norm_num)) (imul_px (-2275721/500000000) (2275721/500000000) pt197.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9933465717/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4971850541/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (530302139/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1151644719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (288419011/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (116714741/500000000) := imul_nn (288419011/1250000000) (116714741/500000000) hp15 hc15 (by norm_num)
  have hi15 : (246357873/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (270349871/10000000000) := imul_nn (246357873/10000000000) (270349871/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1845782607/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1141722591/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-577007757/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-11334047/156250000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3804765/16777216) := rpow_mid 16 (by norm_num) rp276 rp277 h1 h2
  have hx16r : (39635542078765365811/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79289799131458292079/2048000000000000000) := imul_nn (39635542078765365811/1024000000000000000) (79289799131458292079/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (528203/524288) (533173/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2073/2048) (2485/524288) (by norm_num) hx16
  have hc16r : (5259651551/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5340097781/10000000000) := cos_encl2 _ (2073/2048) (isub (5259651551/10000000000) (5340097781/10000000000) (imul_nn (5299844899/10000000000) (5299904433/10000000000) pt200.1 hd16.1 (by norm_num)) (imul_px (-10048337/2500000000) (10048337/2500000000) pt200.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8454820607/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2126289107/2500000000) := sin_encl2 _ (2073/2048) (iadd (8454820607/10000000000) (2126289107/2500000000) (imul_nn (847994089/1000000000) (1696007229/2000000000) pt200.2 hd16.1 (by norm_num)) (imul_px (-25120283/10000000000) (25120283/10000000000) pt200.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5259651551/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5340097781/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8454820607/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2126289107/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1179942191/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1211036273/10000000000) := imul_nn (1179942191/10000000000) (1211036273/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (379348307/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1928813547/10000000000) := imul_nn (379348307/2000000000) (1928813547/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1512862399/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (698896291/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (742726021/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1203434539/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1841653/8388608) := rpow_mid 17 (by norm_num) rp278 rp279 h1 h2
  have hx17r : (20251100679971099029/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324094107640036984401/8192000000000000000) := imul_nn (20251100679971099029/512000000000000000) (324094107640036984401/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1943673/1048576) (1953671/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1903/1024) (4999/1048576) (by norm_num) hx17
  have hc17r : (-1441126237/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-139539407/500000000) := cos_encl2 _ (1903/1024) (isub (-1441126237/5000000000) (-139539407/500000000) (imul_py (-113461457/400000000) (-2836504189/10000000000) pt203.1 hd17.1 (by norm_num)) (imul_px (-45716049/10000000000) (45716049/10000000000) pt203.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1196954511/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9602790973/10000000000) := sin_encl2 _ (1903/1024) (iadd (1196954511/1250000000) (9602790973/10000000000) (imul_nn (9589159043/10000000000) (4794634009/5000000000) pt203.2 hd17.1 (by norm_num)) (imul_nx (-2704591/2000000000) (2704591/2000000000) pt203.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1441126237/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-139539407/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1196954511/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9602790973/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-632775893/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-605951201/10000000000) := imul_px (-632775893/10000000000) (-605951201/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2079114537/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (263527167/1250000000) := imul_nn (2079114537/10000000000) (263527167/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (478589781/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1444265127/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1410920279/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (5298643/16000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (446543/2097152) := rpow_mid 18 (by norm_num) rp280 rp281 h1 h2
  have hx18r : (10329827366247793673/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16531625787880129523/409600000000000000) := imul_nn (10329827366247793673/256000000000000000) (16531625787880129523/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (347573/131072) (348875/131072) hx18r (by norm_num)
  have hd18 := dtrig _ (5441/2048) (651/131072) (by norm_num) hx18
  have hc18r : (-1774115453/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8824170259/10000000000) := cos_encl2 _ (5441/2048) (isub (-1774115453/2000000000) (-8824170259/10000000000) (imul_py (-4423714163/5000000000) (-4423659599/5000000000) pt206.1 hd18.1 (by norm_num)) (imul_px (-23148939/10000000000) (23148939/10000000000) pt206.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (923358977/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2352369027/5000000000) := sin_encl2 _ (5441/2048) (iadd (923358977/2000000000) (2352369027/5000000000) (imul_nn (186429509/400000000) (2330397607/5000000000) pt206.2 hd18.1 (by norm_num)) (imul_nx (-1098571/250000000) (1098571/250000000) pt206.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1774115453/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8824170259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (923358977/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2352369027/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-944398447/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-23222727/125000000) := imul_px (-944398447/5000000000) (-23222727/125000000) hp18 hc18 (by norm_num)
  have hi18 : (486004073/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1001771853/10000000000) := imul_nn (486004073/5000000000) (1001771853/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (504152011/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (515356047/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (29639443/78125000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (269588983/625000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3470461/16777216) := rpow_mid 19 (by norm_num) rp282 rp283 h1 h2
  have hx19r : (84184454853320781909/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42102164908241341547/1024000000000000000) := imul_nn (84184454853320781909/2048000000000000000) (42102164908241341547/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (893013/262144) (895659/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6987/2048) (1323/262144) (by norm_num) hx19
  have hc19r : (-4825548003/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-300751483/312500000) := cos_encl2 _ (6987/2048) (isub (-4825548003/5000000000) (-300751483/312500000) (imul_py (-9637633101/10000000000) (-9637510361/10000000000) pt209.1 hd19.1 (by norm_num)) (imul_nx (-2692581/2000000000) (2692581/2000000000) pt209.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-27162281/100000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1309457427/5000000000) := sin_encl2 _ (6987/2048) (iadd (-27162281/100000000) (-1309457427/5000000000) (imul_py (-166724279/625000000) (-266755449/1000000000) pt209.2 hd19.1 (by norm_num)) (imul_nx (-12159909/2500000000) (12159909/2500000000) pt209.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4825548003/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-300751483/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-27162281/100000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1309457427/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-249547901/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1968019227/10000000000) := imul_px (-249547901/1250000000) (-1968019227/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-561866981/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-535541289/10000000000) := imul_px (-561866981/10000000000) (-535541289/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1492231197/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-937307133/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3231981723/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3777882439/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3376493/16777216) := rpow_mid 20 (by norm_num) rp284 rp285 h1 h2
  have hx20r : (85650981433155223959/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (342684810504217078817/8192000000000000000) := imul_nn (85650981433155223959/2048000000000000000) (342684810504217078817/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4322591/1048576) (4333281/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8453/2048) (5345/1048576) (by norm_num) hx20
  have hc20r : (-5564055761/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5478985973/10000000000) := cos_encl2 _ (8453/2048) (isub (-5564055761/10000000000) (-5478985973/10000000000) (imul_py (-1104311347/2000000000) (-5521484999/10000000000) pt212.1 hd20.1 (by norm_num)) (imul_nx (-21249513/5000000000) (21249513/5000000000) pt212.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8365555867/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16618313/20000000) := sin_encl2 _ (8453/2048) (iadd (-8365555867/10000000000) (-16618313/20000000) (imul_py (-8337410343/10000000000) (-1042162753/1250000000) pt212.2 hd20.1 (by norm_num)) (imul_nx (-7036381/2500000000) (7036381/2500000000) pt212.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5564055761/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5478985973/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8365555867/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-16618313/20000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1119792183/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1089841743/10000000000) := imul_px (-1119792183/10000000000) (-1089841743/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1683607151/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-41319989/250000000) := imul_px (-1683607151/10000000000) (-41319989/250000000) hp20 hs20 (by norm_num)
  have hS20 : (-130601169/500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-506787219/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (387093643/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2125082879/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3289473/16777216) := rpow_mid 21 (by norm_num) rp286 rp287 h1 h2
  have hx21r : (87045941016923454271/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2176662288585766807/51200000000000000) := imul_nn (87045941016923454271/2048000000000000000) (2176662288585766807/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1259171/262144) (1261917/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (1231/256) (1373/262144) (by norm_num) hx21
  have hc21r : (227104397/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1012697969/10000000000) := cos_encl2 _ (1231/256) (isub (227104397/2500000000) (1012697969/10000000000) (imul_nn (96055119/1000000000) (960564367/10000000000) pt215.1 hd21.1 (by norm_num)) (imul_nx (-26066801/5000000000) (26066801/5000000000) pt215.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4979394963/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2487147833/2500000000) := sin_encl2 _ (1231/256) (iadd (-4979394963/5000000000) (-2487147833/2500000000) (imul_py (-9953758893/10000000000) (-1990724473/2000000000) pt215.2 hd21.1 (by norm_num)) (imul_px (-5031033/10000000000) (5031033/10000000000) pt215.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (227104397/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1012697969/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4979394963/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2487147833/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (3520111/200000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (99278767/5000000000) := imul_nn (3520111/200000000) (99278767/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-976299363/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-240941957/1250000000) := imul_px (-976299363/5000000000) (-240941957/1250000000) hp21 hs21 (by norm_num)
  have hS21 : (-243601783/1000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-914295671/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-202112077/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (197547223/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3170077/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3208591/16777216) := rpow_mid 22 (by norm_num) rp288 rp289 h1 h2
  have hx22r : (88375994783940651443/2048000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353587437282213734283/8192000000000000000) := imul_nn (88375994783940651443/2048000000000000000) (353587437282213734283/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5718121/1048576) (5729175/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11179/2048) (5527/1048576) (by norm_num) hx22
  have hc22r : (3374525661/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6826558793/10000000000) := cos_encl2 _ (11179/2048) (isub (3374525661/5000000000) (6826558793/10000000000) (imul_nn (678775791/1000000000) (1357570441/2000000000) pt218.1 hd22.1 (by norm_num)) (imul_nx (-9676647/2500000000) (9676647/2500000000) pt218.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-461196693/625000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1826872027/2500000000) := sin_encl2 _ (11179/2048) (iadd (-461196693/625000000) (-1826872027/2500000000) (imul_py (-1835842151/2500000000) (-229477081/312500000) pt218.2 hd22.1 (by norm_num)) (imul_px (-8944621/2500000000) (8944621/2500000000) pt218.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3374525661/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6826558793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-461196693/625000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1826872027/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (9962829/78125000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (130555839/1000000000) := imul_nn (9962829/78125000) (130555839/1000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1411239203/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-345189869/2500000000) := imul_px (-1411239203/10000000000) (-345189869/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-580387859/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-65379119/1250000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1815463357/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1183212253/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1547509/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (783291/4194304) := rpow_mid 23 (by norm_num) rp290 rp291 h1 h2
  have hx23r : (44823457563801668873/1024000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (358672318854454006377/8192000000000000000) := imul_nn (44823457563801668873/1024000000000000000) (358672318854454006377/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (99513/16384) (99687/16384) hx23r (by norm_num)
  have hd23 := dtrig _ (6225/1024) (87/16384) (by norm_num) hx23
  have hc23r : (391262839/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2450808207/2500000000) := cos_encl2 _ (6225/1024) (isub (391262839/400000000) (2450808207/2500000000) (imul_nn (1224041609/1250000000) (9792470931/10000000000) pt221.1 hd23.1 (by norm_num)) (imul_nx (-10761897/10000000000) (10761897/10000000000) pt221.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2078698643/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-987336439/5000000000) := sin_encl2 _ (6225/1024) (iadd (-2078698643/10000000000) (-987336439/5000000000) (imul_py (-126668753/625000000) (-2026671473/10000000000) pt221.2 hd23.1 (by norm_num)) (imul_px (-10399719/2000000000) (10399719/2000000000) pt221.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (391262839/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2450808207/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2078698643/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-987336439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (360895851/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (915382391/5000000000) := imul_nn (360895851/2000000000) (915382391/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-77639863/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-182141307/5000000000) := imul_px (-77639863/2000000000) (-182141307/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (643703537/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (130773183/1000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-137728917/625000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1547494867/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-75986371/1250000000) (-296707099/10000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-30771383877/10000000000) (-21603723507/10000000000) hT hI23 (by norm_num)
  have e3 := icmul (8300604573/2000000000) (21053794993/5000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (506187401/500000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (1010357969/500000000) := iadd (506187401/500000000) (1010357969/500000000) (iadd (-6275854969/2000000000) (-10950215303/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (449319527/500000000) (4565208489/2500000000) hT hS23 (by norm_num)
  have f2 := imul_nx (142659683/2000000000) (1024358821/10000000000) hM hI23 (by norm_num)
  have f3 := icmul (-1785716849/2000000000) (-4189250061/5000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (16340531841/10000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (13238059893/5000000000) := isub (16340531841/10000000000) (13238059893/5000000000) (isub (7962031719/10000000000) (17547535541/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (137/256) ≤ σ ∧ σ ≤ (69/128) := ⟨h1, h2⟩
  have h2s : (9/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-851019567/10000000000) (-207938039/2500000000) hM hr23 (by norm_num)
  have u2 := imul_px (-542071629/1000000000) (-2542774467/5000000000) hT hi23 (by norm_num)
  have hY := iadd (-6271735857/10000000000) (-591730109/1000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5038268201/2000000000) (12782166393/5000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (167911517/10000000000) (90226013/5000000000) hM hi23 (by norm_num)
  have hYI := isub (25010888979/10000000000) (25396421269/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-125289917/500000000) (-2466735839/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-976183787659/5000000000) (-1951408159731/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1226992607/1250000000) (10909175873/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-178716289921/5000000000) (-352127554227/10000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-423493461/10000000000) (-357577659/10000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-357856073303/10000000000) (-176242565943/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (442816541/2500000000) (1997213499/10000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (3554320327/500000000) (75790775537/10000000000) hw hi23 (by norm_num)
  have hZI := isub (-74019509373/10000000000) (-69089193041/10000000000) g3 g4 (by norm_num)
  have hPR2 : (11785818589/10000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (11032953633/5000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3374134577/10000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (6860176067/5000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11785818589/10000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3374134577/10000000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (137/256) (69/128) (114391/8192) (783291/4194304) (11785818589/10000000000) (3374134577/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (137/256) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (114391/8192) ≤ t) (h4 : t ≤ (57209/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114391/8192) ≤ t ∧ t ≤ (57209/4096) := ⟨h3, h4⟩
  have hM : (-119/256) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5788845/8388608) := rpow_mid 2 (by norm_num) rp248 rp249 h1 h2
  have hx2r : (39644899565663085237/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19827128526352376153/2048000000000000000) := imul_nn (39644899565663085237/4096000000000000000) (19827128526352376153/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (445087/131072) (445409/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6957/2048) (161/131072) (by norm_num) hx2
  have hc2r : (-1209847081/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9672563489/10000000000) := cos_encl2 _ (6957/2048) (isub (-1209847081/1250000000) (-9672563489/10000000000) (imul_py (-9675673719/10000000000) (-4837833209/5000000000) pt51.1 hd2.1 (by norm_num)) (imul_nx (-3102929/10000000000) (3102929/10000000000) pt51.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-634503999/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2514244199/10000000000) := sin_encl2 _ (6957/2048) (iadd (-634503999/2500000000) (-2514244199/10000000000) (imul_py (-2526131051/10000000000) (-315766143/1250000000) pt51.2 hd2.1 (by norm_num)) (imul_nx (-2376989/2000000000) (2376989/2000000000) pt51.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1209847081/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9672563489/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-634503999/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2514244199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6679169871/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1331366109/2000000000) := imul_px (-6679169871/10000000000) (-1331366109/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-437861121/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-865173829/5000000000) := imul_px (-437861121/2500000000) (-865173829/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3320830129/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (668633891/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-437861121/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-865173829/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9319349/16777216) := rpow_mid 3 (by norm_num) rp250 rp251 h1 h2
  have hx3r : (62835679156463579299/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62850510422464763791/4096000000000000000) := imul_nn (62835679156463579299/4096000000000000000) (62850510422464763791/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2909137/1048576) (2913327/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2843/1024) (2095/1048576) (by norm_num) hx3
  have hc3r : (-9347568443/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9333278063/10000000000) := cos_encl2 _ (2843/1024) (isub (-9347568443/10000000000) (-9333278063/10000000000) (imul_py (-373617303/400000000) (-9340413931/10000000000) pt227.1 hd3.1 (by norm_num)) (imul_px (-1783967/2500000000) (1783967/2500000000) pt227.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3552930161/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3590260683/10000000000) := sin_encl2 _ (2843/1024) (iadd (3552930161/10000000000) (3590260683/10000000000) (imul_nn (3571591857/10000000000) (3571598987/10000000000) pt227.2 hd3.1 (by norm_num)) (imul_nx (-291589/156250000) (291589/156250000) pt227.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9347568443/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9333278063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3552930161/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3590260683/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2596177239/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5162212637/10000000000) := imul_px (-2596177239/5000000000) (-5162212637/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1965116741/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1994305391/10000000000) := imul_nn (1965116741/10000000000) (1994305391/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1871524349/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-909521591/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (213672257/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (263957733/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3994789/8388608) := rpow_mid 4 (by norm_num) rp252 rp253 h1 h2
  have hx4r : (79289799131379362289/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3965425705267935151/204800000000000000) := imul_nn (79289799131379362289/4096000000000000000) (3965425705267935151/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (266497/524288) (269055/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (523/1024) (1279/524288) (by norm_num) hx4
  have hc4r : (4355934323/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (218393609/250000000) := cos_encl2 _ (523/1024) (isub (4355934323/5000000000) (218393609/250000000) (imul_nn (8723793523/10000000000) (8723819483/10000000000) pt228.1 hd4.1 (by norm_num)) (imul_px (-11924877/10000000000) (11924877/10000000000) pt228.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4866952229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2454765137/5000000000) := sin_encl2 _ (523/1024) (iadd (4866952229/10000000000) (2454765137/5000000000) (imul_nn (2444116989/5000000000) (195529941/400000000) pt228.2 hd4.1 (by norm_num)) (imul_px (-21281749/10000000000) (21281749/10000000000) pt228.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4355934323/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (218393609/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4866952229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2454765137/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4126322913/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (33280807/80000000) := imul_nn (4126322913/10000000000) (33280807/80000000) hp4 hc4 (by norm_num)
  have hi4 : (2305201939/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1168998333/5000000000) := imul_nn (2305201939/10000000000) (1168998333/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (563699641/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2341057693/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (629718549/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2601954399/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7090255/16777216) := rpow_mid 5 (by norm_num) rp254 rp255 h1 h2
  have hx5r : (184105212241142406297/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9207433353249334291/409600000000000000) := imul_nn (184105212241142406297/8192000000000000000) (9207433353249334291/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3800273/1048576) (3805999/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1857/512) (2863/1048576) (by norm_num) hx5
  have hc5r : (-8857806287/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-220807437/250000000) := cos_encl2 _ (1857/512) (isub (-8857806287/10000000000) (-220807437/250000000) (imul_py (-8845068369/10000000000) (-4422517699/5000000000) pt229.1 hd5.1 (by norm_num)) (imul_nx (-6368959/5000000000) (6368959/5000000000) pt229.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2344711299/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-928220919/2000000000) := sin_encl2 _ (1857/512) (iadd (-2344711299/5000000000) (-928220919/2000000000) (imul_py (-1166318073/2500000000) (-4665254901/10000000000) pt229.2 hd5.1 (by norm_num)) (imul_nx (-12075153/5000000000) (12075153/5000000000) pt229.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8857806287/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-220807437/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2344711299/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-928220919/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-935854097/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1854620399/5000000000) := imul_px (-935854097/2500000000) (-1854620399/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-495451719/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-974546801/5000000000) := imul_px (-495451719/2500000000) (-974546801/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-46519307/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-273636621/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (13426683/250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (652860797/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3215567/8388608) := rpow_mid 6 (by norm_num) rp256 rp257 h1 h2
  have hx6r : (204961157444359598311/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20500953495023742901/819200000000000000) := imul_nn (204961157444359598311/8192000000000000000) (20500953495023742901/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6469375/1048576) (6476033/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6321/1024) (3329/1048576) (by norm_num) hx6
  have hc6r : (9935648203/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (49713449/50000000) := cos_encl2 _ (6321/1024) (isub (9935648203/10000000000) (49713449/50000000) (imul_nn (2484785989/2500000000) (9939194047/10000000000) pt230.1 hd6.1 (by norm_num)) (imul_nx (-3495753/10000000000) (3495753/10000000000) pt230.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-283163749/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1069539899/10000000000) := sin_encl2 _ (6321/1024) (iadd (-283163749/2500000000) (-1069539899/10000000000) (imul_py (-1101100223/10000000000) (-68818417/625000000) pt230.2 hd6.1 (by norm_num)) (imul_px (-31554773/10000000000) (31554773/10000000000) pt230.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9935648203/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (49713449/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-283163749/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1069539899/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1891010159/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1905643059/5000000000) := imul_nn (1891010159/5000000000) (1905643059/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-86835099/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-203561033/5000000000) := imul_px (-86835099/2000000000) (-203561033/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1146701247/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2443103013/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4115673/400000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (245738731/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5921893/16777216) := rpow_mid 7 (by norm_num) rp258 rp259 h1 h2
  have hx7r : (222594607860479468189/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27830893429339093659/1024000000000000000) := imul_nn (222594607860479468189/8192000000000000000) (27830893429339093659/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (534535/262144) (536313/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4183/2048) (889/262144) (by norm_num) hx7
  have hc7r : (-4574081243/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4513636027/10000000000) := cos_encl2 _ (4183/2048) (isub (-4574081243/10000000000) (-4513636027/10000000000) (imul_py (-45438717/100000000) (-454384557/1000000000) pt231.1 hd7.1 (by norm_num)) (imul_px (-30209543/10000000000) (30209543/10000000000) pt231.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (889258229/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115431559/1250000000) := sin_encl2 _ (4183/2048) (iadd (889258229/1000000000) (1115431559/1250000000) (imul_nn (1113498971/1250000000) (4454021497/5000000000) pt231.2 hd7.1 (by norm_num)) (imul_nx (-7704739/5000000000) (7704739/5000000000) pt231.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4574081243/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4513636027/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (889258229/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1115431559/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-403631027/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1581122997/10000000000) := imul_px (-403631027/2500000000) (-1581122997/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (77876607/250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3149731799/10000000000) := imul_nn (77876607/250000000) (3149731799/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (339439193/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (53873751/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (643591221/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (339547053/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (689185/2097152) := rpow_mid 8 (by norm_num) rp260 rp261 h1 h2
  have hx8r : (237869397394191164291/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118962771158012710943/4096000000000000000) := imul_nn (237869397394191164291/8192000000000000000) (118962771158012710943/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2046845/524288) (2050691/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8003/2048) (1923/524288) (by norm_num) hx8
  have hc8r : (-3615739109/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7180568213/10000000000) := cos_encl2 _ (8003/2048) (isub (-3615739109/5000000000) (-7180568213/10000000000) (imul_py (-1801511863/2500000000) (-7205998979/10000000000) pt232.1 hd8.1 (by norm_num)) (imul_nx (-12715383/5000000000) (12715383/5000000000) pt232.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3479945737/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6906983699/10000000000) := sin_encl2 _ (8003/2048) (iadd (-3479945737/5000000000) (-6906983699/10000000000) (imul_py (-3466730453/5000000000) (-6933414267/10000000000) pt232.2 hd8.1 (by norm_num)) (imul_nx (-3303821/1250000000) (3303821/1250000000) pt232.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3615739109/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7180568213/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3479945737/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6906983699/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1188236789/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2340651061/10000000000) := imul_px (-1188236789/5000000000) (-2340651061/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2287222293/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-225147067/1000000000) := imul_px (-2287222293/10000000000) (-225147067/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-212199399/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-295734209/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (232683453/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (57199993/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5176679/16777216) := rpow_mid 9 (by norm_num) rp262 rp263 h1 h2
  have hx9r : (62835679156490118011/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125701020844878783199/4096000000000000000) := imul_nn (62835679156490118011/2048000000000000000) (125701020844878783199/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2909013/524288) (2912939/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11371/2048) (1963/524288) (by norm_num) hx9
  have hc9r : (7420430591/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3735236019/5000000000) := cos_encl2 _ (11371/2048) (isub (7420430591/10000000000) (3735236019/5000000000) (imul_nn (372271261/500000000) (7445477409/10000000000) pt233.1 hd9.1 (by norm_num)) (imul_nx (-24994629/10000000000) (24994629/10000000000) pt233.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6703568987/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-415485537/625000000) := sin_encl2 _ (11371/2048) (iadd (-6703568987/10000000000) (-415485537/625000000) (imul_py (-3337846093/5000000000) (-6675645393/10000000000) pt233.2 hd9.1 (by norm_num)) (imul_px (-27876801/10000000000) (27876801/10000000000) pt233.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7420430591/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3735236019/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6703568987/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-415485537/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2270035163/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2305044873/10000000000) := imul_nn (2270035163/10000000000) (2305044873/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2068413783/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-406732959/2000000000) := imul_px (-2068413783/10000000000) (-406732959/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (572439971/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (206593457/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1137679971/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-177932987/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (611609/2097152) := rpow_mid 10 (by norm_num) rp264 rp265 h1 h2
  have hx10r : (26339501137257484601/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65864295292573704021/2048000000000000000) := imul_nn (26339501137257484601/819200000000000000) (65864295292573704021/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (772571/1048576) (780837/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1517/2048) (4133/1048576) (by norm_num) hx10
  have hc10r : (7353155221/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1851602301/2500000000) := cos_encl2 _ (1517/2048) (isub (7353155221/10000000000) (1851602301/2500000000) (imul_nn (7379753549/10000000000) (1844952719/2500000000) pt234.1 hd10.1 (by norm_num)) (imul_px (-3324791/1250000000) (3324791/1250000000) pt234.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3359536867/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1355460347/2000000000) := sin_encl2 _ (1517/2048) (iadd (3359536867/5000000000) (1355460347/2000000000) (imul_nn (1687040381/2500000000) (1349642789/2000000000) pt234.2 hd10.1 (by norm_num)) (imul_px (-2908779/1000000000) (2908779/1000000000) pt234.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7353155221/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1851602301/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3359536867/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1355460347/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (425050991/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2159989609/10000000000) := imul_nn (425050991/2000000000) (2159989609/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (970994377/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1976518029/10000000000) := imul_nn (970994377/5000000000) (1976518029/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1348847463/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2986363437/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (804308783/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (543426547/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4649565/16777216) := rpow_mid 11 (by norm_num) rp266 rp267 h1 h2
  have hx11r : (137148819075285636347/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137181190661573036967/4096000000000000000) := imul_nn (137148819075285636347/4096000000000000000) (137181190661573036967/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2168107/1048576) (2176725/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4243/2048) (4309/1048576) (by norm_num) hx11
  have hc11r : (-4838906193/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1191694469/2500000000) := cos_encl2 _ (4243/2048) (isub (-4838906193/10000000000) (-1191694469/2500000000) (imul_py (-600357789/1250000000) (-4802821757/10000000000) pt235.1 hd11.1 (by norm_num)) (imul_px (-36043881/10000000000) (36043881/10000000000) pt235.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8751307291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (175817099/200000000) := sin_encl2 _ (4243/2048) (iadd (8751307291/10000000000) (175817099/200000000) (imul_nn (877104409/1000000000) (8771118151/10000000000) pt235.2 hd11.1 (by norm_num)) (imul_nx (-19736799/10000000000) (19736799/10000000000) pt235.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4838906193/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1191694469/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8751307291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (175817099/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1341033511/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-261745327/2000000000) := imul_px (-1341033511/10000000000) (-261745327/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (2402685681/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2436259479/10000000000) := imul_nn (2402685681/10000000000) (2436259479/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (271332283/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (838818401/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (100218577/312500000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3523112573/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4438023/16777216) := rpow_mid 12 (by norm_num) rp268 rp269 h1 h2
  have hx12r : (284250956575791923633/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142159024527772779637/4096000000000000000) := imul_nn (284250956575791923633/8192000000000000000) (142159024527772779637/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3441813/1048576) (3450731/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6731/2048) (4459/1048576) (by norm_num) hx12
  have hc12r : (-9901163603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9888782851/10000000000) := cos_encl2 _ (6731/2048) (isub (-9901163603/10000000000) (-9888782851/10000000000) (imul_py (-9895017961/10000000000) (-9894928493/10000000000) pt236.1 hd12.1 (by norm_num)) (imul_nx (-3072821/5000000000) (3072821/5000000000) pt236.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1487283623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1403114737/10000000000) := sin_encl2 _ (6731/2048) (iadd (-1487283623/10000000000) (-1403114737/10000000000) (imul_py (-722602857/5000000000) (-722596323/5000000000) pt236.2 hd12.1 (by norm_num)) (imul_nx (-42077909/10000000000) (42077909/10000000000) pt236.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9901163603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9888782851/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1487283623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1403114737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-261912297/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1295288329/5000000000) := imul_px (-261912297/1000000000) (-1295288329/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-78685271/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-3675757/100000000) := imul_px (-78685271/2000000000) (-3675757/100000000) hp12 hs12 (by norm_num)
  have hS12 : (-252492311/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-57058741/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2813568109/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3155536873/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4251933/16777216) := rpow_mid 13 (by norm_num) rp270 rp271 h1 h2
  have hx13r : (293407121949275380209/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14673818779106815787/409600000000000000) := imul_nn (293407121949275380209/8192000000000000000) (14673818779106815787/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4614121/1048576) (4623383/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9021/2048) (4631/1048576) (by norm_num) hx13
  have hc13r : (-3069849691/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2985636863/10000000000) := cos_encl2 _ (9021/2048) (isub (-3069849691/10000000000) (-2985636863/10000000000) (imul_py (-1513879021/5000000000) (-23654129/78125000) pt237.1 hd13.1 (by norm_num)) (imul_nx (-42091649/10000000000) (42091649/10000000000) pt237.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2385997521/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4758576577/5000000000) := sin_encl2 _ (9021/2048) (iadd (-2385997521/2500000000) (-4758576577/5000000000) (imul_py (-4765309047/5000000000) (-1191315643/1250000000) pt237.2 hd13.1 (by norm_num)) (imul_nx (-1337199/1000000000) (1337199/1000000000) pt237.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3069849691/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2985636863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2385997521/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4758576577/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-389003611/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-749120403/10000000000) := imul_px (-389003611/5000000000) (-749120403/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-604695177/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1193965297/5000000000) := imul_px (-604695177/2500000000) (-1193965297/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2040468777/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1662060259/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (394787401/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (767606279/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1021651/4194304) := rpow_mid 14 (by norm_num) rp272 rp273 h1 h2
  have hx14r : (3773555087398895989/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18872228846251304971/512000000000000000) := imul_nn (3773555087398895989/102400000000000000) (18872228846251304971/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5699015/1048576) (5708345/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2785/512) (4665/1048576) (by norm_num) hx14
  have hc14r : (3306742833/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3340014677/5000000000) := cos_encl2 _ (2785/512) (isub (3306742833/5000000000) (3340014677/5000000000) (imul_nn (332336231/500000000) (1038561/1562500) pt238.1 hd14.1 (by norm_num)) (imul_nx (-16619477/5000000000) (16619477/5000000000) pt238.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3750430527/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3720822713/5000000000) := sin_encl2 _ (2785/512) (iadd (-3750430527/5000000000) (-3720822713/5000000000) (imul_py (-747129021/1000000000) (-747121627/1000000000) pt238.2 hd14.1 (by norm_num)) (imul_px (-7392711/2500000000) (7392711/2500000000) pt238.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3306742833/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3340014677/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3750430527/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3720822713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1594393617/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1627125423/10000000000) := imul_nn (1594393617/10000000000) (1627125423/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-365412817/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1794048187/10000000000) := imul_px (-365412817/2000000000) (-1794048187/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-11151879/250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-8733709/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-358069171/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-256610477/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1969235/8388608) := rpow_mid 15 (by norm_num) rp274 rp275 h1 h2
  have hx15r : (309776570554175490961/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605175171698857331/16000000000000000) := imul_nn (309776570554175490961/8192000000000000000) (605175171698857331/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (30253/262144) (32723/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (123/1024) (1235/262144) (by norm_num) hx15
  have hc15r : (9922190521/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2483397827/2500000000) := cos_encl2 _ (123/1024) (isub (9922190521/10000000000) (2483397827/2500000000) (imul_nn (4963917913/5000000000) (9927946003/10000000000) pt239.1 hd15.1 (by norm_num)) (imul_px (-1129061/2000000000) (1129061/2000000000) pt239.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1799219/15625000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1245057567/10000000000) := sin_encl2 _ (123/1024) (iadd (1799219/15625000) (1245057567/10000000000) (imul_nn (599136107/5000000000) (1198285513/10000000000) pt239.2 hd15.1 (by norm_num)) (imul_px (-23386027/5000000000) (23386027/5000000000) pt239.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9922190521/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2483397827/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1799219/15625000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1245057567/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2304733077/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (116596077/500000000) := imul_nn (2304733077/10000000000) (116596077/500000000) hp15 hc15 (by norm_num)
  have hi15 : (26747123/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (292278641/10000000000) := imul_nn (26747123/1000000000) (292278641/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1858657917/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (143561669/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-582402727/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-734163267/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3804765/16777216) := rpow_mid 16 (by norm_num) rp276 rp277 h1 h2
  have hx16r : (158579598262811687611/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39654257052666708321/1024000000000000000) := imul_nn (158579598262811687611/4096000000000000000) (39654257052666708321/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (8325/8192) (8403/8192) hx16r (by norm_num)
  have hd16 := dtrig _ (2091/2048) (39/8192) (by norm_num) hx16
  have hc16r : (5184518443/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1316440147/2500000000) := cos_encl2 _ (2091/2048) (isub (5184518443/10000000000) (1316440147/2500000000) (imul_nn (1306277477/2500000000) (5225169123/10000000000) pt240.1 hd16.1 (by norm_num)) (imul_px (-8118293/2000000000) (8118293/2000000000) pt240.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8501316899/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8551164891/10000000000) := sin_encl2 _ (2091/2048) (iadd (8501316899/10000000000) (8551164891/10000000000) (imul_nn (8526192583/10000000000) (8526289207/10000000000) pt240.2 hd16.1 (by norm_num)) (imul_px (-6218921/2500000000) (6218921/2500000000) pt240.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5184518443/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1316440147/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8501316899/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8551164891/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (36346467/312500000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1194177961/10000000000) := imul_nn (36346467/312500000) (1194177961/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (953586221/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1939247423/10000000000) := imul_nn (953586221/5000000000) (1939247423/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (3021744861/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (698232933/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (185591747/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (301271039/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1841653/8388608) := rpow_mid 17 (by norm_num) rp278 rp279 h1 h2
  have hx17r : (81023526909956769229/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162085302200163263199/4096000000000000000) := imul_nn (81023526909956769229/2048000000000000000) (162085302200163263199/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (976669/524288) (981731/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3825/2048) (2531/524288) (by norm_num) hx17
  have hc17r : (-118861567/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-287917877/1000000000) := cos_encl2 _ (3825/2048) (isub (-118861567/400000000) (-287917877/1000000000) (imul_py (-2925376017/10000000000) (-365667741/1250000000) pt241.1 hd17.1 (by norm_num)) (imul_px (-23081579/5000000000) (23081579/5000000000) pt241.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4774153263/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1197082807/1250000000) := sin_encl2 _ (3825/2048) (iadd (4774153263/5000000000) (1197082807/1250000000) (imul_nn (9562428777/10000000000) (1912508041/2000000000) pt241.2 hd17.1 (by norm_num)) (imul_nx (-14122251/10000000000) (14122251/10000000000) pt241.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-118861567/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-287917877/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4774153263/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1197082807/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-652378087/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-625143059/10000000000) := imul_px (-652378087/10000000000) (-625143059/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2073180593/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (84099241/400000000) := imul_nn (2073180593/10000000000) (84099241/400000000) hp17 hs17 (by norm_num)
  have hS17 : (1184683387/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1433010803/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2815547581/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3307565181/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (446543/2097152) := rpow_mid 18 (by norm_num) rp280 rp281 h1 h2
  have hx18r : (41329064469674071073/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8267763894876645277/204800000000000000) := imul_nn (41329064469674071073/1024000000000000000) (8267763894876645277/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (43601/16384) (43759/16384) hx18r (by norm_num)
  have hd18 := dtrig _ (1365/512) (79/16384) (by norm_num) hx18
  have hc18r : (-557022709/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8868106833/10000000000) := cos_encl2 _ (1365/512) (isub (-557022709/625000000) (-8868106833/10000000000) (imul_py (-8890286763/10000000000) (-4445091707/5000000000) pt242.1 hd18.1 (by norm_num)) (imul_px (-22076581/10000000000) (22076581/10000000000) pt242.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (2267797487/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (577672771/1250000000) := sin_encl2 _ (1365/512) (iadd (2267797487/5000000000) (577672771/1250000000) (imul_nn (2289230979/5000000000) (286157199/625000000) pt242.2 hd18.1 (by norm_num)) (imul_nx (-5358373/1250000000) (5358373/1250000000) pt242.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-557022709/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8868106833/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (2267797487/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (577672771/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1897694333/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1867068453/10000000000) := imul_px (-1897694333/10000000000) (-1867068453/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (38196501/400000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (984023027/10000000000) := imul_nn (38196501/400000000) (984023027/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (471672441/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (998953153/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1885230053/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (268224263/625000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3470461/16777216) := rpow_mid 19 (by norm_num) rp282 rp283 h1 h2
  have hx19r : (336817319265720596109/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21056051194898015653/512000000000000000) := imul_nn (336817319265720596109/8192000000000000000) (21056051194898015653/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1790863/524288) (1796209/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3503/1024) (2673/524288) (by norm_num) hx19
  have hc19r : (-4813263057/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4799145051/5000000000) := cos_encl2 _ (3503/1024) (isub (-4813263057/5000000000) (-4799145051/5000000000) (imul_py (-9612470573/10000000000) (-9612345643/10000000000) pt243.1 hd19.1 (by norm_num)) (imul_nx (-14055541/10000000000) (14055541/10000000000) pt243.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2805891691/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-676960129/2500000000) := sin_encl2 _ (3503/1024) (iadd (-2805891691/10000000000) (-676960129/2500000000) (imul_py (-2756884019/10000000000) (-689212047/2500000000) pt243.2 hd19.1 (by norm_num)) (imul_nx (-6125959/1250000000) (6125959/1250000000) pt243.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4813263057/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4799145051/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2805891691/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-676960129/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1991300789/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1962752111/10000000000) := imul_px (-1991300789/10000000000) (-1962752111/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-145103599/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-553725677/10000000000) := imul_px (-145103599/2500000000) (-553725677/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-379907087/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-481899479/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (319004571/1000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3737862531/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3376493/16777216) := rpow_mid 20 (by norm_num) rp284 rp285 h1 h2
  have hx20r : (342684810504006828159/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171382847637801530383/4096000000000000000) := imul_nn (342684810504006828159/8192000000000000000) (171382847637801530383/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4333267/1048576) (4344109/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4237/1024) (5421/1048576) (by norm_num) hx20
  have hc20r : (-2739585343/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-337019409/625000000) := cos_encl2 _ (4237/1024) (isub (-2739585343/5000000000) (-337019409/625000000) (imul_py (-5435776937/10000000000) (-5435704293/10000000000) pt244.1 hd20.1 (by norm_num)) (imul_nx (-43393749/10000000000) (43393749/10000000000) pt244.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1052711353/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8365374149/10000000000) := sin_encl2 _ (4237/1024) (iadd (-1052711353/1250000000) (-8365374149/10000000000) (imul_py (-2098397143/2500000000) (-8393476401/10000000000) pt244.2 hd20.1 (by norm_num)) (imul_nx (-7025563/2500000000) (7025563/2500000000) pt244.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2739585343/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-337019409/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1052711353/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8365374149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-551354333/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-107260087/1000000000) := imul_px (-551354333/5000000000) (-107260087/1000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1694904573/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-51999437/312500000) := imul_px (-1694904573/10000000000) (-51999437/312500000) hp20 hs20 (by norm_num)
  have hS20 : (-1311168507/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-509099957/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1495141137/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2073880547/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3289473/16777216) := rpow_mid 21 (by norm_num) rp286 rp287 h1 h2
  have hx21r : (348265966173512324071/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1088588025873566393/25600000000000000) := imul_nn (348265966173512324071/8192000000000000000) (1088588025873566393/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5047655/1048576) (5058201/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9869/2048) (5273/1048576) (by norm_num) hx21
  have hc21r : (1012561003/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (139072443/1250000000) := cos_encl2 _ (9869/2048) (isub (1012561003/10000000000) (139072443/1250000000) (imul_nn (212512711/2000000000) (33205531/312500000) pt93.1 hd21.1 (by norm_num)) (imul_nx (-6250319/1250000000) (6250319/1250000000) pt93.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-497436483/500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4968958559/5000000000) := sin_encl2 _ (9869/2048) (iadd (-497436483/500000000) (-4968958559/5000000000) (imul_py (-2485846563/2500000000) (-4971630263/5000000000) pt93.2 hd21.1 (by norm_num)) (imul_px (-333963/625000000) (333963/625000000) pt93.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1012561003/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (139072443/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-497436483/500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4968958559/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (39236659/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (109070551/5000000000) := imul_nn (39236659/2000000000) (109070551/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1950626231/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-481366883/2500000000) := imul_px (-1950626231/10000000000) (-481366883/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-2426153719/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-909129363/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-227742547/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (29682603/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3170077/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3208591/16777216) := rpow_mid 22 (by norm_num) rp288 rp289 h1 h2
  have hx22r : (353587437282003254843/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176835447714227216517/4096000000000000000) := imul_nn (353587437282003254843/8192000000000000000) (176835447714227216517/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5728803/1048576) (5739997/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (175/32) (5597/1048576) (by norm_num) hx22
  have hc22r : (6823871249/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6901615497/10000000000) := cos_encl2 _ (175/32) (isub (6823871249/10000000000) (6901615497/10000000000) (imul_nn (686269449/1000000000) (107231129/156250000) pt245.1 hd22.1 (by norm_num)) (imul_nx (-38823241/10000000000) (38823241/10000000000) pt245.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-228437919/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7236646531/10000000000) := sin_encl2 _ (175/32) (iadd (-228437919/312500000) (-7236646531/10000000000) (imul_py (-7273381777/10000000000) (-3636639081/5000000000) pt245.2 hd22.1 (by norm_num)) (imul_px (-36631631/10000000000) (36631631/10000000000) pt245.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6823871249/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6901615497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-228437919/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7236646531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (257875887/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (659956377/5000000000) := imul_nn (257875887/2000000000) (659956377/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-873761/6250000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1367373867/10000000000) := imul_px (-873761/6250000) (-1367373867/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-284193571/2500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-124586493/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-926751347/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-304740213/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1547509/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (783291/4194304) := rpow_mid 23 (by norm_num) rp290 rp291 h1 h2
  have hx23r : (179336159427121706273/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179378488599142058823/4096000000000000000) := imul_nn (179336159427121706273/4096000000000000000) (179378488599142058823/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1594917/262144) (1597659/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12471/2048) (1371/262144) (by norm_num) hx23
  have hc23r : (9802529311/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9822811207/10000000000) := cos_encl2 _ (12471/2048) (isub (9802529311/10000000000) (9822811207/10000000000) (imul_nn (4906301579/5000000000) (122659217/125000000) pt246.1 hd23.1 (by norm_num)) (imul_nx (-10073847/10000000000) (10073847/10000000000) pt246.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1977504309/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1874837713/10000000000) := sin_encl2 _ (12471/2048) (iadd (-1977504309/10000000000) (-1874837713/10000000000) (imul_py (-1926184183/10000000000) (-1926157839/10000000000) pt246.2 hd23.1 (by norm_num)) (imul_px (-25660063/5000000000) (25660063/5000000000) pt246.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9802529311/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9822811207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1977504309/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1874837713/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (361669119/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (917210533/5000000000) := imul_nn (361669119/2000000000) (917210533/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-369301159/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-345865277/10000000000) := imul_px (-369301159/10000000000) (-345865277/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (671571311/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (668037547/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2222803853/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1564826129/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3024819/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3062609/16777216) := rpow_mid 24 (by norm_num) rp292 rp293 h1 h2
  have hx24r : (363540755707223791391/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181813281580426959187/4096000000000000000) := imul_nn (363540755707223791391/8192000000000000000) (181813281580426959187/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (414251/1048576) (425429/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (205/512) (5589/1048576) (by norm_num) hx24
  have hc24r : (2297045437/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (461493179/500000000) := cos_encl2 _ (205/512) (isub (2297045437/2500000000) (461493179/500000000) (imul_nn (1151119657/1250000000) (1151136009/1250000000) pt247.1 hd24.1 (by norm_num)) (imul_px (-5193877/2500000000) (5193877/2500000000) pt247.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1924320211/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3946866251/10000000000) := sin_encl2 _ (205/512) (iadd (1924320211/5000000000) (3946866251/10000000000) (imul_nn (974431413/2500000000) (3897781021/10000000000) pt247.2 hd24.1 (by norm_num)) (imul_px (-4908523/1000000000) (4908523/1000000000) pt247.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (2297045437/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (461493179/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1924320211/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (3946866251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1656567259/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1684872107/10000000000) := imul_nn (1656567259/10000000000) (1684872107/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (138776787/2000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (180120887/2500000000) := imul_nn (138776787/2000000000) (180120887/2500000000) hp24 hs24 (by norm_num)
  have hS24 : (232813857/1000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3020947201/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-764459959/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-844342581/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-702134213/5000000000) (-268281593/2500000000) hM hS24 (by norm_num)
  have e2 := imul_px (-4270897441/2000000000) (-736886537/625000000) hT hI24 (by norm_num)
  have e3 := icmul (4969701777/1250000000) (5054616321/1250000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (3399771717/2000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (6893404901/2500000000) := iadd (3399771717/2000000000) (6893404901/2500000000) (iadd (-22758755631/10000000000) (-3215827741/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8127383397/2500000000) (42193693463/10000000000) hT hS24 (by norm_num)
  have f2 := imul_nx (194594579/5000000000) (710708869/10000000000) hM hI24 (by norm_num)
  have f3 := icmul (416330361/250000000) (540362661/312500000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (14507219567/10000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (5030257973/2000000000) := isub (14507219567/10000000000) (5030257973/2000000000) (isub (31798824719/10000000000) (8360900861/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (137/256) ≤ σ ∧ σ ≤ (69/128) := ⟨h1, h2⟩
  have h2s : (9/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-783202269/10000000000) (-76357397/1000000000) hM hr24 (by norm_num)
  have u2 := imul_nn (9689218409/10000000000) (5031511633/5000000000) hT hi24 (by norm_num)
  have hY := iadd (445300807/500000000) (581215581/625000000) u1 u2 (by norm_num)
  have v1 := imul_nn (11565941487/5000000000) (941307113/400000000) hT hr24 (by norm_num)
  have v2 := imul_py (-13396491/400000000) (-159918563/5000000000) hM hi24 (by norm_num)
  have hYI := isub (234517201/100000000) (238675901/100000000) v1 v2 (by norm_num)
  have hm := imul_py (-125289917/500000000) (-2466735839/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-976644072831/5000000000) (-122020532051/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (1963651657/2000000000) (5455875397/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-82276017839/2500000000) (-161708174657/5000000000) hw hr24 (by norm_num)
  have g2 := imul_nn (681273169/10000000000) (786173693/10000000000) hwi hi24 (by norm_num)
  have hZ := iadd (-328422798187/10000000000) (-322630175621/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1626460521/10000000000) (229811307/1250000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-70365598673/5000000000) (-8466808693/625000000) hw hi24 (by norm_num)
  have hZI := isub (137095399609/10000000000) (71284843901/5000000000) g3 g4 (by norm_num)
  have hPR2 : (5604388499/5000000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (22000367869/10000000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (304945021/1000000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (6960231727/5000000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5604388499/5000000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (304945021/1000000000)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 24 σ t (137/256) (69/128) (57209/4096) (3062609/16777216) (5604388499/5000000000) (304945021/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (137/256)) (h3 : (57209/4096) ≤ t) (h4 : t ≤ (114445/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57209/4096) ≤ t ∧ t ≤ (114445/8192) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-119/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11577685/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp159 rp160 h1 h2
  have hx2r : (19827128526300315963/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (7932722907928464713/819200000000000000) := imul_nn (19827128526300315963/2048000000000000000) (7932722907928464713/819200000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3563091/1048576) (3565997/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3481/1024) (1453/1048576) (by norm_num) hx2
  have hc2r : (-9673010733/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4832967569/5000000000) := cos_encl2 _ (3481/1024) (isub (-9673010733/10000000000) (-4832967569/5000000000) (imul_py (-4834738789/5000000000) (-9669468293/10000000000) pt294.1 hd2.1 (by norm_num)) (imul_nx (-706631/2000000000) (706631/2000000000) pt294.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-640786159/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2536344413/10000000000) := sin_encl2 _ (3481/1024) (iadd (-640786159/2500000000) (-2536344413/10000000000) (imul_py (-2549745749/10000000000) (-25497433/100000000) pt294.2 hd2.1 (by norm_num)) (imul_nx (-13398887/10000000000) (13398887/10000000000) pt294.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9673010733/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4832967569/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-640786159/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2536344413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6693289009/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6670305267/10000000000) := imul_px (-6693289009/10000000000) (-6670305267/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1773580977/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-350058039/2000000000) := imul_px (-1773580977/10000000000) (-350058039/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3306710991/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3329694733/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1773580977/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-350058039/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (582459/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp162 rp163 h1 h2
  have hx3r : (31425255211180293101/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (25146136675344718111/1638400000000000000) := imul_nn (31425255211180293101/2048000000000000000) (25146136675344718111/1638400000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (22757/8192) (22787/8192) hx3r (by norm_num)
  have hd3 := dtrig _ (5693/2048) (15/8192) (by norm_num) hx3
  have hc3r : (-9359066903/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9346088627/10000000000) := cos_encl2 _ (5693/2048) (isub (-9359066903/10000000000) (-9346088627/10000000000) (imul_py (-1870517121/2000000000) (-374102797/400000000) pt295.1 hd3.1 (by norm_num)) (imul_px (-3240649/5000000000) (3240649/5000000000) pt295.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3522521849/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (444597247/1250000000) := sin_encl2 _ (5693/2048) (iadd (3522521849/10000000000) (444597247/1250000000) (imul_nn (707929389/2000000000) (44245661/125000000) pt295.2 hd3.1 (by norm_num)) (imul_nx (-2140637/1250000000) (2140637/1250000000) pt295.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9359066903/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9346088627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3522521849/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (444597247/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-326318749/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5191529689/10000000000) := imul_px (-326318749/625000000) (-5191529689/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1956677011/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (992101757/5000000000) := imul_nn (1956677011/10000000000) (992101757/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1914388993/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-465458739/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (91548017/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (233913319/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7989573/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp165 rp166 h1 h2
  have hx4r : (39654257052627234111/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1586544581584676671/81920000000000000) := imul_nn (39654257052627234111/2048000000000000000) (1586544581584676671/81920000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (537737/1048576) (542583/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1055/2048) (2423/1048576) (by norm_num) hx4
  have hc4r : (8690846507/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1089204721/1250000000) := cos_encl2 _ (1055/2048) (isub (8690846507/10000000000) (1089204721/1250000000) (imul_nn (217555763/250000000) (1740450751/2000000000) pt296.1 hd4.1 (by norm_num)) (imul_px (-11384013/10000000000) (11384013/10000000000) pt296.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2453208193/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (309165441/625000000) := sin_encl2 _ (1055/2048) (iadd (2453208193/5000000000) (309165441/625000000) (imul_nn (615815643/1250000000) (2463269149/5000000000) pt296.2 hd4.1 (by norm_num)) (imul_px (-10054379/5000000000) (10054379/5000000000) pt296.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8690846507/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1089204721/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2453208193/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (309165441/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (413871721/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2086052667/5000000000) := imul_nn (413871721/1000000000) (2086052667/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (7301601/31250000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (47369269/200000000) := imul_nn (7301601/31250000) (47369269/200000000) hp4 hs4 (by norm_num)
  have hS4 : (2224328217/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1155135189/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1259804177/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2602376769/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3545125/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp168 rp169 h1 h2
  have hx5r : (92074333532389050903/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (3683842437772448611/163840000000000000) := imul_nn (92074333532389050903/4096000000000000000) (3683842437772448611/163840000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3805835/1048576) (3811701/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7439/2048) (2933/1048576) (by norm_num) hx5
  have hc5r : (-4416532673/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8806666731/10000000000) := cos_encl2 _ (7439/2048) (isub (-4416532673/5000000000) (-8806666731/10000000000) (imul_py (-8819883291/10000000000) (-4409924393/5000000000) pt297.1 hd5.1 (by norm_num)) (imul_nx (-2636411/2000000000) (2636411/2000000000) pt297.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2368691397/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4688023693/10000000000) := sin_encl2 _ (7439/2048) (iadd (-2368691397/5000000000) (-4688023693/10000000000) (imul_py (-2356356231/5000000000) (-188507761/400000000) pt297.2 hd5.1 (by norm_num)) (imul_nx (-6167583/2500000000) (6167583/2500000000) pt297.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4416532673/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8806666731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2368691397/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4688023693/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-375650317/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1860900783/5000000000) := imul_px (-375650317/1000000000) (-1860900783/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1007350947/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-495303571/2500000000) := imul_px (-1007350947/5000000000) (-495303571/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-1532174953/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-352882797/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (25245323/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (124232497/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6431129/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp171 rp172 h1 h2
  have hx6r : (102504767475014365289/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (8202316498236264421/327680000000000000) := imul_nn (102504767475014365289/4096000000000000000) (8202316498236264421/327680000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3238013/524288) (3241347/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12655/2048) (1667/524288) (by norm_num) hx6
  have hc6r : (9942632557/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9949283503/10000000000) := cos_encl2 _ (12655/2048) (isub (9942632557/10000000000) (9949283503/10000000000) (imul_nn (2486483223/2500000000) (155405987/156250000) pt298.1 hd6.1 (by norm_num)) (imul_nx (-660067/2000000000) (660067/2000000000) pt298.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-106961163/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-251589719/2500000000) := sin_encl2 _ (12655/2048) (iadd (-106961163/1000000000) (-251589719/2500000000) (imul_py (-1037987877/10000000000) (-1037982629/10000000000) pt298.2 hd6.1 (by norm_num)) (imul_px (-31623753/10000000000) (31623753/10000000000) pt298.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9942632557/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9949283503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-106961163/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-251589719/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3811261211/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (960150131/2500000000) := imul_nn (3811261211/10000000000) (960150131/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-51611141/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-96440669/2500000000) := imul_px (-51611141/1250000000) (-96440669/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1139543129/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (303633667/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23004333/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (235399809/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (185059/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp174 rp175 h1 h2
  have hx7r : (111323573717251968211/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (11134984350436863339/409600000000000000) := imul_nn (111323573717251968211/4096000000000000000) (11134984350436863339/409600000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1072621/524288) (1076243/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4197/2048) (1811/524288) (by norm_num) hx7
  have hc7r : (-463532211/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2286985093/5000000000) := cos_encl2 _ (4197/2048) (isub (-463532211/1000000000) (-2286985093/5000000000) (imul_py (-1151164971/2500000000) (-1151158103/2500000000) pt299.1 hd7.1 (by norm_num)) (imul_px (-15331113/5000000000) (15331113/5000000000) pt299.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1107601883/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2223169733/2500000000) := sin_encl2 _ (4197/2048) (iadd (1107601883/1250000000) (2223169733/2500000000) (imul_nn (8876720519/10000000000) (8876773477/10000000000) pt299.2 hd7.1 (by norm_num)) (imul_nx (-3181091/2000000000) (3181091/2000000000) pt299.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-463532211/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2286985093/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1107601883/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2223169733/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-206078057/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-201810443/1250000000) := imul_px (-206078057/1250000000) (-201810443/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (1563809943/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3162819673/10000000000) := imul_nn (1563809943/5000000000) (3162819673/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (315230901/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (12727903/156250000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1609818609/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1699109741/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5513475/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp177 rp178 h1 h2
  have hx8r : (118962771157908247309/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (47596337447530160303/1638400000000000000) := imul_nn (118962771157908247309/4096000000000000000) (47596337447530160303/1638400000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4100877/1048576) (4108531/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8017/2048) (3827/1048576) (by norm_num) hx8
  have hc8r : (-7183967073/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7132950743/10000000000) := cos_encl2 _ (8017/2048) (isub (-7183967073/10000000000) (-7132950743/10000000000) (imul_py (-7158482747/10000000000) (-7158435069/10000000000) pt300.1 hd8.1 (by norm_num)) (imul_nx (-12742163/5000000000) (12742163/5000000000) pt300.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-700868501/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6956385707/10000000000) := sin_encl2 _ (8017/2048) (iadd (-700868501/1000000000) (-6956385707/10000000000) (imul_py (-1745639653/2500000000) (-1396502421/2000000000) pt300.2 hd8.1 (by norm_num)) (imul_nx (-13063199/5000000000) (13063199/5000000000) pt300.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7183967073/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7132950743/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-700868501/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6956385707/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-595028809/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-146505779/625000000) := imul_px (-595028809/2500000000) (-146505779/625000000) hp8 hc8 (by norm_num)
  have hi8 : (-464408531/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1143034061/5000000000) := imul_px (-464408531/2000000000) (-1143034061/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-874826717/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-95594167/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (897594563/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3475473/31250000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2588337/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp180 rp181 h1 h2
  have hx9r : (31425255211193565589/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (50292273350669133679/1638400000000000000) := imul_nn (31425255211193565589/1024000000000000000) (50292273350669133679/1638400000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (22757/4096) (22787/4096) hx9r (by norm_num)
  have hd9 := dtrig _ (5693/1024) (15/4096) (by norm_num) hx9
  have hc9r : (7469874487/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7518418257/10000000000) := cos_encl2 _ (5693/1024) (isub (7469874487/10000000000) (7518418257/10000000000) (imul_nn (1498824249/2000000000) (7494171499/10000000000) pt301.1 hd9.1 (by norm_num)) (imul_nx (-12123379/5000000000) (12123379/5000000000) pt301.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6648425789/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3296746219/5000000000) := sin_encl2 _ (5693/1024) (iadd (-6648425789/10000000000) (-3296746219/5000000000) (imul_py (-6620981313/10000000000) (-3310468457/5000000000) pt301.2 hd9.1 (by norm_num)) (imul_px (-6861119/2500000000) (6861119/2500000000) pt301.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7469874487/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7518418257/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6648425789/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3296746219/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2304858269/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2339835451/10000000000) := imul_nn (2304858269/10000000000) (2339835451/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2069081797/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-406889449/2000000000) := imul_px (-2069081797/10000000000) (-406889449/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (111040967/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (810328779/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-585743617/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-184459177/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4892867/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp183 rp184 h1 h2
  have hx10r : (13172859058504282999/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (26351935096780567941/819200000000000000) := imul_nn (13172859058504282999/409600000000000000) (26351935096780567941/819200000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (390135/524288) (394249/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (383/512) (2057/524288) (by norm_num) hx10
  have hc10r : (7303444157/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1839218847/2500000000) := cos_encl2 _ (383/512) (isub (7303444157/10000000000) (1839218847/2500000000) (imul_nn (7330131563/10000000000) (3665093991/5000000000) pt302.1 hd10.1 (by norm_num)) (imul_px (-13343703/5000000000) (13343703/5000000000) pt302.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3386636039/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1707710797/2500000000) := sin_encl2 _ (383/512) (iadd (3386636039/5000000000) (1707710797/2500000000) (imul_nn (212563483/312500000) (680208381/1000000000) pt302.2 hd10.1 (by norm_num)) (imul_px (-14379689/5000000000) (14379689/5000000000) pt302.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7303444157/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1839218847/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3386636039/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1707710797/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2129958921/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (432985723/2000000000) := imul_nn (2129958921/10000000000) (432985723/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1975340809/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (16081053/80000000) := imul_nn (1975340809/10000000000) (16081053/80000000) hp10 hs10 (by norm_num)
  have hS10 : (671290939/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1487628697/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32154143/400000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (54391787/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (581195/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp186 rp187 h1 h2
  have hx11r : (68590595330734200853/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (54885424899102330807/1638400000000000000) := imul_nn (68590595330734200853/2048000000000000000) (54885424899102330807/1638400000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1088197/524288) (1092411/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4259/2048) (2107/524288) (by norm_num) hx11
  have hc11r : (-2453168381/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1209025677/2500000000) := cos_encl2 _ (4259/2048) (isub (-2453168381/5000000000) (-1209025677/2500000000) (imul_py (-1217809851/2500000000) (-2435600033/5000000000) pt303.1 hd11.1 (by norm_num)) (imul_px (-17548679/5000000000) (17548679/5000000000) pt303.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2178420379/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2188226239/2500000000) := sin_encl2 _ (4259/2048) (iadd (2178420379/2500000000) (2188226239/2500000000) (imul_nn (8733257973/10000000000) (8733328499/10000000000) pt303.2 hd11.1 (by norm_num)) (imul_nx (-19576457/10000000000) (19576457/10000000000) pt303.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2453168381/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1209025677/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2178420379/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2188226239/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-171564619/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1340255123/10000000000) := imul_px (-171564619/1250000000) (-1340255123/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2414869369/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (244857029/1000000000) := imul_nn (2414869369/10000000000) (244857029/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (328161701/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1635002271/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (25146273/78125000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (353640603/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2219009/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp189 rp190 h1 h2
  have hx12r : (142159024527668087167/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (56877028307017971877/1638400000000000000) := imul_nn (142159024527668087167/4096000000000000000) (56877028307017971877/1638400000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3450633/1048576) (3459319/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1687/512) (4343/1048576) (by norm_num) hx12
  have hc12r : (-4944503307/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-617266897/625000000) := cos_encl2 _ (1687/512) (isub (-4944503307/5000000000) (-617266897/625000000) (imul_py (-9882680867/10000000000) (-9882596099/10000000000) pt304.1 hd12.1 (by norm_num)) (imul_nx (-6325747/10000000000) (6325747/10000000000) pt304.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-392055881/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-92896631/625000000) := sin_encl2 _ (1687/512) (iadd (-392055881/2500000000) (-92896631/625000000) (imul_py (-1527291361/10000000000) (-1527278259/10000000000) pt304.2 hd12.1 (by norm_num)) (imul_nx (-40932163/10000000000) (40932163/10000000000) pt304.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4944503307/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-617266897/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-392055881/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-92896631/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1320711199/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1306267547/5000000000) := imul_px (-1320711199/5000000000) (-1306267547/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-418883403/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-39317791/1000000000) := imul_px (-418883403/10000000000) (-39317791/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-664387797/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-977532823/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2799839541/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (78580703/250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (531491/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp192 rp193 h1 h2
  have hx13r : (146738187790963408191/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (5870912584295756027/163840000000000000) := imul_nn (146738187790963408191/4096000000000000000) (5870912584295756027/163840000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4622985/1048576) (4631927/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4519/1024) (4471/1048576) (by norm_num) hx13
  have hc13r : (-1494643109/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-581554621/2000000000) := cos_encl2 _ (4519/1024) (isub (-1494643109/5000000000) (-581554621/2000000000) (imul_py (-368567883/1250000000) (-2948516259/10000000000) pt305.1 hd13.1 (by norm_num)) (imul_nx (-20371577/5000000000) (20371577/5000000000) pt305.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-597999653/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9542763129/10000000000) := sin_encl2 _ (4519/1024) (iadd (-597999653/625000000) (-9542763129/10000000000) (imul_py (-477771111/500000000) (-9555335357/10000000000) pt305.2 hd13.1 (by norm_num)) (imul_nx (-3143057/2500000000) (3143057/2500000000) pt305.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1494643109/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-581554621/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-597999653/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9542763129/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-765218377/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-368465241/5000000000) := imul_px (-765218377/10000000000) (-368465241/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1224641043/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-241846691/1000000000) := imul_px (-1224641043/5000000000) (-241846691/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2093993971/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-342892661/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (70111491/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (72476121/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4086599/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp195 rp196 h1 h2
  have hx14r : (1887222884623820411/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (7550672902198012891/204800000000000000) := imul_nn (1887222884623820411/51200000000000000) (7550672902198012891/204800000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2854163/524288) (2858733/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5579/1024) (2285/524288) (by norm_num) hx14
  have hc14r : (3339914259/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1686126167/2500000000) := cos_encl2 _ (5579/1024) (isub (3339914259/5000000000) (1686126167/2500000000) (imul_nn (3356067359/5000000000) (1678049617/2500000000) pt306.1 hd14.1 (by norm_num)) (imul_nx (-161531/50000000) (161531/50000000) pt306.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7441837057/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3691629609/5000000000) := sin_encl2 _ (5579/1024) (iadd (-7441837057/10000000000) (-3691629609/5000000000) (imul_py (-3706291669/5000000000) (-7412512937/10000000000) pt306.2 hd14.1 (by norm_num)) (imul_px (-29253719/10000000000) (29253719/10000000000) pt306.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3339914259/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1686126167/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7441837057/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3691629609/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (101692157/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1659853611/10000000000) := imul_nn (101692157/625000000) (1659853611/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-915735159/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-44960409/250000000) := imul_px (-915735159/5000000000) (-44960409/250000000) hp14 hs14 (by norm_num)
  have hS14 : (-466919459/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-27304847/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1480912863/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-21473103/200000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3938465/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp198 rp199 h1 h2
  have hx15r : (154924843954802612639/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (242127191613472451/6400000000000000) := imul_nn (154924843954802612639/4096000000000000000) (242127191613472451/6400000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (130371/1048576) (139965/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (33/256) (4797/1048576) (by norm_num) hx15
  have hc15r : (7928837/8000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4961455867/5000000000) := cos_encl2 _ (33/256) (isub (7928837/8000000) (4961455867/5000000000) (imul_nn (77475993/78125000) (61981443/62500000) pt307.1 hd15.1 (by norm_num)) (imul_px (-2940427/5000000000) (2940427/5000000000) pt307.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (6200569/50000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1330863637/10000000000) := sin_encl2 _ (33/256) (iadd (6200569/50000000) (1330863637/10000000000) (imul_nn (160685249/1250000000) (257099089/2000000000) pt307.2 hd15.1 (by norm_num)) (imul_px (-354439/78125000) (354439/78125000) pt307.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (7928837/8000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4961455867/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (6200569/50000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1330863637/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (581656527/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1177093429/5000000000) := imul_nn (581656527/2500000000) (1177093429/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (58223543/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (157872093/5000000000) := imul_nn (58223543/2000000000) (157872093/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1859706649/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (574894291/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-297448787/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-189477741/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (475595/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp201 rp202 h1 h2
  have hx16r : (79308514105280955989/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (15865445815841708241/409600000000000000) := imul_nn (79308514105280955989/2048000000000000000) (15865445815841708241/409600000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (537737/524288) (542583/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1055/1024) (2423/524288) (by norm_num) hx16
  have hc16r : (5106162499/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1296367677/2500000000) := cos_encl2 _ (1055/1024) (isub (5106162499/10000000000) (1296367677/2500000000) (imul_nn (2572894563/5000000000) (5145844081/10000000000) pt308.1 hd16.1 (by norm_num)) (imul_px (-39626627/10000000000) (39626627/10000000000) pt308.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8550524163/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2149544707/2500000000) := sin_encl2 _ (1055/1024) (iadd (8550524163/10000000000) (2149544707/2500000000) (imul_nn (8574305711/10000000000) (53589983/62500000) pt308.2 hd16.1 (by norm_num)) (imul_px (-5945387/2500000000) (5945387/2500000000) pt308.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5106162499/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1296367677/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8550524163/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2149544707/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (578991259/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (18574611/156250000) := imul_nn (578991259/5000000000) (18574611/156250000) hp16 hc16 (by norm_num)
  have hi16 : (121193723/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1971142353/10000000000) := imul_nn (121193723/625000000) (1971142353/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (3017689167/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (872088067/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (37465221/500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1213231389/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3683301/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp204 rp205 h1 h2
  have hx17r : (40521325550014571171/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (64849420232123213679/1638400000000000000) := imul_nn (40521325550014571171/1024000000000000000) (64849420232123213679/1638400000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (981501/524288) (986627/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (961/512) (2563/524288) (by norm_num) hx17
  have hc17r : (-61211519/200000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-593463137/2000000000) := cos_encl2 _ (961/512) (isub (-61211519/200000000) (-593463137/2000000000) (imul_py (-120558553/400000000) (-301392781/1000000000) pt309.1 hd17.1 (by norm_num)) (imul_px (-372897/80000000) (372897/80000000) pt309.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4760070779/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4774861613/5000000000) := sin_encl2 _ (961/512) (iadd (4760070779/5000000000) (4774861613/5000000000) (imul_nn (381395017/400000000) (9534989359/10000000000) pt309.2 hd17.1 (by norm_num)) (imul_nx (-14733867/10000000000) (14733867/10000000000) pt309.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-61211519/200000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-593463137/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4760070779/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4774861613/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-339701497/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-40715623/625000000) := imul_px (-339701497/5000000000) (-40715623/625000000) hp17 hc17 (by norm_num)
  have hi17 : (522517367/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2119898559/10000000000) := imul_nn (522517367/2500000000) (2119898559/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2338286173/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (28369023/100000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (44365217/156250000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (833282487/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3572339/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp207 rp208 h1 h2
  have hx18r : (20669409737178483727/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3307885958325290317/81920000000000000) := imul_nn (20669409737178483727/512000000000000000) (3307885958325290317/81920000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1400281/524288) (1405479/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (685/256) (2599/524288) (by norm_num) hx18
  have hc18r : (-1119604919/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-445609963/500000000) := cos_encl2 _ (685/256) (isub (-1119604919/1250000000) (-445609963/500000000) (imul_py (-2233643549/2500000000) (-279202013/312500000) pt310.1 hd18.1 (by norm_num)) (imul_px (-5566289/2500000000) (5566289/2500000000) pt310.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (2223566693/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2267884751/5000000000) := sin_encl2 _ (685/256) (iadd (2223566693/5000000000) (2267884751/5000000000) (imul_nn (89828477/200000000) (2245739519/5000000000) pt310.2 hd18.1 (by norm_num)) (imul_nx (-1384077/312500000) (1384077/312500000) pt310.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1119604919/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-445609963/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (2223566693/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2267884751/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1928819337/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-948828369/5000000000) := imul_px (-1928819337/10000000000) (-948828369/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (236729801/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (976759723/10000000000) := imul_nn (236729801/2500000000) (976759723/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (102366709/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (469622781/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (946573273/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4309889671/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (433807/2097152) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (219413/1048576) := rpow_mid 19 (by norm_num) rp210 rp211 h1 h2
  have hx19r : (168448409559079032291/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (8424407974270144213/204800000000000000) := imul_nn (168448409559079032291/4096000000000000000) (8424407974270144213/204800000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1796015/524288) (1801297/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3513/1024) (2641/524288) (by norm_num) hx19
  have hc19r : (-1199931177/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2392652219/2500000000) := cos_encl2 _ (3513/1024) (isub (-1199931177/1250000000) (-2392652219/2500000000) (imul_py (-9585089951/10000000000) (-9584968341/10000000000) pt311.1 hd19.1 (by norm_num)) (imul_nx (-2871893/2000000000) (2871893/2000000000) pt311.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2898905901/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2802303637/10000000000) := sin_encl2 _ (3513/1024) (iadd (-2898905901/10000000000) (-2802303637/10000000000) (imul_py (-2850622853/10000000000) (-570117337/2000000000) pt311.2 hd19.1 (by norm_num)) (imul_nx (-6035381/1250000000) (6035381/1250000000) pt311.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1199931177/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2392652219/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2898905901/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2802303637/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1004335401/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-989865571/5000000000) := imul_px (-1004335401/5000000000) (-989865571/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-151647959/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-579671351/10000000000) := imul_px (-151647959/2500000000) (-579671351/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-799601983/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-52024279/500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (397462657/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (46627729/125000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (422061/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3416237/16777216) := rpow_mid 20 (by norm_num) rp213 rp214 h1 h2
  have hx20r : (171382847637696380241/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (68569316009397808543/1638400000000000000) := imul_nn (171382847637696380241/4096000000000000000) (68569316009397808543/1638400000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1085905/262144) (1088559/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (4247/1024) (1327/262144) (by norm_num) hx20
  have hc20r : (-5396306303/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5310725913/10000000000) := cos_encl2 _ (4247/1024) (isub (-5396306303/10000000000) (-5310725913/10000000000) (imul_py (-1070710081/2000000000) (-5353481811/10000000000) pt312.1 hd20.1 (by norm_num)) (imul_nx (-21377949/5000000000) (21377949/5000000000) pt312.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8473371479/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1052382851/1250000000) := sin_encl2 _ (4247/1024) (iadd (-8473371479/10000000000) (-1052382851/1250000000) (imul_py (-8446271253/10000000000) (-4223081517/5000000000) pt312.2 hd20.1 (by norm_num)) (imul_nx (-13550113/5000000000) (13550113/5000000000) pt312.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5396306303/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5310725913/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8473371479/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1052382851/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-549407639/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-534403393/5000000000) := imul_px (-549407639/5000000000) (-534403393/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-345075669/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1694373163/10000000000) := imul_px (-345075669/2000000000) (-1694373163/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-674504811/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1054646183/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1454322911/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2035845157/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (822367/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3328827/16777216) := rpow_mid 21 (by norm_num) rp216 rp217 h1 h2
  have hx21r : (174174084139665415529/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (435537962981699753/10240000000000000) := imul_nn (174174084139665415529/4096000000000000000) (435537962981699753/10240000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5058177/1048576) (5069183/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4945/1024) (5503/1048576) (by norm_num) hx21
  have hc21r : (222467639/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1216601557/10000000000) := cos_encl2 _ (4945/1024) (isub (222467639/2000000000) (1216601557/10000000000) (imul_nn (1164461857/10000000000) (232895579/2000000000) pt313.1 hd21.1 (by norm_num)) (imul_nx (-26061831/5000000000) (26061831/5000000000) pt313.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-621129963/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2481430027/2500000000) := sin_encl2 _ (4945/1024) (iadd (-621129963/625000000) (-2481430027/2500000000) (imul_py (-4965984073/5000000000) (-993183137/1000000000) pt313.2 hd21.1 (by norm_num)) (imul_px (-3055631/5000000000) (3055631/5000000000) pt313.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (222467639/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1216601557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-621129963/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2481430027/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (27261681/1250000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (48278047/2000000000) := imul_nn (27261681/1250000000) (48278047/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-15774797/80000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-973055919/5000000000) := imul_px (-15774797/80000000) (-973055919/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-619981449/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1867902131/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-258763357/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (89733319/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1604293/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3247567/16777216) := rpow_mid 22 (by norm_num) rp219 rp220 h1 h2
  have hx22r : (176835447714121951957/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (70750870714939026357/1638400000000000000) := imul_nn (176835447714121951957/4096000000000000000) (70750870714939026357/1638400000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2869549/524288) (2875091/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (2805/512) (2771/524288) (by norm_num) hx22
  have hc22r : (6895310469/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6971578699/10000000000) := cos_encl2 _ (2805/512) (isub (6895310469/10000000000) (6971578699/10000000000) (imul_nn (6933396163/10000000000) (1386698601/2000000000) pt314.1 hd22.1 (by norm_num)) (imul_nx (-19042847/5000000000) (19042847/5000000000) pt314.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3621330951/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-896158823/1250000000) := sin_encl2 _ (2805/512) (iadd (-3621330951/5000000000) (-896158823/1250000000) (imul_py (-7206016567/10000000000) (-7205915919/10000000000) pt314.2 hd22.1 (by norm_num)) (imul_px (-7329067/2000000000) (7329067/2000000000) pt314.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6895310469/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6971578699/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3621330951/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-896158823/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1318704881/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1349489029/10000000000) := imul_nn (1318704881/10000000000) (1349489029/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-700981313/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1371098829/10000000000) := imul_px (-700981313/5000000000) (-1371098829/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-232244183/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-259206551/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-95974467/500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-128136551/1000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3133159/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3171775/16777216) := rpow_mid 23 (by norm_num) rp222 rp223 h1 h2
  have hx23r : (89689244299518368527/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (71768327108422845783/1638400000000000000) := imul_nn (89689244299518368527/2048000000000000000) (71768327108422845783/1638400000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3195227/524288) (3200677/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (3123/512) (2725/524288) (by norm_num) hx23
  have hc23r : (4911175677/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9841459967/10000000000) := cos_encl2 _ (3123/512) (isub (4911175677/5000000000) (9841459967/10000000000) (imul_nn (9831839259/10000000000) (4915986031/5000000000) pt315.1 hd23.1 (by norm_num)) (imul_nx (-1897581/2000000000) (1897581/2000000000) pt315.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1876567717/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1774339217/10000000000) := sin_encl2 _ (3123/512) (iadd (-1876567717/10000000000) (-1774339217/10000000000) (imul_py (-456366449/2500000000) (-912720569/5000000000) pt315.2 hd23.1 (by norm_num)) (imul_px (-51101921/10000000000) (51101921/10000000000) pt315.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4911175677/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9841459967/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1876567717/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1774339217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (91716613/500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1860552829/10000000000) := imul_nn (91716613/500000000) (1860552829/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-17738493/500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-8283983/250000000) := imul_px (-17738493/500000000) (-8283983/250000000) hp23 hs23 (by norm_num)
  have hS23 : (134622269/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1342139727/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-355353/1562500) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-161272483/1000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (765651/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1550433/8388608) := rpow_mid 24 (by norm_num) rp225 rp226 h1 h2
  have hx24r : (181813281580321580209/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (72742474122854667427/1638400000000000000) := imul_nn (181813281580321580209/4096000000000000000) (72742474122854667427/1638400000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (425413/1048576) (436795/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (421/1024) (5691/1048576) (by norm_num) hx24
  have hc24r : (9144861501/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9188377187/10000000000) := cos_encl2 _ (421/1024) (isub (9144861501/10000000000) (9188377187/10000000000) (imul_nn (9166551839/10000000000) (9166686849/10000000000) pt316.1 hd24.1 (by norm_num)) (imul_px (-10845169/5000000000) (10845169/5000000000) pt316.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (3946670203/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (809246179/2000000000) := sin_encl2 _ (421/1024) (iadd (3946670203/10000000000) (809246179/2000000000) (imul_nn (1998210559/5000000000) (199823999/500000000) pt316.2 hd24.1 (by norm_num)) (imul_px (-9950183/2000000000) (9950183/2000000000) pt316.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9144861501/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9188377187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (3946670203/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (809246179/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (333870523/2000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1698251153/10000000000) := imul_nn (333870523/2000000000) (1698251153/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (720446583/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (373924369/5000000000) := imul_nn (720446583/10000000000) (373924369/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (58561599/250000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (19002443/62500000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1553812617/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-216219023/2500000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (374553/2097152) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3034343/16777216) := rpow_mid 25 (by norm_num) rp318 rp319 h1 h2
  have hx25r : (23018583383103856063/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (73676848755428807011/1638400000000000000) := imul_nn (23018583383103856063/512000000000000000) (73676848755428807011/1638400000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (255701/262144) (258603/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (2009/2048) (1451/262144) (by norm_num) hx25
  have hc25r : (551619103/1000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5608273359/10000000000) := cos_encl2 _ (2009/2048) (isub (551619103/1000000000) (5608273359/10000000000) (imul_nn (556218959/1000000000) (5562274799/10000000000) pt317.1 hd25.1 (by norm_num)) (imul_px (-287491/62500000) (287491/62500000) pt317.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1655877117/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (260659021/312500000) := sin_encl2 _ (2009/2048) (iadd (1655877117/2000000000) (260659021/312500000) (imul_nn (2077543369/2500000000) (8310300781/10000000000) pt317.2 hd25.1 (by norm_num)) (imul_px (-30787891/10000000000) (30787891/10000000000) pt317.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (551619103/1000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5608273359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1655877117/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (260659021/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (197039213/2000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (1014317573/10000000000) := imul_nn (197039213/2000000000) (1014317573/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (147870479/1000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (150857711/1000000000) := imul_nn (147870479/1000000000) (150857711/1000000000) hp25 hs25 (by norm_num)
  have hS25 : (133106401/400000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4054708453/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-75107827/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (321850509/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have e1 := imul_py (-475161147/2500000000) (-386710491/2500000000) hM hS25 (by norm_num)
  have e2 := imul_px (-1049281649/10000000000) (4496360047/5000000000) hT hI25 (by norm_num)
  have e3 := icmul (197039213/80000000) (1014317573/400000000) (((25:ℕ)):ℝ) (by positivity) hr25 (by norm_num)
  have hPR : (5419993847/2500000000) ≤ PRe 25 σ t ∧ PRe 25 σ t ≤ (6560763491/2000000000) := iadd (5419993847/2500000000) (6560763491/2000000000) (iadd (-2949926237/10000000000) (744587813/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9295512811/2000000000) (56645643177/10000000000) hT hS25 (by norm_num)
  have f2 := imul_nx (-301734853/10000000000) (17603397/5000000000) hM hI25 (by norm_num)
  have f3 := icmul (147870479/40000000) (150857711/40000000) (((25:ℕ)):ℝ) (by positivity) hi25 (by norm_num)
  have hPI : (8727929511/10000000000) ≤ PIm 25 σ t ∧ PIm 25 σ t ≤ (499493957/250000000) := isub (8727929511/10000000000) (499493957/250000000) (isub (46442357261/10000000000) (5694737803/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (137/256) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-475461363/10000000000) (-457962233/10000000000) hM hr25 (by norm_num)
  have u2 := imul_nn (20653130451/10000000000) (2634416311/1250000000) hT hi25 (by norm_num)
  have hY := iadd (630552159/312500000) (4123473651/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1720034231/1250000000) (14170358233/10000000000) hT hr25 (by norm_num)
  have v2 := imul_py (-707145521/10000000000) (-687366679/10000000000) hM hi25 (by norm_num)
  have hYI := isub (14447640527/10000000000) (7438751877/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1254272461/5000000000) (-2469482421/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1954211679847/10000000000) (-976625914871/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4364700317/5000000000) (9822893143/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-24777390603/1250000000) (-192433601661/10000000000) hw hr25 (by norm_num)
  have g2 := imul_nn (1290820653/10000000000) (59274367/400000000) hwi hi25 (by norm_num)
  have hZ := iadd (-196928304171/10000000000) (-95475871243/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (172003423/2000000000) (498176657/5000000000) hwi hr25 (by norm_num)
  have g4 := imul_py (-9212746901/312500000) (-288828283671/10000000000) hw hi25 (by norm_num)
  have hZI := isub (144844150393/5000000000) (147902127073/5000000000) g3 g4 (by norm_num)
  have hPR2 : (10714863579/10000000000) ≤ PRe2 25 σ t ∧ PRe2 25 σ t ≤ (22078477103/10000000000) := PRe2_encl 25 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2254805303/10000000000) ≤ PIm2 25 σ t ∧ PIm2 25 σ t ≤ (6870976099/5000000000) := PIm2_encl 25 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10714863579/10000000000)^2 ≤ PRe2 25 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2254805303/10000000000)^2 ≤ PIm2 25 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 25 σ t (17/32) (137/256) (114445/8192) (3034343/16777216) (10714863579/10000000000) (2254805303/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp25.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (137/256)) (h3 : (114445/8192) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114445/8192) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-119/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11577685/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp159 rp160 h1 h2
  have hx2r : (7932722907907635723/819200000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (7932722907907635723/819200000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3565299/1048576) (3567885/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3483/1024) (1293/1048576) (by norm_num) hx2
  have hc2r : (-4833823271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9661304441/10000000000) := cos_encl2 _ (3483/1024) (isub (-4833823271/5000000000) (-9661304441/10000000000) (imul_py (-4832239583/5000000000) (-9664471817/10000000000) pt320.1 hd2.1 (by norm_num)) (imul_nx (-197961/625000000) (197961/625000000) pt320.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-51610877/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-127835367/500000000) := sin_encl2 _ (3483/1024) (iadd (-51610877/200000000) (-127835367/500000000) (imul_py (-642156643/2500000000) (-1284312309/5000000000) pt320.2 hd2.1 (by norm_num)) (imul_nx (-5958639/5000000000) (5958639/5000000000) pt320.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4833823271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9661304441/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-51610877/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-127835367/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6689577229/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3333554849/5000000000) := imul_px (-6689577229/10000000000) (-3333554849/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1785620451/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1764342321/10000000000) := imul_px (-1785620451/10000000000) (-1764342321/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3310422771/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1666445151/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1785620451/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1764342321/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (582459/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp162 rp163 h1 h2
  have hx3r : (12573068337651518621/819200000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (12573068337651518621/819200000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2916267/1048576) (2920533/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1425/512) (2133/1048576) (by norm_num) hx3
  have hc3r : (-9371764623/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2339368687/2500000000) := cos_encl2 _ (1425/512) (isub (-9371764623/10000000000) (-2339368687/2500000000) (imul_py (-4682314687/5000000000) (-9364609997/10000000000) pt321.1 hd3.1 (by norm_num)) (imul_px (-7135249/10000000000) (7135249/10000000000) pt321.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3488608751/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (220419677/625000000) := sin_encl2 _ (1425/512) (iadd (3488608751/10000000000) (220419677/625000000) (imul_nn (1753829081/5000000000) (3507665421/10000000000) pt321.2 hd3.1 (by norm_num)) (imul_nx (-19049411/10000000000) (19049411/10000000000) pt321.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9371764623/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2339368687/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3488608751/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (220419677/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5228183603/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-649731801/1250000000) := imul_px (-5228183603/10000000000) (-649731801/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (484459773/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (78697293/400000000) := imul_nn (484459773/2500000000) (78697293/400000000) hp3 hs3 (by norm_num)
  have hS3 : (-29965013/156250000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-932482053/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (152218641/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (50772501/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7989573/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp165 rp166 h1 h2
  have hx4r : (15865445815825914831/819200000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (15865445815825914831/819200000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (271081/524288) (273687/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (133/256) (1303/524288) (by norm_num) hx4
  have hc4r : (8668154431/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8692858697/10000000000) := cos_encl2 _ (133/256) (isub (8668154431/10000000000) (8692858697/10000000000) (imul_nn (8680493159/10000000000) (8680519969/10000000000) pt322.1 hd4.1 (by norm_num)) (imul_px (-1542341/1250000000) (1542341/1250000000) pt322.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (988628823/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4986306413/10000000000) := sin_encl2 _ (133/256) (iadd (988628823/2000000000) (4986306413/10000000000) (imul_nn (4964717597/10000000000) (4964732931/10000000000) pt322.2 hd4.1 (by norm_num)) (imul_px (-10786741/5000000000) (10786741/5000000000) pt322.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8668154431/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8692858697/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (988628823/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4986306413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (515988861/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2081078139/5000000000) := imul_nn (515988861/1250000000) (2081078139/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (29425033/125000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2387452421/10000000000) := imul_nn (29425033/125000000) (2387452421/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (276268757/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (574298043/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2506221281/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (103621697/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3545125/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp168 rp169 h1 h2
  have hx5r : (36838424377682759463/1638400000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (36838424377682759463/1638400000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3811397/1048576) (3817403/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3725/1024) (3003/1048576) (by norm_num) hx5
  have hc5r : (-2202018977/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8780775569/10000000000) := cos_encl2 _ (3725/1024) (isub (-2202018977/2500000000) (-8780775569/10000000000) (imul_py (-2198610943/2500000000) (-1758881541/2000000000) pt323.1 hd5.1 (by norm_num)) (imul_nx (-1704017/1250000000) (1704017/1250000000) pt323.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-18692199/39062500) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-591851361/1250000000) := sin_encl2 _ (3725/1024) (iadd (-18692199/39062500) (-591851361/1250000000) (imul_py (-4760016677/10000000000) (-951999431/2000000000) pt323.2 hd5.1 (by norm_num)) (imul_nx (-25186267/10000000000) (25186267/10000000000) pt323.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2202018977/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8780775569/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-18692199/39062500) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-591851361/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3745875727/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-742171931/2000000000) := imul_px (-3745875727/10000000000) (-742171931/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-508759681/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1000493553/5000000000) := imul_px (-508759681/2500000000) (-1000493553/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1535725671/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1413667483/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (471182557/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (589555319/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6431129/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp171 rp172 h1 h2
  have hx6r : (41011582491139572569/1638400000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (41011582491139572569/1638400000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3241109/524288) (3244395/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12667/2048) (1643/524288) (by norm_num) hx6
  have hc6r : (1989755071/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9954964497/10000000000) := cos_encl2 _ (12667/2048) (isub (1989755071/2000000000) (9954964497/10000000000) (imul_nn (2487961373/2500000000) (248797359/250000000) pt324.1 hd6.1 (by norm_num)) (imul_nx (-3070137/10000000000) (3070137/10000000000) pt324.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1010880133/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-948501349/10000000000) := sin_encl2 _ (12667/2048) (iadd (-1010880133/10000000000) (-948501349/10000000000) (imul_py (-979693147/10000000000) (-195937667/2000000000) pt324.2 hd6.1 (by norm_num)) (imul_px (-15593493/5000000000) (15593493/5000000000) pt324.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1989755071/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9954964497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1010880133/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-948501349/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (38136159/100000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3842793489/10000000000) := imul_nn (38136159/100000000) (3842793489/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-15608709/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-36358443/1000000000) := imul_px (-15608709/400000000) (-36358443/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (2277890229/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1214563003/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2530151/312500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (225970889/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (185059/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp174 rp175 h1 h2
  have hx7r : (44539937401705680931/1638400000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (44539937401705680931/1638400000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2151967/1048576) (2159073/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2105/1024) (3553/1048576) (by norm_num) hx7
  have hc7r : (-4690891903/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4630908229/10000000000) := cos_encl2 _ (2105/1024) (isub (-4690891903/10000000000) (-4630908229/10000000000) (imul_py (-932182689/2000000000) (-4660886687/10000000000) pt325.1 hd7.1 (by norm_num)) (imul_px (-14989229/5000000000) (14989229/5000000000) pt325.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2207880547/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8863159103/10000000000) := sin_encl2 _ (2105/1024) (iadd (2207880547/2500000000) (8863159103/10000000000) (imul_nn (35389261/40000000) (8847366041/10000000000) pt325.2 hd7.1 (by norm_num)) (imul_nx (-7896531/5000000000) (7896531/5000000000) pt325.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4690891903/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4630908229/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2207880547/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8863159103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1668388717/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1634581081/10000000000) := imul_px (-1668388717/10000000000) (-1634581081/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (9741501/31250000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1576160243/5000000000) := imul_nn (9741501/31250000) (1576160243/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (76187689/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (31781797/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (99945161/312500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (27026331/80000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5513475/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp177 rp178 h1 h2
  have hx8r : (47596337447488364989/1638400000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (47596337447488364989/1638400000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4108063/1048576) (4115681/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8031/2048) (3809/1048576) (by norm_num) hx8
  have hc8r : (-3568062577/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1416998997/2000000000) := cos_encl2 _ (8031/2048) (isub (-3568062577/5000000000) (-1416998997/2000000000) (imul_py (-7110583527/10000000000) (-1777634153/2500000000) pt326.1 hd8.1 (by norm_num)) (imul_nx (-25541627/10000000000) (25541627/10000000000) pt326.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7057159543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1401090823/2000000000) := sin_encl2 _ (8031/2048) (iadd (-7057159543/10000000000) (-1401090823/2000000000) (imul_py (-281253201/400000000) (-7031283633/10000000000) pt326.2 hd8.1 (by norm_num)) (imul_nx (-12914759/5000000000) (12914759/5000000000) pt326.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3568062577/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1416998997/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7057159543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1401090823/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1182132381/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-93133313/400000000) := imul_px (-1182132381/5000000000) (-93133313/400000000) hp8 hc8 (by norm_num)
  have hi8 : (-7306571/31250000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-230219341/1000000000) := imul_px (-7306571/31250000) (-230219341/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-7019053/40000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-15337879/100000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (26879451/312500000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (215219593/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2588337/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp180 rp181 h1 h2
  have hx9r : (12573068337656828869/409600000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (12573068337656828869/409600000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2916731/524288) (2920581/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11401/2048) (1925/524288) (by norm_num) hx9
  have hc9r : (3759152507/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7566571291/10000000000) := cos_encl2 _ (11401/2048) (isub (3759152507/5000000000) (7566571291/10000000000) (imul_nn (1885603183/2500000000) (7542463573/10000000000) pt327.1 hd9.1 (by norm_num)) (imul_nx (-12053859/5000000000) (12053859/5000000000) pt327.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6593608523/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1634544437/2500000000) := sin_encl2 _ (11401/2048) (iadd (-6593608523/10000000000) (-1634544437/2500000000) (imul_py (-1313183053/2000000000) (-3282935503/5000000000) pt327.2 hd9.1 (by norm_num)) (imul_px (-13846629/5000000000) (13846629/5000000000) pt327.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3759152507/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7566571291/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6593608523/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1634544437/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2319801693/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (117741067/500000000) := imul_nn (2319801693/10000000000) (117741067/500000000) hp9 hc9 (by norm_num)
  have hi9 : (-513005477/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1008689843/5000000000) := imul_px (-513005477/2500000000) (-1008689843/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (565038443/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5131459/62500000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-297969869/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-941281721/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4892867/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp183 rp184 h1 h2
  have hx10r : (5270387019351929479/163840000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (5270387019351929479/163840000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (394243/524288) (398333/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (387/512) (2045/524288) (by norm_num) hx10
  have hc10r : (7250013909/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3651788911/5000000000) := cos_encl2 _ (387/512) (isub (7250013909/10000000000) (3651788911/5000000000) (imul_nn (7276768187/10000000000) (909602943/1250000000) pt328.1 hd10.1 (by norm_num)) (imul_px (-13377139/5000000000) (13377139/5000000000) pt328.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3415353553/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6887526193/10000000000) := sin_encl2 _ (387/512) (iadd (3415353553/5000000000) (6887526193/10000000000) (imul_nn (10717329/15625000) (6859142739/10000000000) pt328.2 hd10.1 (by norm_num)) (imul_px (-14191727/5000000000) (14191727/5000000000) pt328.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7250013909/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3651788911/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3415353553/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6887526193/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (528594163/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2149244589/10000000000) := imul_nn (528594163/2500000000) (2149244589/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1992091023/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1013405947/5000000000) := imul_nn (1992091023/10000000000) (1013405947/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (535883019/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2970278029/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (800211547/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1085530173/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (581195/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp186 rp187 h1 h2
  have hx11r : (27442712449530233413/819200000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (27442712449530233413/819200000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (546155/262144) (548245/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4275/2048) (1045/262144) (by norm_num) hx11
  have hc11r : (-2486990297/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4904618523/10000000000) := cos_encl2 _ (4275/2048) (isub (-2486990297/5000000000) (-4904618523/10000000000) (imul_py (-2469659591/5000000000) (-987855987/2000000000) pt329.1 hd11.1 (by norm_num)) (imul_px (-8665353/2500000000) (8665353/2500000000) pt329.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1084405853/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2178673927/2500000000) := sin_encl2 _ (4275/2048) (iadd (1084405853/1250000000) (2178673927/2500000000) (imul_nn (4347468361/5000000000) (869500581/1000000000) pt329.2 hd11.1 (by norm_num)) (imul_nx (-9844949/5000000000) (9844949/5000000000) pt329.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2486990297/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4904618523/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1084405853/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2178673927/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-139143989/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1359243279/10000000000) := imul_px (-139143989/1000000000) (-1359243279/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2404217757/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2437881493/10000000000) := imul_nn (2404217757/10000000000) (2437881493/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (257595041/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (6444139/40000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (400553663/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1761705833/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2219009/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp189 rp190 h1 h2
  have hx12r : (56877028306976085007/1638400000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35556529251829269937/1024000000000000000) := imul_nn (56877028306976085007/1638400000000000000) (35556529251829269937/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3459307/1048576) (3468053/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6765/2048) (4373/1048576) (by norm_num) hx12
  have hc12r : (-4938187083/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-38526819/39062500) := cos_encl2 _ (6765/2048) (isub (-4938187083/5000000000) (-38526819/39062500) (imul_py (-986966283/1000000000) (-9869577/10000000) pt330.1 hd12.1 (by norm_num)) (imul_nx (-838917/1250000000) (838917/1250000000) pt330.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-206304049/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-39202429/250000000) := sin_encl2 _ (6765/2048) (iadd (-206304049/1250000000) (-39202429/250000000) (imul_py (-804635887/5000000000) (-804628889/5000000000) pt330.2 hd12.1 (by norm_num)) (imul_nx (-20580309/5000000000) (20580309/5000000000) pt330.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4938187083/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-38526819/39062500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-206304049/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-39202429/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-329756023/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2608989199/10000000000) := imul_px (-329756023/1250000000) (-2608989199/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-440841963/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-12962601/312500000) := imul_px (-440841963/10000000000) (-12962601/312500000) hp12 hs12 (by norm_num)
  have hS12 : (-1350072979/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-997954449/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2763587341/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1554304217/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (531491/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp192 rp193 h1 h2
  have hx13r : (58709125842915650511/1638400000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3670186035592991087/102400000000000000) := imul_nn (58709125842915650511/1638400000000000000) (3670186035592991087/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2315797/524288) (2320363/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9055/2048) (2283/524288) (by norm_num) hx13
  have hc13r : (-727709733/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2827383713/10000000000) := cos_encl2 _ (9055/2048) (isub (-727709733/2500000000) (-2827383713/10000000000) (imul_py (-717281231/2500000000) (-2869097721/10000000000) pt331.1 hd13.1 (by norm_num)) (imul_nx (-5214251/1250000000) (5214251/1250000000) pt331.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9592061493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1195872949/1250000000) := sin_encl2 _ (9055/2048) (iadd (-9592061493/10000000000) (-1195872949/1250000000) (imul_py (-4789783977/5000000000) (-9579477131/10000000000) pt331.2 hd13.1 (by norm_num)) (imul_nx (-12493539/10000000000) (12493539/10000000000) pt331.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-727709733/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2827383713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9592061493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1195872949/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-745136893/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-22392407/312500000) := imul_px (-745136893/10000000000) (-22392407/312500000) hp13 hc13 (by norm_num)
  have hi13 : (-306930367/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-484921043/2000000000) := imul_px (-306930367/1250000000) (-484921043/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-130950617/625000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1714511473/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (61628881/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (684003219/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4086599/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp195 rp196 h1 h2
  have hx14r : (755067290219277131/20480000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4720283916184689871/128000000000000000) := imul_nn (755067290219277131/20480000000000000) (4720283916184689871/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5717455/1048576) (5726769/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (1397/256) (4657/1048576) (by norm_num) hx14
  have hc14r : (1348872651/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6809745983/10000000000) := cos_encl2 _ (1397/256) (isub (1348872651/2000000000) (6809745983/10000000000) (imul_nn (6777021199/10000000000) (6777088039/10000000000) pt332.1 hd14.1 (by norm_num)) (imul_nx (-4082243/1250000000) (4082243/1250000000) pt332.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1845850671/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7323132523/10000000000) := sin_encl2 _ (1397/256) (iadd (-1845850671/2500000000) (-7323132523/10000000000) (imul_py (-1470660773/2000000000) (-3676615671/5000000000) pt332.2 hd14.1 (by norm_num)) (imul_px (-30098819/10000000000) (30098819/10000000000) pt332.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1348872651/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6809745983/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1845850671/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7323132523/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1642793901/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (837954899/5000000000) := imul_nn (1642793901/10000000000) (837954899/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-36341787/200000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1783770683/10000000000) := imul_px (-36341787/200000000) (-1783770683/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-452415971/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1544067/400000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-301788989/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-137470933/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3938465/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp198 rp199 h1 h2
  have hx15r : (61984561053006991919/1638400000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (151365196592126231/4000000000000000) := imul_nn (61984561053006991919/1638400000000000000) (151365196592126231/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (139665/1048576) (149103/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (141/1024) (4719/1048576) (by norm_num) hx15
  have hc15r : (9899072121/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2477881739/2500000000) := cos_encl2 _ (141/1024) (isub (9899072121/10000000000) (2477881739/2500000000) (imul_nn (9905249383/10000000000) (4952674847/5000000000) pt333.1 hd15.1 (by norm_num)) (imul_px (-3088631/5000000000) (3088631/5000000000) pt333.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1328014247/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (283436801/2000000000) := sin_encl2 _ (141/1024) (iadd (1328014247/10000000000) (283436801/2000000000) (imul_nn (54903687/400000000) (1372606077/10000000000) pt333.2 hd15.1 (by norm_num)) (imul_px (-5572241/1250000000) (5572241/1250000000) pt333.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9899072121/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2477881739/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1328014247/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (283436801/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2323815171/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2351485847/10000000000) := imul_nn (2323815171/10000000000) (2351485847/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (9742263/312500000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (67244697/2000000000) := imul_nn (9742263/312500000) (67244697/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (2339249/12500000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (578221043/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1197192529/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-763543979/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (475595/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp201 rp202 h1 h2
  have hx16r : (31730891631662427269/819200000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9918243006635458221/256000000000000000) := imul_nn (31730891631662427269/819200000000000000) (9918243006635458221/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1085153/1048576) (1094943/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2129/2048) (4895/1048576) (by norm_num) hx16
  have hc16r : (5025772497/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2553162293/5000000000) := cos_encl2 _ (2129/2048) (isub (5025772497/10000000000) (2553162293/5000000000) (imul_nn (253301047/500000000) (5066076143/10000000000) pt334.1 hd16.1 (by norm_num)) (imul_px (-40248443/10000000000) (40248443/10000000000) pt334.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8598023783/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1729083401/2000000000) := sin_encl2 _ (2129/2048) (iadd (8598023783/10000000000) (1729083401/2000000000) (imul_nn (8621673421/10000000000) (8621767367/10000000000) pt334.2 hd16.1 (by norm_num)) (imul_px (-11824819/5000000000) (11824819/5000000000) pt334.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5025772497/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2553162293/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8598023783/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1729083401/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1139751563/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (234126153/2000000000) := imul_nn (1139751563/10000000000) (234126153/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (1949871597/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1981971759/10000000000) := imul_nn (1949871597/10000000000) (1981971759/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (3011150763/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3483514937/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (188169767/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (60921389/500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3683301/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp204 rp205 h1 h2
  have hx17r : (16212355058020303091/409600000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40540449740113201299/1024000000000000000) := imul_nn (16212355058020303091/409600000000000000) (40540449740113201299/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (246655/131072) (247937/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (483/256) (641/131072) (by norm_num) hx17
  have hc17r : (-3153417909/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-382551557/1250000000) := cos_encl2 _ (483/256) (isub (-3153417909/10000000000) (-382551557/1250000000) (imul_py (-606823/1953125) (-621379321/2000000000) pt335.1 hd17.1 (by norm_num)) (imul_px (-46484149/10000000000) (46484149/10000000000) pt335.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (474489699/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4760148103/5000000000) := sin_encl2 _ (483/256) (iadd (474489699/500000000) (4760148103/5000000000) (imul_nn (475249413/500000000) (4752550963/5000000000) pt335.2 hd17.1 (by norm_num)) (imul_nx (-379857/250000000) (379857/250000000) pt335.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3153417909/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-382551557/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (474489699/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4760148103/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-175003137/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-134377721/2000000000) := imul_px (-175003137/2500000000) (-134377721/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (260425863/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (132085387/625000000) := imul_nn (260425863/1250000000) (132085387/625000000) hp17 hs17 (by norm_num)
  have hS17 : (462227643/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (702906583/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (709021493/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (832948493/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3572339/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp207 rp208 h1 h2
  have hx18r : (8269714895807972767/204800000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2067916474187451577/51200000000000000) := imul_nn (8269714895807972767/204800000000000000) (2067916474187451577/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1405211/524288) (1410277/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5499/2048) (2533/524288) (by norm_num) hx18
  have hc18r : (-1799431291/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2238613747/2500000000) := cos_encl2 _ (5499/2048) (isub (-1799431291/2000000000) (-2238613747/2500000000) (imul_py (-89758581/100000000) (-8975753343/10000000000) pt336.1 hd18.1 (by norm_num)) (imul_px (-4259671/2000000000) (4259671/2000000000) pt336.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4364981183/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2225881507/5000000000) := sin_encl2 _ (5499/2048) (iadd (4364981183/10000000000) (2225881507/5000000000) (imul_nn (4408346373/10000000000) (4305076/9765625) pt336.2 hd18.1 (by norm_num)) (imul_nx (-4336519/1000000000) (4336519/1000000000) pt336.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1799431291/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2238613747/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4364981183/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2225881507/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1937501463/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-381330833/2000000000) := imul_px (-1937501463/10000000000) (-381330833/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (9294267/100000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (59916829/625000000) := imul_nn (9294267/100000000) (59916829/625000000) hp18 hs18 (by norm_num)
  have hS18 : (23352297/625000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (904972167/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (117672271/312500000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1072615809/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (433807/2097152) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (219413/1048576) := rpow_mid 19 (by norm_num) rp210 rp211 h1 h2
  have hx19r : (67395263794119106611/1638400000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5266497169113176353/128000000000000000) := imul_nn (67395263794119106611/1638400000000000000) (5266497169113176353/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1801167/524288) (1806385/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3523/1024) (2609/524288) (by norm_num) hx19
  have hc19r : (-149553841/156250000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4771013153/5000000000) := cos_encl2 _ (3523/1024) (isub (-149553841/156250000) (-4771013153/5000000000) (imul_py (-955679523/1000000000) (-95566769/100000000) pt337.1 hd19.1 (by norm_num)) (imul_nx (-7325297/5000000000) (7325297/5000000000) pt337.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2991647051/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2896496159/10000000000) := sin_encl2 _ (3523/1024) (iadd (-2991647051/10000000000) (-2896496159/10000000000) (imul_py (-368011229/1250000000) (-1472026689/5000000000) pt337.2 hd19.1 (by norm_num)) (imul_nx (-47557219/10000000000) (47557219/10000000000) pt337.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-149553841/156250000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4771013153/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2991647051/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2896496159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-500702773/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-986909343/5000000000) := imul_px (-500702773/2500000000) (-986909343/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-312998893/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-599155573/10000000000) := imul_px (-312998893/5000000000) (-599155573/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-81458717/500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1068846519/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1569757443/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3691307663/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (422061/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3416237/16777216) := rpow_mid 20 (by norm_num) rp213 rp214 h1 h2
  have hx20r : (68569316009355738561/1638400000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (42865933102296878083/1024000000000000000) := imul_nn (68569316009355738561/1638400000000000000) (42865933102296878083/1024000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4353973/1048576) (4364363/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4257/1024) (5195/1048576) (by norm_num) hx20
  have hc20r : (-664114503/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5228645933/10000000000) := cos_encl2 _ (4257/1024) (isub (-664114503/1250000000) (-5228645933/10000000000) (imul_py (-5270813323/10000000000) (-2635374317/5000000000) pt338.1 hd20.1 (by norm_num)) (imul_nx (-42102701/10000000000) (42102701/10000000000) pt338.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8524261833/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-66186959/78125000) := sin_encl2 _ (4257/1024) (iadd (-8524261833/10000000000) (-66186959/78125000) (imul_py (-8498148441/10000000000) (-531127759/625000000) pt338.2 hd20.1 (by norm_num)) (imul_nx (-1632087/625000000) (1632087/625000000) pt338.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-664114503/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5228645933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8524261833/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-66186959/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-21636701/200000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1052287831/10000000000) := imul_px (-21636701/200000000) (-1052287831/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1735740821/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1705013067/10000000000) := imul_px (-1735740821/10000000000) (-1705013067/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-271100939/1000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-42422687/200000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (280754813/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (496573649/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (822367/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3328827/16777216) := rpow_mid 21 (by norm_num) rp216 rp217 h1 h2
  have hx21r : (69686074077029867609/1638400000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (272275447258733093/6400000000000000) := imul_nn (69686074077029867609/1638400000000000000) (272275447258733093/6400000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2534303/524288) (2539617/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (4955/1024) (2657/524288) (by norm_num) hx21
  have hc21r : (1211123053/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1311686153/10000000000) := cos_encl2 _ (4955/1024) (isub (1211123053/10000000000) (1311686153/10000000000) (imul_nn (1261396503/10000000000) (1261412703/10000000000) pt339.1 hd21.1 (by norm_num)) (imul_nx (-1005469/200000000) (1005469/200000000) pt339.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4963257751/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239200359/1250000000) := sin_encl2 _ (4955/1024) (iadd (-4963257751/5000000000) (-1239200359/1250000000) (imul_py (-4960061441/5000000000) (-2479998873/2500000000) pt339.2 hd21.1 (by norm_num)) (imul_px (-319631/500000000) (319631/500000000) pt339.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1211123053/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1311686153/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4963257751/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1239200359/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (47492391/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (65064077/2500000000) := imul_nn (47492391/2000000000) (65064077/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-1969555189/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1943736041/10000000000) := imul_px (-1969555189/10000000000) (-1943736041/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-494709487/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-930439021/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-141445281/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (8511711/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1604293/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3247567/16777216) := rpow_mid 22 (by norm_num) rp219 rp220 h1 h2
  have hx22r : (70750870714896910597/1638400000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (44229726465116978817/1024000000000000000) := imul_nn (70750870714896910597/1638400000000000000) (44229726465116978817/1024000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5749919/1048576) (5760865/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11241/2048) (5473/1048576) (by norm_num) hx22
  have hc22r : (87121039/125000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7044255491/10000000000) := cos_encl2 _ (11241/2048) (isub (87121039/125000000) (7044255491/10000000000) (imul_nn (3503460791/5000000000) (7007017029/10000000000) pt340.1 hd22.1 (by norm_num)) (imul_nx (-18619231/5000000000) (18619231/5000000000) pt340.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3585558221/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3548936787/5000000000) := sin_encl2 _ (11241/2048) (iadd (-3585558221/5000000000) (-3548936787/5000000000) (imul_py (-17836359/25000000) (-445902901/625000000) pt340.2 hd22.1 (by norm_num)) (imul_px (-18286421/5000000000) (18286421/5000000000) pt340.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (87121039/125000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7044255491/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3585558221/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3548936787/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (3332321/25000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1363557081/10000000000) := imul_nn (3332321/25000000) (1363557081/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-277622713/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-169680549/1250000000) := imul_px (-277622713/2000000000) (-169680549/1250000000) hp22 hs22 (by norm_num)
  have hS22 : (-228123807/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-497320961/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1953894689/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1314885837/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3133159/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3171775/16777216) := rpow_mid 23 (by norm_num) rp222 rp223 h1 h2
  have hx23r : (35884163554190353567/819200000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (44865786735743042523/1024000000000000000) := imul_nn (35884163554190353567/819200000000000000) (44865786735743042523/1024000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3200561/524288) (3206095/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (12513/2048) (2767/524288) (by norm_num) hx23
  have hc23r : (492046713/500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2464818647/2500000000) := cos_encl2 _ (12513/2048) (isub (492046713/500000000) (2464818647/2500000000) (imul_nn (9850035833/10000000000) (1970034603/2000000000) pt341.1 hd23.1 (by norm_num)) (imul_nx (-9101573/10000000000) (9101573/10000000000) pt341.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-888270541/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1672545853/10000000000) := sin_encl2 _ (12513/2048) (iadd (-888270541/5000000000) (-1672545853/10000000000) (imul_py (-1724555477/10000000000) (-862265729/5000000000) pt341.2 hd23.1 (by norm_num)) (imul_px (-10397121/2000000000) (10397121/2000000000) pt341.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (492046713/500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2464818647/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-888270541/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1672545853/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1837802633/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (232990091/1250000000) := imul_nn (1837802633/10000000000) (232990091/1250000000) hp23 hc23 (by norm_num)
  have hi23 : (-335859573/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-78087331/2500000000) := imul_px (-335859573/10000000000) (-78087331/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (348591799/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1366599767/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1144877131/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1627235161/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (765651/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1550433/8388608) := rpow_mid 24 (by norm_num) rp225 rp226 h1 h2
  have hx24r : (72742474122812505889/1638400000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (45474772258461594487/1024000000000000000) := imul_nn (72742474122812505889/1638400000000000000) (45474772258461594487/1024000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (109079/262144) (111849/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (863/2048) (1385/262144) (by norm_num) hx24
  have hc24r : (455174423/500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (285838639/312500000) := cos_encl2 _ (863/2048) (isub (455174423/500000000) (285838639/312500000) (imul_nn (9125098773/10000000000) (1825045227/2000000000) pt342.1 hd24.1 (by norm_num)) (imul_px (-21610313/10000000000) (21610313/10000000000) pt342.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4041993677/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2069237199/5000000000) := sin_encl2 _ (863/2048) (iadd (4041993677/10000000000) (2069237199/5000000000) (imul_nn (4090205493/10000000000) (2045131291/5000000000) pt342.2 hd24.1 (by norm_num)) (imul_px (-6026477/1250000000) (6026477/1250000000) pt342.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (455174423/500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (285838639/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4041993677/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (2069237199/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (415450039/2500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (52830417/312500000) := imul_nn (415450039/2500000000) (52830417/312500000) hp24 hc24 (by norm_num)
  have hi24 : (737847447/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (382448869/5000000000) := imul_nn (737847447/10000000000) (382448869/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (1179491877/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3057173111/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-310381363/2000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-862337423/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (374553/2097152) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3034343/16777216) := rpow_mid 25 (by norm_num) rp318 rp319 h1 h2
  have hx25r : (9209606094423327823/204800000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (46058894178051937591/1024000000000000000) := imul_nn (9209606094423327823/204800000000000000) (46058894178051937591/1024000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1034207/1048576) (1045537/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (2031/2048) (5665/1048576) (by norm_num) hx25
  have hc25r : (67842347/125000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1103580387/2000000000) := cos_encl2 _ (2031/2048) (isub (67842347/125000000) (1103580387/2000000000) (imul_nn (5472604913/10000000000) (2736342391/5000000000) pt343.1 hd25.1 (by norm_num)) (imul_px (-45217153/10000000000) (45217153/10000000000) pt343.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1042485309/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (839913769/1000000000) := sin_encl2 _ (2031/2048) (iadd (1042485309/1250000000) (839913769/1000000000) (imul_nn (523090563/625000000) (4184785577/5000000000) pt343.2 hd25.1 (by norm_num)) (imul_px (-3695817/1250000000) (3695817/1250000000) pt343.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (67842347/125000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (1103580387/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1042485309/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (839913769/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (969335731/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (997972913/10000000000) := imul_nn (969335731/10000000000) (997972913/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (744754791/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (151907591/1000000000) := imul_nn (744754791/5000000000) (151907591/1000000000) hp25 hs25 (by norm_num)
  have hS25 : (665663897/2000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (506893253/1250000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-62397233/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (656738487/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1467093/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2971773/16777216) := rpow_mid 26 (by norm_num) rp345 rp346 h1 h2
  have hx26r : (74574571658752071393/1638400000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (46620103362562249729/1024000000000000000) := imul_nn (74574571658752071393/1638400000000000000) (46620103362562249729/1024000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1608457/1048576) (1620215/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3153/2048) (5879/1048576) (by norm_num) hx26
  have hc26r : (256360559/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (73688753/2000000000) := cos_encl2 _ (3153/2048) (isub (256360559/10000000000) (73688753/2000000000) (imul_nn (156199853/5000000000) (156202309/5000000000) pt344.1 hd26.1 (by norm_num)) (imul_px (-56039147/10000000000) (56039147/10000000000) pt344.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (312287823/312500000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9996870521/10000000000) := sin_encl2 _ (3153/2048) (iadd (312287823/312500000) (9996870521/10000000000) (imul_nn (249874047/250000000) (9995118977/10000000000) pt344.2 hd26.1 (by norm_num)) (imul_px (-218943/1250000000) (218943/1250000000) pt344.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (256360559/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (73688753/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (312287823/312500000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9996870521/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (44835183/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (16315747/2500000000) := imul_nn (44835183/10000000000) (16315747/2500000000) hp26 hc26 (by norm_num)
  have hi26 : (174772369/1000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1770760411/10000000000) := imul_nn (174772369/1000000000) (1770760411/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (843288667/2500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (1030102253/2500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1685326457/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1213749449/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-77257669/400000000) (-313597973/2000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (11772289207/5000000000) (16960489127/5000000000) hT hI26 (by norm_num)
  have e3 := icmul (582857379/5000000000) (212104711/1250000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (22778851447/10000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (34049826077/10000000000) := iadd (22778851447/10000000000) (34049826077/10000000000) (iadd (21613136689/10000000000) (32352988389/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1884964287/400000000) (14394270643/2500000000) hT hS26 (by norm_num)
  have f2 := imul_py (-1137890109/10000000000) (-78341347/1000000000) hM hI26 (by norm_num)
  have f3 := icmul (2272040797/500000000) (23019885343/5000000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (1867749959/10000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (13274156741/10000000000) := isub (1867749959/10000000000) (13274156741/10000000000) (isub (9581504129/2000000000) (58714972681/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (137/256) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-15296013/5000000000) (-10420677/5000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (24416288781/10000000000) (24743955783/10000000000) hT hi26 (by norm_num)
  have hY := iadd (4877139351/2000000000) (24723114429/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (156590653/2500000000) (911961031/10000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-830043943/10000000000) (-406209217/5000000000) hM hi26 (by norm_num)
  have hYI := isub (719390523/5000000000) (871002487/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1254272461/5000000000) (-2469482421/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-488783171177/2500000000) (-390834523469/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8731460571/10000000000) (2456302643/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-2551956019/2000000000) (-8761568691/10000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (1490252/9765625) (108738087/625000000) hwi hi26 (by norm_num)
  have hZ := iadd (-11233762047/10000000000) (-7021759299/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (39147663/10000000000) (3206113/500000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-173103577817/5000000000) (-42691922221/1250000000) hw hi26 (by norm_num)
  have hZI := isub (341574525431/10000000000) (173135638947/5000000000) g3 g4 (by norm_num)
  have hPR2 : (1297661073/1250000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (10917236031/5000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2091537617/10000000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (6832305029/5000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1297661073/1250000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2091537617/10000000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (17/32) (137/256) (14309/1024) (2971773/16777216) (1297661073/1250000000) (2091537617/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (137/256) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (57209/4096) ≤ t) (h4 : t ≤ (114445/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57209/4096) ≤ t ∧ t ≤ (114445/8192) := ⟨h3, h4⟩
  have hM : (-119/256) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5788845/8388608) := rpow_mid 2 (by norm_num) rp248 rp249 h1 h2
  have hx2r : (19827128526300315963/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (7932722907928464713/819200000000000000) := imul_nn (19827128526300315963/2048000000000000000) (7932722907928464713/819200000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3563091/1048576) (3565997/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3481/1024) (1453/1048576) (by norm_num) hx2
  have hc2r : (-9673010733/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4832967569/5000000000) := cos_encl2 _ (3481/1024) (isub (-9673010733/10000000000) (-4832967569/5000000000) (imul_py (-4834738789/5000000000) (-9669468293/10000000000) pt294.1 hd2.1 (by norm_num)) (imul_nx (-706631/2000000000) (706631/2000000000) pt294.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-640786159/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2536344413/10000000000) := sin_encl2 _ (3481/1024) (iadd (-640786159/2500000000) (-2536344413/10000000000) (imul_py (-2549745749/10000000000) (-25497433/100000000) pt294.2 hd2.1 (by norm_num)) (imul_nx (-13398887/10000000000) (13398887/10000000000) pt294.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9673010733/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4832967569/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-640786159/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2536344413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-834398863/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1663067199/2500000000) := imul_px (-834398863/1250000000) (-1663067199/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1768785359/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1745557419/10000000000) := imul_px (-1768785359/10000000000) (-1745557419/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (415601137/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (836932801/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1768785359/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1745557419/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9319349/16777216) := rpow_mid 3 (by norm_num) rp250 rp251 h1 h2
  have hx3r : (31425255211180293101/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (25146136675344718111/1638400000000000000) := imul_nn (31425255211180293101/2048000000000000000) (25146136675344718111/1638400000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (22757/8192) (22787/8192) hx3r (by norm_num)
  have hd3 := dtrig _ (5693/2048) (15/8192) (by norm_num) hx3
  have hc3r : (-9359066903/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9346088627/10000000000) := cos_encl2 _ (5693/2048) (isub (-9359066903/10000000000) (-9346088627/10000000000) (imul_py (-1870517121/2000000000) (-374102797/400000000) pt295.1 hd3.1 (by norm_num)) (imul_px (-3240649/5000000000) (3240649/5000000000) pt295.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3522521849/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (444597247/1250000000) := sin_encl2 _ (5693/2048) (iadd (3522521849/10000000000) (444597247/1250000000) (imul_nn (707929389/2000000000) (44245661/125000000) pt295.2 hd3.1 (by norm_num)) (imul_nx (-2140637/1250000000) (2140637/1250000000) pt295.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9359066903/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9346088627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3522521849/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (444597247/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2599370801/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-323081133/625000000) := imul_px (-2599370801/5000000000) (-323081133/625000000) hp3 hc3 (by norm_num)
  have hi3 : (97414899/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (395141307/2000000000) := imul_nn (97414899/500000000) (395141307/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-936966253/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-455391731/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (179512621/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (57537279/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3994789/8388608) := rpow_mid 4 (by norm_num) rp252 rp253 h1 h2
  have hx4r : (39654257052627234111/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1586544581584676671/81920000000000000) := imul_nn (39654257052627234111/2048000000000000000) (1586544581584676671/81920000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (537737/1048576) (542583/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1055/2048) (2423/1048576) (by norm_num) hx4
  have hc4r : (8690846507/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1089204721/1250000000) := cos_encl2 _ (1055/2048) (isub (8690846507/10000000000) (1089204721/1250000000) (imul_nn (217555763/250000000) (1740450751/2000000000) pt296.1 hd4.1 (by norm_num)) (imul_px (-11384013/10000000000) (11384013/10000000000) pt296.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2453208193/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (309165441/625000000) := sin_encl2 _ (1055/2048) (iadd (2453208193/5000000000) (309165441/625000000) (imul_nn (615815643/1250000000) (2463269149/5000000000) pt296.2 hd4.1 (by norm_num)) (imul_px (-10054379/5000000000) (10054379/5000000000) pt296.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8690846507/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1089204721/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2453208193/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (309165441/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2058182953/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4149573363/10000000000) := imul_nn (2058182953/5000000000) (4149573363/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1161946947/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (235567227/1000000000) := imul_nn (1161946947/5000000000) (235567227/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (11212167/50000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2328006439/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (500681303/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1292910693/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7090255/16777216) := rpow_mid 5 (by norm_num) rp254 rp255 h1 h2
  have hx5r : (92074333532389050903/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (3683842437772448611/163840000000000000) := imul_nn (92074333532389050903/4096000000000000000) (3683842437772448611/163840000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3805835/1048576) (3811701/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7439/2048) (2933/1048576) (by norm_num) hx5
  have hc5r : (-4416532673/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8806666731/10000000000) := cos_encl2 _ (7439/2048) (isub (-4416532673/5000000000) (-8806666731/10000000000) (imul_py (-8819883291/10000000000) (-4409924393/5000000000) pt297.1 hd5.1 (by norm_num)) (imul_nx (-2636411/2000000000) (2636411/2000000000) pt297.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2368691397/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4688023693/10000000000) := sin_encl2 _ (7439/2048) (iadd (-2368691397/5000000000) (-4688023693/10000000000) (imul_py (-2356356231/5000000000) (-188507761/400000000) pt297.2 hd5.1 (by norm_num)) (imul_nx (-6167583/2500000000) (6167583/2500000000) pt297.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4416532673/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8806666731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2368691397/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4688023693/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1866480283/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-462309603/1250000000) := imul_px (-1866480283/5000000000) (-462309603/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-2002075437/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1968797901/10000000000) := imul_px (-2002075437/10000000000) (-1968797901/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-745263583/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-274094077/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (250665539/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (123404697/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3215567/8388608) := rpow_mid 6 (by norm_num) rp256 rp257 h1 h2
  have hx6r : (102504767475014365289/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (8202316498236264421/327680000000000000) := imul_nn (102504767475014365289/4096000000000000000) (8202316498236264421/327680000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3238013/524288) (3241347/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12655/2048) (1667/524288) (by norm_num) hx6
  have hc6r : (9942632557/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9949283503/10000000000) := cos_encl2 _ (12655/2048) (isub (9942632557/10000000000) (9949283503/10000000000) (imul_nn (2486483223/2500000000) (155405987/156250000) pt298.1 hd6.1 (by norm_num)) (imul_nx (-660067/2000000000) (660067/2000000000) pt298.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-106961163/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-251589719/2500000000) := sin_encl2 _ (12655/2048) (iadd (-106961163/1000000000) (-251589719/2500000000) (imul_py (-1037987877/10000000000) (-1037982629/10000000000) pt298.2 hd6.1 (by norm_num)) (imul_px (-31623753/10000000000) (31623753/10000000000) pt298.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9942632557/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9949283503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-106961163/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-251589719/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3784678923/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (953453413/2500000000) := imul_nn (3784678923/10000000000) (953453413/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-51251171/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-383072109/10000000000) := imul_px (-51251171/1250000000) (-383072109/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2294151757/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2443343267/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (9132171/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (14621961/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5921893/16777216) := rpow_mid 7 (by norm_num) rp258 rp259 h1 h2
  have hx7r : (111323573717251968211/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (11134984350436863339/409600000000000000) := imul_nn (111323573717251968211/4096000000000000000) (11134984350436863339/409600000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1072621/524288) (1076243/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4197/2048) (1811/524288) (by norm_num) hx7
  have hc7r : (-463532211/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2286985093/5000000000) := cos_encl2 _ (4197/2048) (isub (-463532211/1000000000) (-2286985093/5000000000) (imul_py (-1151164971/2500000000) (-1151158103/2500000000) pt299.1 hd7.1 (by norm_num)) (imul_px (-15331113/5000000000) (15331113/5000000000) pt299.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1107601883/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2223169733/2500000000) := sin_encl2 _ (4197/2048) (iadd (1107601883/1250000000) (2223169733/2500000000) (imul_nn (8876720519/10000000000) (8876773477/10000000000) pt299.2 hd7.1 (by norm_num)) (imul_nx (-3181091/2000000000) (3181091/2000000000) pt299.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-463532211/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2286985093/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1107601883/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2223169733/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-40903511/250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1602258003/10000000000) := imul_px (-40903511/250000000) (-1602258003/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3103936247/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3138869591/10000000000) := imul_nn (3103936247/10000000000) (3138869591/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (658011317/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (52567829/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3195257957/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3372820967/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (689185/2097152) := rpow_mid 8 (by norm_num) rp260 rp261 h1 h2
  have hx8r : (118962771157908247309/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (47596337447530160303/1638400000000000000) := imul_nn (118962771157908247309/4096000000000000000) (47596337447530160303/1638400000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4100877/1048576) (4108531/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8017/2048) (3827/1048576) (by norm_num) hx8
  have hc8r : (-7183967073/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7132950743/10000000000) := cos_encl2 _ (8017/2048) (isub (-7183967073/10000000000) (-7132950743/10000000000) (imul_py (-7158482747/10000000000) (-7158435069/10000000000) pt300.1 hd8.1 (by norm_num)) (imul_nx (-12742163/5000000000) (12742163/5000000000) pt300.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-700868501/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6956385707/10000000000) := sin_encl2 _ (8017/2048) (iadd (-700868501/1000000000) (-6956385707/10000000000) (imul_py (-1745639653/2500000000) (-1396502421/2000000000) pt300.2 hd8.1 (by norm_num)) (imul_nx (-13063199/5000000000) (13063199/5000000000) pt300.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7183967073/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7132950743/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-700868501/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6956385707/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2360860037/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1162564593/5000000000) := imul_px (-2360860037/10000000000) (-1162564593/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-460651453/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2267574251/10000000000) := imul_px (-460651453/2000000000) (-2267574251/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-21285609/125000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-742021961/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (223000173/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (276311679/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5176679/16777216) := rpow_mid 9 (by norm_num) rp262 rp263 h1 h2
  have hx9r : (31425255211193565589/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (50292273350669133679/1638400000000000000) := imul_nn (31425255211193565589/1024000000000000000) (50292273350669133679/1638400000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (22757/4096) (22787/4096) hx9r (by norm_num)
  have hd9 := dtrig _ (5693/1024) (15/4096) (by norm_num) hx9
  have hc9r : (7469874487/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7518418257/10000000000) := cos_encl2 _ (5693/1024) (isub (7469874487/10000000000) (7518418257/10000000000) (imul_nn (1498824249/2000000000) (7494171499/10000000000) pt301.1 hd9.1 (by norm_num)) (imul_nx (-12123379/5000000000) (12123379/5000000000) pt301.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6648425789/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3296746219/5000000000) := sin_encl2 _ (5693/1024) (iadd (-6648425789/10000000000) (-3296746219/5000000000) (imul_py (-6620981313/10000000000) (-3310468457/5000000000) pt301.2 hd9.1 (by norm_num)) (imul_px (-6861119/2500000000) (6861119/2500000000) pt301.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7469874487/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7518418257/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6648425789/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3296746219/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1142580443/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (579959719/2500000000) := imul_nn (1142580443/5000000000) (579959719/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-1025699561/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1008530401/5000000000) := imul_px (-1025699561/5000000000) (-1008530401/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (291156083/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (417897477/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-115939843/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-455907043/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (611609/2097152) := rpow_mid 10 (by norm_num) rp264 rp265 h1 h2
  have hx10r : (13172859058504282999/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (26351935096780567941/819200000000000000) := imul_nn (13172859058504282999/409600000000000000) (26351935096780567941/819200000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (390135/524288) (394249/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (383/512) (2057/524288) (by norm_num) hx10
  have hc10r : (7303444157/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1839218847/2500000000) := cos_encl2 _ (383/512) (isub (7303444157/10000000000) (1839218847/2500000000) (imul_nn (7330131563/10000000000) (3665093991/5000000000) pt302.1 hd10.1 (by norm_num)) (imul_px (-13343703/5000000000) (13343703/5000000000) pt302.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3386636039/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1707710797/2500000000) := sin_encl2 _ (383/512) (iadd (3386636039/5000000000) (1707710797/2500000000) (imul_nn (212563483/312500000) (680208381/1000000000) pt302.2 hd10.1 (by norm_num)) (imul_px (-14379689/5000000000) (14379689/5000000000) pt302.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7303444157/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1839218847/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3386636039/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1707710797/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (131930447/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2145543671/10000000000) := imul_nn (131930447/625000000) (2145543671/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1957653499/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (996066373/5000000000) := imul_nn (1957653499/10000000000) (996066373/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1346599659/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (23850709/80000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (798255069/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (54015933/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4649565/16777216) := rpow_mid 11 (by norm_num) rp266 rp267 h1 h2
  have hx11r : (68590595330734200853/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (54885424899102330807/1638400000000000000) := imul_nn (68590595330734200853/2048000000000000000) (54885424899102330807/1638400000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1088197/524288) (1092411/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4259/2048) (2107/524288) (by norm_num) hx11
  have hc11r : (-2453168381/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1209025677/2500000000) := cos_encl2 _ (4259/2048) (isub (-2453168381/5000000000) (-1209025677/2500000000) (imul_py (-1217809851/2500000000) (-2435600033/5000000000) pt303.1 hd11.1 (by norm_num)) (imul_px (-17548679/5000000000) (17548679/5000000000) pt303.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2178420379/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2188226239/2500000000) := sin_encl2 _ (4259/2048) (iadd (2178420379/2500000000) (2188226239/2500000000) (imul_nn (8733257973/10000000000) (8733328499/10000000000) pt303.2 hd11.1 (by norm_num)) (imul_nx (-19576457/10000000000) (19576457/10000000000) pt303.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2453168381/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1209025677/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2178420379/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2188226239/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1359720927/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1327759881/10000000000) := imul_px (-1359720927/10000000000) (-1327759881/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2392355463/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1212871091/5000000000) := imul_nn (2392355463/10000000000) (1212871091/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1333478391/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (206697343/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (797652633/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1753030421/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4438023/16777216) := rpow_mid 12 (by norm_num) rp268 rp269 h1 h2
  have hx12r : (142159024527668087167/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (56877028307017971877/1638400000000000000) := imul_nn (142159024527668087167/4096000000000000000) (56877028307017971877/1638400000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3450633/1048576) (3459319/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1687/512) (4343/1048576) (by norm_num) hx12
  have hc12r : (-4944503307/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-617266897/625000000) := cos_encl2 _ (1687/512) (isub (-4944503307/5000000000) (-617266897/625000000) (imul_py (-9882680867/10000000000) (-9882596099/10000000000) pt304.1 hd12.1 (by norm_num)) (imul_nx (-6325747/10000000000) (6325747/10000000000) pt304.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-392055881/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-92896631/625000000) := sin_encl2 _ (1687/512) (iadd (-392055881/2500000000) (-92896631/625000000) (imul_py (-1527291361/10000000000) (-1527278259/10000000000) pt304.2 hd12.1 (by norm_num)) (imul_nx (-40932163/10000000000) (40932163/10000000000) pt304.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4944503307/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-617266897/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-392055881/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-92896631/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2615907121/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-323412343/1250000000) := imul_px (-2615907121/10000000000) (-323412343/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (-414837127/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-194689961/5000000000) := imul_px (-414837127/10000000000) (-194689961/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-128242873/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-23343/250000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (555154681/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (77917023/250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4251933/16777216) := rpow_mid 13 (by norm_num) rp270 rp271 h1 h2
  have hx13r : (146738187790963408191/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (5870912584295756027/163840000000000000) := imul_nn (146738187790963408191/4096000000000000000) (5870912584295756027/163840000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4622985/1048576) (4631927/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4519/1024) (4471/1048576) (by norm_num) hx13
  have hc13r : (-1494643109/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-581554621/2000000000) := cos_encl2 _ (4519/1024) (isub (-1494643109/5000000000) (-581554621/2000000000) (imul_py (-368567883/1250000000) (-2948516259/10000000000) pt305.1 hd13.1 (by norm_num)) (imul_nx (-20371577/5000000000) (20371577/5000000000) pt305.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-597999653/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9542763129/10000000000) := sin_encl2 _ (4519/1024) (iadd (-597999653/625000000) (-9542763129/10000000000) (imul_py (-477771111/500000000) (-9555335357/10000000000) pt305.2 hd13.1 (by norm_num)) (imul_nx (-3143057/2500000000) (3143057/2500000000) pt305.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1494643109/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-581554621/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-597999653/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9542763129/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-378794811/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-729583757/10000000000) := imul_px (-378794811/5000000000) (-729583757/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2424864253/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2394356343/10000000000) := imul_px (-2424864253/10000000000) (-2394356343/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-127501147/625000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1663303757/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (10965911/312500000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (722324577/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1021651/4194304) := rpow_mid 14 (by norm_num) rp272 rp273 h1 h2
  have hx14r : (1887222884623820411/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (7550672902198012891/204800000000000000) := imul_nn (1887222884623820411/51200000000000000) (7550672902198012891/204800000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2854163/524288) (2858733/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5579/1024) (2285/524288) (by norm_num) hx14
  have hc14r : (3339914259/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1686126167/2500000000) := cos_encl2 _ (5579/1024) (isub (3339914259/5000000000) (1686126167/2500000000) (imul_nn (3356067359/5000000000) (1678049617/2500000000) pt306.1 hd14.1 (by norm_num)) (imul_nx (-161531/50000000) (161531/50000000) pt306.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7441837057/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3691629609/5000000000) := sin_encl2 _ (5579/1024) (iadd (-7441837057/10000000000) (-3691629609/5000000000) (imul_py (-3706291669/5000000000) (-7412512937/10000000000) pt306.2 hd14.1 (by norm_num)) (imul_px (-29253719/10000000000) (29253719/10000000000) pt306.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3339914259/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1686126167/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7441837057/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3691629609/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1610387697/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (821415179/5000000000) := imul_nn (1610387697/10000000000) (821415179/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-362537397/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-222496539/1250000000) := imul_px (-362537397/2000000000) (-222496539/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-85926131/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-20473399/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1461777833/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-211529547/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1969235/8388608) := rpow_mid 15 (by norm_num) rp274 rp275 h1 h2
  have hx15r : (154924843954802612639/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (242127191613472451/6400000000000000) := imul_nn (154924843954802612639/4096000000000000000) (242127191613472451/6400000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (130371/1048576) (139965/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (33/256) (4797/1048576) (by norm_num) hx15
  have hc15r : (7928837/8000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4961455867/5000000000) := cos_encl2 _ (33/256) (isub (7928837/8000000) (4961455867/5000000000) (imul_nn (77475993/78125000) (61981443/62500000) pt307.1 hd15.1 (by norm_num)) (imul_px (-2940427/5000000000) (2940427/5000000000) pt307.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (6200569/50000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1330863637/10000000000) := sin_encl2 _ (33/256) (iadd (6200569/50000000) (1330863637/10000000000) (imul_nn (160685249/1250000000) (257099089/2000000000) pt307.2 hd15.1 (by norm_num)) (imul_px (-354439/78125000) (354439/78125000) pt307.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (7928837/8000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4961455867/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (6200569/50000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1330863637/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2302144479/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1164707249/5000000000) := imul_nn (2302144479/10000000000) (1164707249/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (144027233/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (31242171/1000000000) := imul_nn (144027233/5000000000) (31242171/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (58516057/312500000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2308941099/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1173723367/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-29809041/400000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3804765/16777216) := rpow_mid 16 (by norm_num) rp276 rp277 h1 h2
  have hx16r : (79308514105280955989/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (15865445815841708241/409600000000000000) := imul_nn (79308514105280955989/2048000000000000000) (15865445815841708241/409600000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (537737/524288) (542583/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1055/1024) (2423/524288) (by norm_num) hx16
  have hc16r : (5106162499/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1296367677/2500000000) := cos_encl2 _ (1055/1024) (isub (5106162499/10000000000) (1296367677/2500000000) (imul_nn (2572894563/5000000000) (5145844081/10000000000) pt308.1 hd16.1 (by norm_num)) (imul_px (-39626627/10000000000) (39626627/10000000000) pt308.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8550524163/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2149544707/2500000000) := sin_encl2 _ (1055/1024) (iadd (8550524163/10000000000) (2149544707/2500000000) (imul_nn (8574305711/10000000000) (53589983/62500000) pt308.2 hd16.1 (by norm_num)) (imul_px (-5945387/2500000000) (5945387/2500000000) pt308.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5106162499/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1296367677/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8550524163/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2149544707/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (286377173/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (146996211/1250000000) := imul_nn (286377173/2500000000) (146996211/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (479552881/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (974954661/5000000000) := imul_nn (479552881/2500000000) (974954661/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (754505629/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3484910787/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (744488157/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1204683297/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1841653/8388608) := rpow_mid 17 (by norm_num) rp278 rp279 h1 h2
  have hx17r : (40521325550014571171/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (64849420232123213679/1638400000000000000) := imul_nn (40521325550014571171/1024000000000000000) (64849420232123213679/1638400000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (981501/524288) (986627/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (961/512) (2563/524288) (by norm_num) hx17
  have hc17r : (-61211519/200000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-593463137/2000000000) := cos_encl2 _ (961/512) (isub (-61211519/200000000) (-593463137/2000000000) (imul_py (-120558553/400000000) (-301392781/1000000000) pt309.1 hd17.1 (by norm_num)) (imul_px (-372897/80000000) (372897/80000000) pt309.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4760070779/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4774861613/5000000000) := sin_encl2 _ (961/512) (iadd (4760070779/5000000000) (4774861613/5000000000) (imul_nn (381395017/400000000) (9534989359/10000000000) pt309.2 hd17.1 (by norm_num)) (imul_nx (-14733867/10000000000) (14733867/10000000000) pt309.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-61211519/200000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-593463137/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4760070779/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4774861613/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-167981353/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-161069957/2500000000) := imul_px (-167981353/2500000000) (-161069957/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (2067065261/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2096566729/10000000000) := imul_nn (2067065261/10000000000) (2096566729/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (146631069/625000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2840630959/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1405776709/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1650625013/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (446543/2097152) := rpow_mid 18 (by norm_num) rp280 rp281 h1 h2
  have hx18r : (20669409737178483727/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3307885958325290317/81920000000000000) := imul_nn (20669409737178483727/512000000000000000) (3307885958325290317/81920000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1400281/524288) (1405479/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (685/256) (2599/524288) (by norm_num) hx18
  have hc18r : (-1119604919/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-445609963/500000000) := cos_encl2 _ (685/256) (isub (-1119604919/1250000000) (-445609963/500000000) (imul_py (-2233643549/2500000000) (-279202013/312500000) pt310.1 hd18.1 (by norm_num)) (imul_px (-5566289/2500000000) (5566289/2500000000) pt310.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (2223566693/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2267884751/5000000000) := sin_encl2 _ (685/256) (iadd (2223566693/5000000000) (2267884751/5000000000) (imul_nn (89828477/200000000) (2245739519/5000000000) pt310.2 hd18.1 (by norm_num)) (imul_nx (-1384077/312500000) (1384077/312500000) pt310.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1119604919/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-445609963/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (2223566693/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2267884751/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-953582267/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-46908789/250000000) := imul_px (-953582267/5000000000) (-46908789/250000000) hp18 hc18 (by norm_num)
  have hi18 : (18725761/200000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (241448417/2500000000) := imul_nn (18725761/200000000) (241448417/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (43893257/1000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (964279399/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (936960367/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2133521847/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3470461/16777216) := rpow_mid 19 (by norm_num) rp282 rp283 h1 h2
  have hx19r : (168448409559079032291/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (8424407974270144213/204800000000000000) := imul_nn (168448409559079032291/4096000000000000000) (8424407974270144213/204800000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1796015/524288) (1801297/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3513/1024) (2641/524288) (by norm_num) hx19
  have hc19r : (-1199931177/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2392652219/2500000000) := cos_encl2 _ (3513/1024) (isub (-1199931177/1250000000) (-2392652219/2500000000) (imul_py (-9585089951/10000000000) (-9584968341/10000000000) pt311.1 hd19.1 (by norm_num)) (imul_nx (-2871893/2000000000) (2871893/2000000000) pt311.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2898905901/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2802303637/10000000000) := sin_encl2 _ (3513/1024) (iadd (-2898905901/10000000000) (-2802303637/10000000000) (imul_py (-2850622853/10000000000) (-570117337/2000000000) pt311.2 hd19.1 (by norm_num)) (imul_nx (-6035381/1250000000) (6035381/1250000000) pt311.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1199931177/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2392652219/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2898905901/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2802303637/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-992849911/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-7644889/39062500) := imul_px (-992849911/5000000000) (-7644889/39062500) hp19 hc19 (by norm_num)
  have hi19 : (-299827453/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-573042419/10000000000) := imul_px (-299827453/5000000000) (-573042419/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-386691813/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-198562437/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1574093281/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (147760051/400000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3376493/16777216) := rpow_mid 20 (by norm_num) rp284 rp285 h1 h2
  have hx20r : (171382847637696380241/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (68569316009397808543/1638400000000000000) := imul_nn (171382847637696380241/4096000000000000000) (68569316009397808543/1638400000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1085905/262144) (1088559/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (4247/1024) (1327/262144) (by norm_num) hx20
  have hc20r : (-5396306303/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5310725913/10000000000) := cos_encl2 _ (4247/1024) (isub (-5396306303/10000000000) (-5310725913/10000000000) (imul_py (-1070710081/2000000000) (-5353481811/10000000000) pt312.1 hd20.1 (by norm_num)) (imul_nx (-21377949/5000000000) (21377949/5000000000) pt312.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8473371479/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1052382851/1250000000) := sin_encl2 _ (4247/1024) (iadd (-8473371479/10000000000) (-1052382851/1250000000) (imul_py (-8446271253/10000000000) (-4223081517/5000000000) pt312.2 hd20.1 (by norm_num)) (imul_nx (-13550113/5000000000) (13550113/5000000000) pt312.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5396306303/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5310725913/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8473371479/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1052382851/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-543015911/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-66023289/625000000) := imul_px (-543015911/5000000000) (-66023289/625000000) hp20 hc20 (by norm_num)
  have hi20 : (-852652773/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-837330679/5000000000) := imul_px (-852652773/5000000000) (-837330679/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1316399537/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2049184809/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (180360127/1250000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2019339917/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3289473/16777216) := rpow_mid 21 (by norm_num) rp286 rp287 h1 h2
  have hx21r : (174174084139665415529/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (435537962981699753/10240000000000000) := imul_nn (174174084139665415529/4096000000000000000) (435537962981699753/10240000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5058177/1048576) (5069183/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4945/1024) (5503/1048576) (by norm_num) hx21
  have hc21r : (222467639/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1216601557/10000000000) := cos_encl2 _ (4945/1024) (isub (222467639/2000000000) (1216601557/10000000000) (imul_nn (1164461857/10000000000) (232895579/2000000000) pt313.1 hd21.1 (by norm_num)) (imul_nx (-26061831/5000000000) (26061831/5000000000) pt313.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-621129963/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2481430027/2500000000) := sin_encl2 _ (4945/1024) (iadd (-621129963/625000000) (-2481430027/2500000000) (imul_py (-4965984073/5000000000) (-993183137/1000000000) pt313.2 hd21.1 (by norm_num)) (imul_px (-3055631/5000000000) (3055631/5000000000) pt313.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (222467639/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1216601557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-621129963/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2481430027/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (215515087/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (59634119/2500000000) := imul_nn (215515087/10000000000) (59634119/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-1948538059/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-961552183/5000000000) := imul_px (-1948538059/10000000000) (-961552183/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2417283987/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1810648333/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-505657043/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (96235551/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3170077/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3208591/16777216) := rpow_mid 22 (by norm_num) rp288 rp289 h1 h2
  have hx22r : (176835447714121951957/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (70750870714939026357/1638400000000000000) := imul_nn (176835447714121951957/4096000000000000000) (70750870714939026357/1638400000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2869549/524288) (2875091/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (2805/512) (2771/524288) (by norm_num) hx22
  have hc22r : (6895310469/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6971578699/10000000000) := cos_encl2 _ (2805/512) (isub (6895310469/10000000000) (6971578699/10000000000) (imul_nn (6933396163/10000000000) (1386698601/2000000000) pt314.1 hd22.1 (by norm_num)) (imul_nx (-19042847/5000000000) (19042847/5000000000) pt314.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3621330951/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-896158823/1250000000) := sin_encl2 _ (2805/512) (iadd (-3621330951/5000000000) (-896158823/1250000000) (imul_py (-7206016567/10000000000) (-7205915919/10000000000) pt314.2 hd22.1 (by norm_num)) (imul_px (-7329067/2000000000) (7329067/2000000000) pt314.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6895310469/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6971578699/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3621330951/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-896158823/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (130287797/1000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (666646501/5000000000) := imul_nn (130287797/1000000000) (666646501/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1385136831/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1354643093/10000000000) := imul_px (-1385136831/10000000000) (-1354643093/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1114406017/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-477355331/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-945396937/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-629203771/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1547509/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (783291/4194304) := rpow_mid 23 (by norm_num) rp290 rp291 h1 h2
  have hx23r : (89689244299518368527/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (71768327108422845783/1638400000000000000) := imul_nn (89689244299518368527/2048000000000000000) (71768327108422845783/1638400000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3195227/524288) (3200677/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (3123/512) (2725/524288) (by norm_num) hx23
  have hc23r : (4911175677/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9841459967/10000000000) := cos_encl2 _ (3123/512) (isub (4911175677/5000000000) (9841459967/10000000000) (imul_nn (9831839259/10000000000) (4915986031/5000000000) pt315.1 hd23.1 (by norm_num)) (imul_nx (-1897581/2000000000) (1897581/2000000000) pt315.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1876567717/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1774339217/10000000000) := sin_encl2 _ (3123/512) (iadd (-1876567717/10000000000) (-1774339217/10000000000) (imul_py (-456366449/2500000000) (-912720569/5000000000) pt315.2 hd23.1 (by norm_num)) (imul_px (-51101921/10000000000) (51101921/10000000000) pt315.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4911175677/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9841459967/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1876567717/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1774339217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (362400463/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1837903743/10000000000) := imul_nn (362400463/2000000000) (1837903743/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-350451137/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-327325571/10000000000) := imul_px (-350451137/10000000000) (-327325571/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (348798149/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (340137103/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2241245011/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1585733113/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3024819/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3062609/16777216) := rpow_mid 24 (by norm_num) rp292 rp293 h1 h2
  have hx24r : (181813281580321580209/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (72742474122854667427/1638400000000000000) := imul_nn (181813281580321580209/4096000000000000000) (72742474122854667427/1638400000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (425413/1048576) (436795/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (421/1024) (5691/1048576) (by norm_num) hx24
  have hc24r : (9144861501/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9188377187/10000000000) := cos_encl2 _ (421/1024) (isub (9144861501/10000000000) (9188377187/10000000000) (imul_nn (9166551839/10000000000) (9166686849/10000000000) pt316.1 hd24.1 (by norm_num)) (imul_px (-10845169/5000000000) (10845169/5000000000) pt316.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (3946670203/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (809246179/2000000000) := sin_encl2 _ (421/1024) (iadd (3946670203/10000000000) (809246179/2000000000) (imul_nn (1998210559/5000000000) (199823999/500000000) pt316.2 hd24.1 (by norm_num)) (imul_px (-9950183/2000000000) (9950183/2000000000) pt316.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9144861501/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9188377187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (3946670203/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (809246179/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (164875691/1000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (6551949/39062500) := imul_nn (164875691/1000000000) (6551949/39062500) hp24 hc24 (by norm_num)
  have hi24 : (177889511/2500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (738622139/10000000000) := imul_nn (177889511/2500000000) (738622139/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (293294151/1250000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (759461839/2500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1529686967/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-423555487/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2958983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2996429/16777216) := rpow_mid 25 (by norm_num) rp347 rp348 h1 h2
  have hx25r : (23018583383103856063/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (73676848755428807011/1638400000000000000) := imul_nn (23018583383103856063/512000000000000000) (73676848755428807011/1638400000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (255701/262144) (258603/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (2009/2048) (1451/262144) (by norm_num) hx25
  have hc25r : (551619103/1000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5608273359/10000000000) := cos_encl2 _ (2009/2048) (isub (551619103/1000000000) (5608273359/10000000000) (imul_nn (556218959/1000000000) (5562274799/10000000000) pt317.1 hd25.1 (by norm_num)) (imul_px (-287491/62500000) (287491/62500000) pt317.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1655877117/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (260659021/312500000) := sin_encl2 _ (2009/2048) (iadd (1655877117/2000000000) (260659021/312500000) (imul_nn (2077543369/2500000000) (8310300781/10000000000) pt317.2 hd25.1 (by norm_num)) (imul_px (-30787891/10000000000) (30787891/10000000000) pt317.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (551619103/1000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5608273359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1655877117/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (260659021/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (121610727/1250000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (500821857/5000000000) := imul_nn (121610727/1250000000) (500821857/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (1460228037/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1489727497/10000000000) := imul_nn (1460228037/10000000000) (1489727497/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (207452439/625000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (403949107/1000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-6945893/1000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (642616523/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have e1 := imul_py (-938866089/5000000000) (-1529961737/10000000000) hM hS25 (by norm_num)
  have e2 := imul_px (-485182327/5000000000) (8977569333/10000000000) hT hI25 (by norm_num)
  have e3 := icmul (121610727/50000000) (500821857/200000000) (((25:ℕ)):ℝ) (by positivity) hr25 (by norm_num)
  have hPR : (2684256071/1250000000) ≤ PRe 25 σ t ∧ PRe 25 σ t ≤ (16244350223/5000000000) := iadd (2684256071/1250000000) (16244350223/5000000000) (iadd (-44501513/156250000) (1861901899/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (11589986897/2500000000) (5643305121/1000000000) hT hS25 (by norm_num)
  have f2 := imul_nx (-11948651/400000000) (645751/200000000) hM hI25 (by norm_num)
  have f3 := icmul (1460228037/400000000) (1489727497/400000000) (((25:ℕ)):ℝ) (by positivity) hi25 (by norm_num)
  have hPI : (9084472613/10000000000) ≤ PIm 25 σ t ∧ PIm 25 σ t ≤ (31603229/15625000) := isub (9084472613/10000000000) (31603229/15625000) (isub (23163830019/5000000000) (11346353497/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (137/256) ≤ σ ∧ σ ≤ (69/128) := ⟨h1, h2⟩
  have h2s : (9/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-465607821/10000000000) (-89687911/2000000000) hM hr25 (by norm_num)
  have u2 := imul_nn (5098766221/2500000000) (5202998761/2500000000) hT hi25 (by norm_num)
  have hY := iadd (19929457063/10000000000) (20363555489/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2717667219/2000000000) (13993300153/10000000000) hT hr25 (by norm_num)
  have v2 := imul_py (-692490517/10000000000) (-33653693/500000000) hM hi25 (by norm_num)
  have hYI := isub (2852281991/2000000000) (1468579067/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-125289917/500000000) (-2466735839/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-390841786653/2000000000) (-48831227079/250000000) hm hsq (by norm_num)
  have hwi := imul_nn (4910287857/5000000000) (2182865143/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-39148421877/2000000000) (-47507208203/2500000000) hw hr25 (by norm_num)
  have g2 := imul_nn (1434027999/10000000000) (1625937113/10000000000) hwi hi25 (by norm_num)
  have hZ := iadd (-97154040693/5000000000) (-188402895699/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (955429881/10000000000) (43729063/400000000) hwi hr25 (by norm_num)
  have g4 := imul_py (-291123878277/10000000000) (-285218907447/10000000000) hw hi25 (by norm_num)
  have hZI := isub (17885896083/625000000) (73054276213/2500000000) g3 g4 (by norm_num)
  have hPR2 : (5322288609/5000000000) ≤ PRe2 25 σ t ∧ PRe2 25 σ t ≤ (21895962263/10000000000) := PRe2_encl 25 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (539098347/2000000000) ≤ PIm2 25 σ t ∧ PIm2 25 σ t ≤ (70347093/50000000) := PIm2_encl 25 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5322288609/5000000000)^2 ≤ PRe2 25 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (539098347/2000000000)^2 ≤ PIm2 25 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 25 σ t (137/256) (69/128) (114445/8192) (2996429/16777216) (5322288609/5000000000) (539098347/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp25.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (137/256) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (114445/8192) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114445/8192) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-119/256) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5788845/8388608) := rpow_mid 2 (by norm_num) rp248 rp249 h1 h2
  have hx2r : (7932722907907635723/819200000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (7932722907907635723/819200000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3565299/1048576) (3567885/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3483/1024) (1293/1048576) (by norm_num) hx2
  have hc2r : (-4833823271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9661304441/10000000000) := cos_encl2 _ (3483/1024) (isub (-4833823271/5000000000) (-9661304441/10000000000) (imul_py (-4832239583/5000000000) (-9664471817/10000000000) pt320.1 hd2.1 (by norm_num)) (imul_nx (-197961/625000000) (197961/625000000) pt320.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-51610877/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-127835367/500000000) := sin_encl2 _ (3483/1024) (iadd (-51610877/200000000) (-127835367/500000000) (imul_py (-642156643/2500000000) (-1284312309/5000000000) pt320.2 hd2.1 (by norm_num)) (imul_nx (-5958639/5000000000) (5958639/5000000000) pt320.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4833823271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9661304441/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-51610877/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-127835367/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6671489161/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1662270467/2500000000) := imul_px (-6671489161/10000000000) (-1662270467/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-44519807/250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-439892887/2500000000) := imul_px (-44519807/250000000) (-439892887/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3328510839/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (837729533/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-44519807/250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-439892887/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9319349/16777216) := rpow_mid 3 (by norm_num) rp250 rp251 h1 h2
  have hx3r : (12573068337651518621/819200000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (12573068337651518621/819200000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2916267/1048576) (2920533/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1425/512) (2133/1048576) (by norm_num) hx3
  have hc3r : (-9371764623/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2339368687/2500000000) := cos_encl2 _ (1425/512) (isub (-9371764623/10000000000) (-2339368687/2500000000) (imul_py (-4682314687/5000000000) (-9364609997/10000000000) pt321.1 hd3.1 (by norm_num)) (imul_px (-7135249/10000000000) (7135249/10000000000) pt321.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3488608751/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (220419677/625000000) := sin_encl2 _ (1425/512) (iadd (3488608751/10000000000) (220419677/625000000) (imul_nn (1753829081/5000000000) (3507665421/10000000000) pt321.2 hd3.1 (by norm_num)) (imul_nx (-19049411/10000000000) (19049411/10000000000) pt321.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9371764623/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2339368687/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3488608751/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (220419677/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5205794887/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5175595763/10000000000) := imul_px (-5205794887/10000000000) (-5175595763/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1929540731/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (391801433/2000000000) := imul_nn (1929540731/10000000000) (391801433/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-117330253/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1824677631/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (148748451/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (199435617/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3994789/8388608) := rpow_mid 4 (by norm_num) rp252 rp253 h1 h2
  have hx4r : (15865445815825914831/819200000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (15865445815825914831/819200000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (271081/524288) (273687/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (133/256) (1303/524288) (by norm_num) hx4
  have hc4r : (8668154431/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8692858697/10000000000) := cos_encl2 _ (133/256) (isub (8668154431/10000000000) (8692858697/10000000000) (imul_nn (8680493159/10000000000) (8680519969/10000000000) pt322.1 hd4.1 (by norm_num)) (imul_px (-1542341/1250000000) (1542341/1250000000) pt322.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (988628823/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4986306413/10000000000) := sin_encl2 _ (133/256) (iadd (988628823/2000000000) (4986306413/10000000000) (imul_nn (4964717597/10000000000) (4964732931/10000000000) pt322.2 hd4.1 (by norm_num)) (imul_px (-10786741/5000000000) (10786741/5000000000) pt322.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8668154431/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8692858697/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (988628823/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4986306413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (513202243/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2069839019/5000000000) := imul_nn (513202243/1250000000) (2069839019/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2341289757/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2374558689/10000000000) := imul_nn (2341289757/10000000000) (2374558689/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (278541737/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2315000407/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (38906847/156250000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1286997153/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7090255/16777216) := rpow_mid 5 (by norm_num) rp254 rp255 h1 h2
  have hx5r : (36838424377682759463/1638400000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (36838424377682759463/1638400000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3811397/1048576) (3817403/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3725/1024) (3003/1048576) (by norm_num) hx5
  have hc5r : (-2202018977/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8780775569/10000000000) := cos_encl2 _ (3725/1024) (isub (-2202018977/2500000000) (-8780775569/10000000000) (imul_py (-2198610943/2500000000) (-1758881541/2000000000) pt323.1 hd5.1 (by norm_num)) (imul_nx (-1704017/1250000000) (1704017/1250000000) pt323.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-18692199/39062500) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-591851361/1250000000) := sin_encl2 _ (3725/1024) (iadd (-18692199/39062500) (-591851361/1250000000) (imul_py (-4760016677/10000000000) (-951999431/2000000000) pt323.2 hd5.1 (by norm_num)) (imul_nx (-25186267/10000000000) (25186267/10000000000) pt323.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2202018977/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8780775569/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-18692199/39062500) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-591851361/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3722399727/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1843801743/5000000000) := imul_px (-3722399727/10000000000) (-1843801743/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-505571203/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-994223403/5000000000) := imul_px (-505571203/2500000000) (-994223403/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1494065831/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1372603079/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (116938349/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (234219/4000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3215567/8388608) := rpow_mid 6 (by norm_num) rp256 rp257 h1 h2
  have hx6r : (41011582491139572569/1638400000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (41011582491139572569/1638400000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3241109/524288) (3244395/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12667/2048) (1643/524288) (by norm_num) hx6
  have hc6r : (1989755071/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9954964497/10000000000) := cos_encl2 _ (12667/2048) (isub (1989755071/2000000000) (9954964497/10000000000) (imul_nn (2487961373/2500000000) (248797359/250000000) pt324.1 hd6.1 (by norm_num)) (imul_nx (-3070137/10000000000) (3070137/10000000000) pt324.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1010880133/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-948501349/10000000000) := sin_encl2 _ (12667/2048) (iadd (-1010880133/10000000000) (-948501349/10000000000) (imul_py (-979693147/10000000000) (-195937667/2000000000) pt324.2 hd6.1 (by norm_num)) (imul_px (-15593493/5000000000) (15593493/5000000000) pt324.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1989755071/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9954964497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1010880133/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-948501349/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3787017189/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3815991321/10000000000) := imul_nn (3787017189/10000000000) (3815991321/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-38749609/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-361048549/10000000000) := imul_px (-38749609/1000000000) (-361048549/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1146475679/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1221694121/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (40128653/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (224498951/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5921893/16777216) := rpow_mid 7 (by norm_num) rp258 rp259 h1 h2
  have hx7r : (44539937401705680931/1638400000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (44539937401705680931/1638400000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2151967/1048576) (2159073/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2105/1024) (3553/1048576) (by norm_num) hx7
  have hc7r : (-4690891903/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4630908229/10000000000) := cos_encl2 _ (2105/1024) (isub (-4690891903/10000000000) (-4630908229/10000000000) (imul_py (-932182689/2000000000) (-4660886687/10000000000) pt325.1 hd7.1 (by norm_num)) (imul_px (-14989229/5000000000) (14989229/5000000000) pt325.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2207880547/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8863159103/10000000000) := sin_encl2 _ (2105/1024) (iadd (2207880547/2500000000) (8863159103/10000000000) (imul_nn (35389261/40000000) (8847366041/10000000000) pt325.2 hd7.1 (by norm_num)) (imul_nx (-7896531/5000000000) (7896531/5000000000) pt325.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4690891903/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4630908229/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2207880547/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8863159103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1655755039/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1622203353/10000000000) := imul_px (-1655755039/10000000000) (-1622203353/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (96677343/312500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (782112477/2500000000) := imul_nn (96677343/312500000) (782112477/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (637196319/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (821184889/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1586966141/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3352948859/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (689185/2097152) := rpow_mid 8 (by norm_num) rp260 rp261 h1 h2
  have hx8r : (47596337447488364989/1638400000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (47596337447488364989/1638400000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4108063/1048576) (4115681/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8031/2048) (3809/1048576) (by norm_num) hx8
  have hc8r : (-3568062577/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1416998997/2000000000) := cos_encl2 _ (8031/2048) (isub (-3568062577/5000000000) (-1416998997/2000000000) (imul_py (-7110583527/10000000000) (-1777634153/2500000000) pt326.1 hd8.1 (by norm_num)) (imul_nx (-25541627/10000000000) (25541627/10000000000) pt326.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7057159543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1401090823/2000000000) := sin_encl2 _ (8031/2048) (iadd (-7057159543/10000000000) (-1401090823/2000000000) (imul_py (-281253201/400000000) (-7031283633/10000000000) pt326.2 hd8.1 (by norm_num)) (imul_nx (-12914759/5000000000) (12914759/5000000000) pt326.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3568062577/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1416998997/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7057159543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1401090823/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1172568897/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-28868713/125000000) := imul_px (-1172568897/5000000000) (-28868713/125000000) hp8 hc8 (by norm_num)
  have hi8 : (-2319187403/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-35680767/156250000) := imul_px (-2319187403/10000000000) (-35680767/156250000) hp8 hs8 (by norm_num)
  have hS8 : (-68317659/400000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1488312151/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (854744879/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1069379771/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5176679/16777216) := rpow_mid 9 (by norm_num) rp262 rp263 h1 h2
  have hx9r : (12573068337656828869/409600000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (12573068337656828869/409600000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2916731/524288) (2920581/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11401/2048) (1925/524288) (by norm_num) hx9
  have hc9r : (3759152507/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7566571291/10000000000) := cos_encl2 _ (11401/2048) (isub (3759152507/5000000000) (7566571291/10000000000) (imul_nn (1885603183/2500000000) (7542463573/10000000000) pt327.1 hd9.1 (by norm_num)) (imul_nx (-12053859/5000000000) (12053859/5000000000) pt327.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6593608523/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1634544437/2500000000) := sin_encl2 _ (11401/2048) (iadd (-6593608523/10000000000) (-1634544437/2500000000) (imul_py (-1313183053/2000000000) (-3282935503/5000000000) pt327.2 hd9.1 (by norm_num)) (imul_px (-13846629/5000000000) (13846629/5000000000) pt327.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3759152507/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7566571291/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6593608523/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1634544437/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2299976603/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2334696693/10000000000) := imul_nn (2299976603/10000000000) (2334696693/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2034485029/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2000139103/10000000000) := imul_px (-2034485029/10000000000) (-2000139103/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (74004391/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (423192271/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-23594803/200000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-232689833/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (611609/2097152) := rpow_mid 10 (by norm_num) rp264 rp265 h1 h2
  have hx10r : (5270387019351929479/163840000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (5270387019351929479/163840000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (394243/524288) (398333/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (387/512) (2045/524288) (by norm_num) hx10
  have hc10r : (7250013909/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3651788911/5000000000) := cos_encl2 _ (387/512) (isub (7250013909/10000000000) (3651788911/5000000000) (imul_nn (7276768187/10000000000) (909602943/1250000000) pt328.1 hd10.1 (by norm_num)) (imul_px (-13377139/5000000000) (13377139/5000000000) pt328.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3415353553/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6887526193/10000000000) := sin_encl2 _ (387/512) (iadd (3415353553/5000000000) (6887526193/10000000000) (imul_nn (10717329/15625000) (6859142739/10000000000) pt328.2 hd10.1 (by norm_num)) (imul_px (-14191727/5000000000) (14191727/5000000000) pt328.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7250013909/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3651788911/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3415353553/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6887526193/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2095444407/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2130000081/10000000000) := imul_nn (2095444407/10000000000) (2130000081/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (197425373/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1004331829/5000000000) := imul_nn (197425373/1000000000) (1004331829/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (537495907/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2976384623/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (39725679/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (538952163/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4649565/16777216) := rpow_mid 11 (by norm_num) rp266 rp267 h1 h2
  have hx11r : (27442712449530233413/819200000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (27442712449530233413/819200000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (546155/262144) (548245/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4275/2048) (1045/262144) (by norm_num) hx11
  have hc11r : (-2486990297/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4904618523/10000000000) := cos_encl2 _ (4275/2048) (isub (-2486990297/5000000000) (-4904618523/10000000000) (imul_py (-2469659591/5000000000) (-987855987/2000000000) pt329.1 hd11.1 (by norm_num)) (imul_px (-8665353/2500000000) (8665353/2500000000) pt329.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1084405853/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2178673927/2500000000) := sin_encl2 _ (4275/2048) (iadd (1084405853/1250000000) (2178673927/2500000000) (imul_nn (4347468361/5000000000) (869500581/1000000000) pt329.2 hd11.1 (by norm_num)) (imul_nx (-9844949/5000000000) (9844949/5000000000) pt329.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2486990297/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4904618523/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1084405853/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2178673927/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-689233723/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-134657101/1000000000) := imul_px (-689233723/5000000000) (-134657101/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (595450789/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (603788259/2500000000) := imul_nn (595450789/2500000000) (603788259/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1309012089/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1629813613/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (49629949/156250000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1746528681/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4438023/16777216) := rpow_mid 12 (by norm_num) rp268 rp269 h1 h2
  have hx12r : (56877028306976085007/1638400000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35556529251829269937/1024000000000000000) := imul_nn (56877028306976085007/1638400000000000000) (35556529251829269937/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3459307/1048576) (3468053/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6765/2048) (4373/1048576) (by norm_num) hx12
  have hc12r : (-4938187083/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-38526819/39062500) := cos_encl2 _ (6765/2048) (isub (-4938187083/5000000000) (-38526819/39062500) (imul_py (-986966283/1000000000) (-9869577/10000000) pt330.1 hd12.1 (by norm_num)) (imul_nx (-838917/1250000000) (838917/1250000000) pt330.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-206304049/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-39202429/250000000) := sin_encl2 _ (6765/2048) (iadd (-206304049/1250000000) (-39202429/250000000) (imul_py (-804635887/5000000000) (-804628889/5000000000) pt330.2 hd12.1 (by norm_num)) (imul_nx (-20580309/5000000000) (20580309/5000000000) pt330.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4938187083/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-38526819/39062500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-206304049/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-39202429/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-5225131/20000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2583787101/10000000000) := imul_px (-5225131/20000000) (-2583787101/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-218291787/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-8215927/200000000) := imul_px (-218291787/5000000000) (-8215927/200000000) hp12 hs12 (by norm_num)
  have hS12 : (-1303553411/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-59623343/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1369866581/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (770565253/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4251933/16777216) := rpow_mid 13 (by norm_num) rp270 rp271 h1 h2
  have hx13r : (58709125842915650511/1638400000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3670186035592991087/102400000000000000) := imul_nn (58709125842915650511/1638400000000000000) (3670186035592991087/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2315797/524288) (2320363/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9055/2048) (2283/524288) (by norm_num) hx13
  have hc13r : (-727709733/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2827383713/10000000000) := cos_encl2 _ (9055/2048) (isub (-727709733/2500000000) (-2827383713/10000000000) (imul_py (-717281231/2500000000) (-2869097721/10000000000) pt331.1 hd13.1 (by norm_num)) (imul_nx (-5214251/1250000000) (5214251/1250000000) pt331.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9592061493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1195872949/1250000000) := sin_encl2 _ (9055/2048) (iadd (-9592061493/10000000000) (-1195872949/1250000000) (imul_py (-4789783977/5000000000) (-9579477131/10000000000) pt331.2 hd13.1 (by norm_num)) (imul_nx (-12493539/10000000000) (12493539/10000000000) pt331.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-727709733/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2827383713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9592061493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1195872949/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-737708337/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-709413409/10000000000) := imul_px (-737708337/10000000000) (-709413409/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-607740921/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2400433453/10000000000) := imul_px (-607740921/2500000000) (-2400433453/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-510315437/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1663386897/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (154384739/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (681827559/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1021651/4194304) := rpow_mid 14 (by norm_num) rp272 rp273 h1 h2
  have hx14r : (755067290219277131/20480000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4720283916184689871/128000000000000000) := imul_nn (755067290219277131/20480000000000000) (4720283916184689871/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5717455/1048576) (5726769/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (1397/256) (4657/1048576) (by norm_num) hx14
  have hc14r : (1348872651/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6809745983/10000000000) := cos_encl2 _ (1397/256) (isub (1348872651/2000000000) (6809745983/10000000000) (imul_nn (6777021199/10000000000) (6777088039/10000000000) pt332.1 hd14.1 (by norm_num)) (imul_nx (-4082243/1250000000) (4082243/1250000000) pt332.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1845850671/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7323132523/10000000000) := sin_encl2 _ (1397/256) (iadd (-1845850671/2500000000) (-7323132523/10000000000) (imul_py (-1470660773/2000000000) (-3676615671/5000000000) pt332.2 hd14.1 (by norm_num)) (imul_px (-30098819/10000000000) (30098819/10000000000) pt332.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1348872651/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6809745983/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1845850671/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7323132523/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1625945873/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (530791/3200000) := imul_nn (1625945873/10000000000) (530791/3200000) hp14 hc14 (by norm_num)
  have hi14 : (-1798453507/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1765476837/10000000000) := imul_px (-1798453507/10000000000) (-1765476837/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-3322527/80000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-2332511/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1489684029/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-541824639/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1969235/8388608) := rpow_mid 15 (by norm_num) rp274 rp275 h1 h2
  have hx15r : (61984561053006991919/1638400000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (151365196592126231/4000000000000000) := imul_nn (61984561053006991919/1638400000000000000) (151365196592126231/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (139665/1048576) (149103/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (141/1024) (4719/1048576) (by norm_num) hx15
  have hc15r : (9899072121/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2477881739/2500000000) := cos_encl2 _ (141/1024) (isub (9899072121/10000000000) (2477881739/2500000000) (imul_nn (9905249383/10000000000) (4952674847/5000000000) pt333.1 hd15.1 (by norm_num)) (imul_px (-3088631/5000000000) (3088631/5000000000) pt333.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1328014247/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (283436801/2000000000) := sin_encl2 _ (141/1024) (iadd (1328014247/10000000000) (283436801/2000000000) (imul_nn (54903687/400000000) (1372606077/10000000000) pt333.2 hd15.1 (by norm_num)) (imul_px (-5572241/1250000000) (5572241/1250000000) pt333.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9899072121/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2477881739/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1328014247/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (283436801/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (28742039/125000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2326741909/10000000000) := imul_nn (28742039/125000000) (2326741909/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (308472041/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (41585689/1250000000) := imul_nn (308472041/10000000000) (41585689/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (376809449/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2322076887/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-295302997/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-375481883/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3804765/16777216) := rpow_mid 16 (by norm_num) rp276 rp277 h1 h2
  have hx16r : (31730891631662427269/819200000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9918243006635458221/256000000000000000) := imul_nn (31730891631662427269/819200000000000000) (9918243006635458221/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1085153/1048576) (1094943/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2129/2048) (4895/1048576) (by norm_num) hx16
  have hc16r : (5025772497/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2553162293/5000000000) := cos_encl2 _ (2129/2048) (isub (5025772497/10000000000) (2553162293/5000000000) (imul_nn (253301047/500000000) (5066076143/10000000000) pt334.1 hd16.1 (by norm_num)) (imul_px (-40248443/10000000000) (40248443/10000000000) pt334.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8598023783/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1729083401/2000000000) := sin_encl2 _ (2129/2048) (iadd (8598023783/10000000000) (1729083401/2000000000) (imul_nn (8621673421/10000000000) (8621767367/10000000000) pt334.2 hd16.1 (by norm_num)) (imul_px (-11824819/5000000000) (11824819/5000000000) pt334.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5025772497/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2553162293/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8598023783/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1729083401/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (563737061/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1158020799/10000000000) := imul_nn (563737061/5000000000) (1158020799/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (482216879/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (78424883/400000000) := imul_nn (482216879/2500000000) (78424883/400000000) hp16 hs16 (by norm_num)
  have hS16 : (3011521367/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1740048843/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (93456941/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1209658309/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1841653/8388608) := rpow_mid 17 (by norm_num) rp278 rp279 h1 h2
  have hx17r : (16212355058020303091/409600000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40540449740113201299/1024000000000000000) := imul_nn (16212355058020303091/409600000000000000) (40540449740113201299/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (246655/131072) (247937/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (483/256) (641/131072) (by norm_num) hx17
  have hc17r : (-3153417909/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-382551557/1250000000) := cos_encl2 _ (483/256) (isub (-3153417909/10000000000) (-382551557/1250000000) (imul_py (-606823/1953125) (-621379321/2000000000) pt335.1 hd17.1 (by norm_num)) (imul_px (-46484149/10000000000) (46484149/10000000000) pt335.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (474489699/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4760148103/5000000000) := sin_encl2 _ (483/256) (iadd (474489699/500000000) (4760148103/5000000000) (imul_nn (475249413/500000000) (4752550963/5000000000) pt335.2 hd17.1 (by norm_num)) (imul_nx (-379857/250000000) (379857/250000000) pt335.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3153417909/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-382551557/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (474489699/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4760148103/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-138461627/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-664493509/10000000000) := imul_px (-138461627/2000000000) (-664493509/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2060476029/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1045053129/5000000000) := imul_nn (2060476029/10000000000) (1045053129/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (144950827/625000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2815604177/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2808131557/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3299764567/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (446543/2097152) := rpow_mid 18 (by norm_num) rp280 rp281 h1 h2
  have hx18r : (8269714895807972767/204800000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2067916474187451577/51200000000000000) := imul_nn (8269714895807972767/204800000000000000) (2067916474187451577/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1405211/524288) (1410277/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5499/2048) (2533/524288) (by norm_num) hx18
  have hc18r : (-1799431291/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2238613747/2500000000) := cos_encl2 _ (5499/2048) (isub (-1799431291/2000000000) (-2238613747/2500000000) (imul_py (-89758581/100000000) (-8975753343/10000000000) pt336.1 hd18.1 (by norm_num)) (imul_px (-4259671/2000000000) (4259671/2000000000) pt336.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4364981183/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2225881507/5000000000) := sin_encl2 _ (5499/2048) (iadd (4364981183/10000000000) (2225881507/5000000000) (imul_nn (4408346373/10000000000) (4305076/9765625) pt336.2 hd18.1 (by norm_num)) (imul_nx (-4336519/1000000000) (4336519/1000000000) pt336.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1799431291/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2238613747/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4364981183/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2225881507/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-957874593/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-471311993/2500000000) := imul_px (-957874593/5000000000) (-471311993/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (14359249/156250000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (947906309/10000000000) := imul_nn (14359249/156250000) (947906309/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (201732023/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (186071241/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3727123493/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1061917719/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3470461/16777216) := rpow_mid 19 (by norm_num) rp282 rp283 h1 h2
  have hx19r : (67395263794119106611/1638400000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5266497169113176353/128000000000000000) := imul_nn (67395263794119106611/1638400000000000000) (5266497169113176353/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1801167/524288) (1806385/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3523/1024) (2609/524288) (by norm_num) hx19
  have hc19r : (-149553841/156250000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4771013153/5000000000) := cos_encl2 _ (3523/1024) (isub (-149553841/156250000) (-4771013153/5000000000) (imul_py (-955679523/1000000000) (-95566769/100000000) pt337.1 hd19.1 (by norm_num)) (imul_nx (-7325297/5000000000) (7325297/5000000000) pt337.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2991647051/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2896496159/10000000000) := sin_encl2 _ (3523/1024) (iadd (-2991647051/10000000000) (-2896496159/10000000000) (imul_py (-368011229/1250000000) (-1472026689/5000000000) pt337.2 hd19.1 (by norm_num)) (imul_nx (-47557219/10000000000) (47557219/10000000000) pt337.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-149553841/156250000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4771013153/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2991647051/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2896496159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1979907123/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1951246741/10000000000) := imul_px (-1979907123/10000000000) (-1951246741/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-154709733/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-296151913/5000000000) := imul_px (-154709733/2500000000) (-296151913/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1576443077/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-127611317/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3108284561/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (73107341/200000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3376493/16777216) := rpow_mid 20 (by norm_num) rp284 rp285 h1 h2
  have hx20r : (68569316009355738561/1638400000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (42865933102296878083/1024000000000000000) := imul_nn (68569316009355738561/1638400000000000000) (42865933102296878083/1024000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4353973/1048576) (4364363/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4257/1024) (5195/1048576) (by norm_num) hx20
  have hc20r : (-664114503/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5228645933/10000000000) := cos_encl2 _ (4257/1024) (isub (-664114503/1250000000) (-5228645933/10000000000) (imul_py (-5270813323/10000000000) (-2635374317/5000000000) pt338.1 hd20.1 (by norm_num)) (imul_nx (-42102701/10000000000) (42102701/10000000000) pt338.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8524261833/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-66186959/78125000) := sin_encl2 _ (4257/1024) (iadd (-8524261833/10000000000) (-66186959/78125000) (imul_py (-8498148441/10000000000) (-531127759/625000000) pt338.2 hd20.1 (by norm_num)) (imul_nx (-1632087/625000000) (1632087/625000000) pt338.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-664114503/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5228645933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8524261833/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-66186959/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-53462457/500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-208009169/2000000000) := imul_px (-53462457/500000000) (-208009169/2000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1715547467/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1685177481/10000000000) := imul_px (-1715547467/10000000000) (-1685177481/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2645692217/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2060936381/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (696368547/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1970189569/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3289473/16777216) := rpow_mid 21 (by norm_num) rp286 rp287 h1 h2
  have hx21r : (69686074077029867609/1638400000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (272275447258733093/6400000000000000) := imul_nn (69686074077029867609/1638400000000000000) (272275447258733093/6400000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2534303/524288) (2539617/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (4955/1024) (2657/524288) (by norm_num) hx21
  have hc21r : (1211123053/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1311686153/10000000000) := cos_encl2 _ (4955/1024) (isub (1211123053/10000000000) (1311686153/10000000000) (imul_nn (1261396503/10000000000) (1261412703/10000000000) pt339.1 hd21.1 (by norm_num)) (imul_nx (-1005469/200000000) (1005469/200000000) pt339.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4963257751/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239200359/1250000000) := sin_encl2 _ (4955/1024) (iadd (-4963257751/5000000000) (-1239200359/1250000000) (imul_py (-4960061441/5000000000) (-2479998873/2500000000) pt339.2 hd21.1 (by norm_num)) (imul_px (-319631/500000000) (319631/500000000) pt339.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1211123053/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1311686153/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4963257751/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1239200359/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (46930923/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (25717951/1000000000) := imul_nn (46930923/2000000000) (25717951/1000000000) hp21 hc21 (by norm_num)
  have hi21 : (-486567687/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-120047291/625000000) := imul_px (-486567687/2500000000) (-120047291/625000000) hp21 hs21 (by norm_num)
  have hS21 : (-1205518801/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1803756871/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-276766827/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (49432913/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3170077/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3208591/16777216) := rpow_mid 22 (by norm_num) rp288 rp289 h1 h2
  have hx22r : (70750870714896910597/1638400000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (44229726465116978817/1024000000000000000) := imul_nn (70750870714896910597/1638400000000000000) (44229726465116978817/1024000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5749919/1048576) (5760865/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11241/2048) (5473/1048576) (by norm_num) hx22
  have hc22r : (87121039/125000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7044255491/10000000000) := cos_encl2 _ (11241/2048) (isub (87121039/125000000) (7044255491/10000000000) (imul_nn (3503460791/5000000000) (7007017029/10000000000) pt340.1 hd22.1 (by norm_num)) (imul_nx (-18619231/5000000000) (18619231/5000000000) pt340.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3585558221/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3548936787/5000000000) := sin_encl2 _ (11241/2048) (iadd (-3585558221/5000000000) (-3548936787/5000000000) (imul_py (-17836359/25000000) (-445902901/625000000) pt340.2 hd22.1 (by norm_num)) (imul_px (-18286421/5000000000) (18286421/5000000000) pt340.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (87121039/125000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7044255491/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3585558221/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3548936787/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (65846539/500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (269438443/2000000000) := imul_nn (65846539/500000000) (269438443/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-685726991/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-670576267/5000000000) := imul_px (-685726991/5000000000) (-670576267/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-547053411/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-28535291/625000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-481246909/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1291719621/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1547509/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (783291/4194304) := rpow_mid 23 (by norm_num) rp290 rp291 h1 h2
  have hx23r : (35884163554190353567/819200000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (44865786735743042523/1024000000000000000) := imul_nn (35884163554190353567/819200000000000000) (44865786735743042523/1024000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3200561/524288) (3206095/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (12513/2048) (2767/524288) (by norm_num) hx23
  have hc23r : (492046713/500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2464818647/2500000000) := cos_encl2 _ (12513/2048) (isub (492046713/500000000) (2464818647/2500000000) (imul_nn (9850035833/10000000000) (1970034603/2000000000) pt341.1 hd23.1 (by norm_num)) (imul_nx (-9101573/10000000000) (9101573/10000000000) pt341.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-888270541/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1672545853/10000000000) := sin_encl2 _ (12513/2048) (iadd (-888270541/5000000000) (-1672545853/10000000000) (imul_py (-1724555477/10000000000) (-862265729/5000000000) pt341.2 hd23.1 (by norm_num)) (imul_px (-10397121/2000000000) (10397121/2000000000) pt341.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (492046713/500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2464818647/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-888270541/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1672545853/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (907715221/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (460307661/2500000000) := imul_nn (907715221/5000000000) (460307661/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-6635421/200000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-308546991/10000000000) := imul_px (-6635421/200000000) (-308546991/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (36066181/500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (346166497/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1128379343/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-400066653/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3024819/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3062609/16777216) := rpow_mid 24 (by norm_num) rp292 rp293 h1 h2
  have hx24r : (72742474122812505889/1638400000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (45474772258461594487/1024000000000000000) := imul_nn (72742474122812505889/1638400000000000000) (45474772258461594487/1024000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (109079/262144) (111849/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (863/2048) (1385/262144) (by norm_num) hx24
  have hc24r : (455174423/500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (285838639/312500000) := cos_encl2 _ (863/2048) (isub (455174423/500000000) (285838639/312500000) (imul_nn (9125098773/10000000000) (1825045227/2000000000) pt342.1 hd24.1 (by norm_num)) (imul_px (-21610313/10000000000) (21610313/10000000000) pt342.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4041993677/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2069237199/5000000000) := sin_encl2 _ (863/2048) (iadd (4041993677/10000000000) (2069237199/5000000000) (imul_nn (4090205493/10000000000) (2045131291/5000000000) pt342.2 hd24.1 (by norm_num)) (imul_px (-6026477/1250000000) (6026477/1250000000) pt342.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (455174423/500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (285838639/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4041993677/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (2069237199/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (164129763/1000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (83485793/500000000) := imul_nn (164129763/1000000000) (83485793/500000000) hp24 hc24 (by norm_num)
  have hi24 : (29149769/400000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (188865199/2500000000) := imul_nn (29149769/400000000) (188865199/2500000000) hp24 hs24 (by norm_num)
  have hS24 : (1890097/8000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (381797731/1250000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1528014461/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-105600727/1250000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2958983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2996429/16777216) := rpow_mid 25 (by norm_num) rp347 rp348 h1 h2
  have hx25r : (9209606094423327823/204800000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (46058894178051937591/1024000000000000000) := imul_nn (9209606094423327823/204800000000000000) (46058894178051937591/1024000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1034207/1048576) (1045537/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (2031/2048) (5665/1048576) (by norm_num) hx25
  have hc25r : (67842347/125000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1103580387/2000000000) := cos_encl2 _ (2031/2048) (isub (67842347/125000000) (1103580387/2000000000) (imul_nn (5472604913/10000000000) (2736342391/5000000000) pt343.1 hd25.1 (by norm_num)) (imul_px (-45217153/10000000000) (45217153/10000000000) pt343.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1042485309/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (839913769/1000000000) := sin_encl2 _ (2031/2048) (iadd (1042485309/1250000000) (839913769/1000000000) (imul_nn (523090563/625000000) (4184785577/5000000000) pt343.2 hd25.1 (by norm_num)) (imul_px (-3695817/1250000000) (3695817/1250000000) pt343.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (67842347/125000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (1103580387/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1042485309/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (839913769/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (47861183/500000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (985503279/10000000000) := imul_nn (47861183/500000000) (985503279/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (73544891/500000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (300019023/2000000000) := imul_nn (73544891/500000000) (300019023/2000000000) hp25 hs25 (by norm_num)
  have hS25 : (331984491/1000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4039885127/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-57116641/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (655289299/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have e1 := imul_py (-1877915353/10000000000) (-1530241013/10000000000) hM hS25 (by norm_num)
  have e2 := imul_px (-798126969/10000000000) (9156772051/10000000000) hT hI25 (by norm_num)
  have e3 := icmul (47861183/20000000) (985503279/400000000) (((25:ℕ)):ℝ) (by positivity) hr25 (by norm_num)
  have hPR : (10627274589/5000000000) ≤ PRe 25 σ t ∧ PRe 25 σ t ≤ (32264113013/10000000000) := iadd (10627274589/5000000000) (32264113013/10000000000) (iadd (-1338021161/5000000000) (3813265519/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9275870379/2000000000) (5645187137/1000000000) hT hS25 (by norm_num)
  have f2 := imul_nx (-9518973/312500000) (13275157/5000000000) hM hI25 (by norm_num)
  have f3 := icmul (73544891/20000000) (300019023/80000000) (((25:ℕ)):ℝ) (by positivity) hi25 (by norm_num)
  have hPI : (4425211853/5000000000) ≤ PIm 25 σ t ∧ PIm 25 σ t ≤ (9992016503/5000000000) := isub (4425211853/5000000000) (9992016503/5000000000) (isub (46352801581/10000000000) (28378239253/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (137/256) ≤ σ ∧ σ ≤ (69/128) := ⟨h1, h2⟩
  have h2s : (9/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-5726313/125000000) (-11030507/250000000) hM hr25 (by norm_num)
  have u2 := imul_nn (20548938111/10000000000) (20961778321/10000000000) hT hi25 (by norm_num)
  have hY := iadd (20090833071/10000000000) (20520558041/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1671592129/1250000000) (13771060957/10000000000) hT hr25 (by norm_num)
  have v2 := imul_py (-697309839/10000000000) (-677991963/10000000000) hM hi25 (by norm_num)
  have hYI := isub (2810145799/2000000000) (3617092699/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-125289917/500000000) (-2466735839/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-977564969063/5000000000) (-1954169870763/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4911446571/5000000000) (2183380127/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-19267869649/1000000000) (-37411552719/2000000000) hw hr25 (by norm_num)
  have g2 := imul_nn (144484721/1000000000) (409409733/2500000000) hwi hi25 (by norm_num)
  have hZ := iadd (-597605779/31250000) (-185420124663/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (235067643/2500000000) (537932069/5000000000) hwi hr25 (by norm_num)
  have g4 := imul_py (-146644043469/5000000000) (-287438420281/10000000000) hw hi25 (by norm_num)
  have hZI := isub (288378690853/10000000000) (73590987769/2500000000) g3 g4 (by norm_num)
  have hPR2 : (1294602999/1250000000) ≤ PRe2 25 σ t ∧ PRe2 25 σ t ≤ (5400157349/2500000000) := PRe2_encl 25 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (257750061/1000000000) ≤ PIm2 25 σ t ∧ PIm2 25 σ t ≤ (174248521/125000000) := PIm2_encl 25 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1294602999/1250000000)^2 ≤ PRe2 25 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (257750061/1000000000)^2 ≤ PIm2 25 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 25 σ t (137/256) (69/128) (14309/1024) (2996429/16777216) (1294602999/1250000000) (257750061/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp25.2 hdR hdI (by norm_num)

end RB2_H_c60
end EM

#print axioms EM.RB2_H_c60.tile0
#print axioms EM.RB2_H_c60.tile1
#print axioms EM.RB2_H_c60.tile2
#print axioms EM.RB2_H_c60.tile3
#print axioms EM.RB2_H_c60.tile4
#print axioms EM.RB2_H_c60.tile5
#print axioms EM.RB2_H_c60.tile6
#print axioms EM.RB2_H_c60.tile7
#print axioms EM.RB2_H_c60.tile8
#print axioms EM.RB2_H_c60.tile9
